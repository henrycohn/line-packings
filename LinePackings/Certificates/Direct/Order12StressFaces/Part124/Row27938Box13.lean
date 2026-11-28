module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27938_13_start : Option (Grid 12) := box27938_13_startRows.map Grid.ofRows
private theorem box27938_13_start_eq : (some (angleStart row27938Pattern row27938Cuts (209329421742506, 209698857649439))) = box27938_13_start := by decide +kernel

private def box27938_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_start.bind (run row27938Orientation.signs 8 0x32107184213032107642704221303210))).map Grid.toRows)
private def box27938_13_gram0_run0 : Option (Grid 12) := box27938_13_gram0_run0Rows.map Grid.ofRows
private theorem box27938_13_gram0_run0_eq : (box27938_13_start.bind (run row27938Orientation.signs 8 0x32107184213032107642704221303210)) = box27938_13_gram0_run0 := by decide +kernel

private theorem box27938_13_gram0_run : box27938_13_start.bind (run row27938Orientation.signs 8 0x32107184213032107642704221303210) = box27938_13_gram0_run0 :=
  box27938_13_gram0_run0_eq

private def box27938_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram0_run0 0 0 0 7 (115344141586572) false).map Grid.toRows)
private def box27938_13_gram0_left : Option (Grid 12) := box27938_13_gram0_leftRows.map Grid.ofRows
private theorem box27938_13_gram0_left_eq : splitChild? row27938Orientation.signs box27938_13_gram0_run0 0 0 0 7 (115344141586572) false = box27938_13_gram0_left := by decide +kernel

private def box27938_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram0_run0 0 0 0 7 (115344141586572) true).map Grid.toRows)
private def box27938_13_gram0_right : Option (Grid 12) := box27938_13_gram0_rightRows.map Grid.ofRows
private theorem box27938_13_gram0_right_eq : splitChild? row27938Orientation.signs box27938_13_gram0_run0 0 0 0 7 (115344141586572) true = box27938_13_gram0_right := by decide +kernel

private theorem box27938_13_gram1_run : box27938_13_gram0_left.bind (run row27938Orientation.signs 0 0x0) = box27938_13_gram0_left :=
  run_from_zero row27938Orientation.signs 0 box27938_13_gram0_left

private def box27938_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram0_left 0 0 1 7 (-87323216799632) false).map Grid.toRows)
private def box27938_13_gram1_left : Option (Grid 12) := box27938_13_gram1_leftRows.map Grid.ofRows
private theorem box27938_13_gram1_left_eq : splitChild? row27938Orientation.signs box27938_13_gram0_left 0 0 1 7 (-87323216799632) false = box27938_13_gram1_left := by decide +kernel

private def box27938_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram0_left 0 0 1 7 (-87323216799632) true).map Grid.toRows)
private def box27938_13_gram1_right : Option (Grid 12) := box27938_13_gram1_rightRows.map Grid.ofRows
private theorem box27938_13_gram1_right_eq : splitChild? row27938Orientation.signs box27938_13_gram0_left 0 0 1 7 (-87323216799632) true = box27938_13_gram1_right := by decide +kernel

private def box27938_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram1_left.bind (run row27938Orientation.signs 11 0x312032a7a2842184827473a18471a37171a4a1748174))).map Grid.toRows)
private def box27938_13_gram2_run0 : Option (Grid 12) := box27938_13_gram2_run0Rows.map Grid.ofRows
private theorem box27938_13_gram2_run0_eq : (box27938_13_gram1_left.bind (run row27938Orientation.signs 11 0x312032a7a2842184827473a18471a37171a4a1748174)) = box27938_13_gram2_run0 := by decide +kernel

private theorem box27938_13_gram2_run : box27938_13_gram1_left.bind (run row27938Orientation.signs 11 0x312032a7a2842184827473a18471a37171a4a1748174) = box27938_13_gram2_run0 :=
  box27938_13_gram2_run0_eq

def box27938_13_gram2 : Tree 12 := .close 11 0x312032a7a2842184827473a18471a37171a4a1748174
private theorem box27938_13_gram2_checked : box27938_13_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram2_run (by decide +kernel)

private theorem box27938_13_gram3_run : box27938_13_gram1_right.bind (run row27938Orientation.signs 0 0x0) = box27938_13_gram1_right :=
  run_from_zero row27938Orientation.signs 0 box27938_13_gram1_right

private def box27938_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram1_right 0 0 0 7 (72610256770087) false).map Grid.toRows)
private def box27938_13_gram3_left : Option (Grid 12) := box27938_13_gram3_leftRows.map Grid.ofRows
private theorem box27938_13_gram3_left_eq : splitChild? row27938Orientation.signs box27938_13_gram1_right 0 0 0 7 (72610256770087) false = box27938_13_gram3_left := by decide +kernel

private def box27938_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram1_right 0 0 0 7 (72610256770087) true).map Grid.toRows)
private def box27938_13_gram3_right : Option (Grid 12) := box27938_13_gram3_rightRows.map Grid.ofRows
private theorem box27938_13_gram3_right_eq : splitChild? row27938Orientation.signs box27938_13_gram1_right 0 0 0 7 (72610256770087) true = box27938_13_gram3_right := by decide +kernel

private def box27938_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram3_left.bind (run row27938Orientation.signs 7 0x3071734143212130432032707310))).map Grid.toRows)
private def box27938_13_gram4_run0 : Option (Grid 12) := box27938_13_gram4_run0Rows.map Grid.ofRows
private theorem box27938_13_gram4_run0_eq : (box27938_13_gram3_left.bind (run row27938Orientation.signs 7 0x3071734143212130432032707310)) = box27938_13_gram4_run0 := by decide +kernel

private theorem box27938_13_gram4_run : box27938_13_gram3_left.bind (run row27938Orientation.signs 7 0x3071734143212130432032707310) = box27938_13_gram4_run0 :=
  box27938_13_gram4_run0_eq

def box27938_13_gram4 : Tree 12 := .close 7 0x3071734143212130432032707310
private theorem box27938_13_gram4_checked : box27938_13_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram4_run (by decide +kernel)

private def box27938_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram3_right.bind (run row27938Orientation.signs 7 0x7690964063102160612060426072))).map Grid.toRows)
private def box27938_13_gram5_run0 : Option (Grid 12) := box27938_13_gram5_run0Rows.map Grid.ofRows
private theorem box27938_13_gram5_run0_eq : (box27938_13_gram3_right.bind (run row27938Orientation.signs 7 0x7690964063102160612060426072)) = box27938_13_gram5_run0 := by decide +kernel

private theorem box27938_13_gram5_run : box27938_13_gram3_right.bind (run row27938Orientation.signs 7 0x7690964063102160612060426072) = box27938_13_gram5_run0 :=
  box27938_13_gram5_run0_eq

private def box27938_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram5_run0 0 0 1 7 (-58599794376617) false).map Grid.toRows)
private def box27938_13_gram5_left : Option (Grid 12) := box27938_13_gram5_leftRows.map Grid.ofRows
private theorem box27938_13_gram5_left_eq : splitChild? row27938Orientation.signs box27938_13_gram5_run0 0 0 1 7 (-58599794376617) false = box27938_13_gram5_left := by decide +kernel

private def box27938_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram5_run0 0 0 1 7 (-58599794376617) true).map Grid.toRows)
private def box27938_13_gram5_right : Option (Grid 12) := box27938_13_gram5_rightRows.map Grid.ofRows
private theorem box27938_13_gram5_right_eq : splitChild? row27938Orientation.signs box27938_13_gram5_run0 0 0 1 7 (-58599794376617) true = box27938_13_gram5_right := by decide +kernel

private def box27938_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram5_left.bind (run row27938Orientation.signs 11 0x763273a1637176316320321061a721a7a284a1748471))).map Grid.toRows)
private def box27938_13_gram6_run0 : Option (Grid 12) := box27938_13_gram6_run0Rows.map Grid.ofRows
private theorem box27938_13_gram6_run0_eq : (box27938_13_gram5_left.bind (run row27938Orientation.signs 11 0x763273a1637176316320321061a721a7a284a1748471)) = box27938_13_gram6_run0 := by decide +kernel

private theorem box27938_13_gram6_run : box27938_13_gram5_left.bind (run row27938Orientation.signs 11 0x763273a1637176316320321061a721a7a284a1748471) = box27938_13_gram6_run0 :=
  box27938_13_gram6_run0_eq

def box27938_13_gram6 : Tree 12 := .close 11 0x763273a1637176316320321061a721a7a284a1748471
private theorem box27938_13_gram6_checked : box27938_13_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram6_run (by decide +kernel)

private def box27938_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram5_right.bind (run row27938Orientation.signs 16 0x321021a7a17471636172a2818271763163402130a17463714371327073103210))).map Grid.toRows)
private def box27938_13_gram7_run0 : Option (Grid 12) := box27938_13_gram7_run0Rows.map Grid.ofRows
private theorem box27938_13_gram7_run0_eq : (box27938_13_gram5_right.bind (run row27938Orientation.signs 16 0x321021a7a17471636172a2818271763163402130a17463714371327073103210)) = box27938_13_gram7_run0 := by decide +kernel

private theorem box27938_13_gram7_run : box27938_13_gram5_right.bind (run row27938Orientation.signs 16 0x321021a7a17471636172a2818271763163402130a17463714371327073103210) = box27938_13_gram7_run0 :=
  box27938_13_gram7_run0_eq

def box27938_13_gram7 : Tree 12 := .close 16 0x321021a7a17471636172a2818271763163402130a17463714371327073103210
private theorem box27938_13_gram7_checked : box27938_13_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27938_13_gram7_run (by decide +kernel)

def box27938_13_gram5 : Tree 12 := .split 7 0x7690964063102160612060426072 1 7 (-58599794376617) box27938_13_gram6 box27938_13_gram7
private theorem box27938_13_gram5_checked : box27938_13_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram5_run box27938_13_gram5_left_eq box27938_13_gram5_right_eq box27938_13_gram6_checked box27938_13_gram7_checked

def box27938_13_gram3 : Tree 12 := .split 0 0x0 0 7 (72610256770087) box27938_13_gram4 box27938_13_gram5
private theorem box27938_13_gram3_checked : box27938_13_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram3_run box27938_13_gram3_left_eq box27938_13_gram3_right_eq box27938_13_gram4_checked box27938_13_gram5_checked

def box27938_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-87323216799632) box27938_13_gram2 box27938_13_gram3
private theorem box27938_13_gram1_checked : box27938_13_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_13_gram1_run box27938_13_gram1_left_eq box27938_13_gram1_right_eq box27938_13_gram2_checked box27938_13_gram3_checked

private def box27938_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram0_right.bind (run row27938Orientation.signs 5 0x82719640604260727130))).map Grid.toRows)
private def box27938_13_gram8_run0 : Option (Grid 12) := box27938_13_gram8_run0Rows.map Grid.ofRows
private theorem box27938_13_gram8_run0_eq : (box27938_13_gram0_right.bind (run row27938Orientation.signs 5 0x82719640604260727130)) = box27938_13_gram8_run0 := by decide +kernel

private theorem box27938_13_gram8_run : box27938_13_gram0_right.bind (run row27938Orientation.signs 5 0x82719640604260727130) = box27938_13_gram8_run0 :=
  box27938_13_gram8_run0_eq

private def box27938_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram8_run0 0 0 1 7 (-76013568016782) false).map Grid.toRows)
private def box27938_13_gram8_left : Option (Grid 12) := box27938_13_gram8_leftRows.map Grid.ofRows
private theorem box27938_13_gram8_left_eq : splitChild? row27938Orientation.signs box27938_13_gram8_run0 0 0 1 7 (-76013568016782) false = box27938_13_gram8_left := by decide +kernel

private def box27938_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram8_run0 0 0 1 7 (-76013568016782) true).map Grid.toRows)
private def box27938_13_gram8_right : Option (Grid 12) := box27938_13_gram8_rightRows.map Grid.ofRows
private theorem box27938_13_gram8_right_eq : splitChild? row27938Orientation.signs box27938_13_gram8_run0 0 0 1 7 (-76013568016782) true = box27938_13_gram8_right := by decide +kernel

private def box27938_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram8_left.bind (run row27938Orientation.signs 14 0xa130a310a072a281a371a07170312170731071a4a174827170317310))).map Grid.toRows)
private def box27938_13_gram9_run0 : Option (Grid 12) := box27938_13_gram9_run0Rows.map Grid.ofRows
private theorem box27938_13_gram9_run0_eq : (box27938_13_gram8_left.bind (run row27938Orientation.signs 14 0xa130a310a072a281a371a07170312170731071a4a174827170317310)) = box27938_13_gram9_run0 := by decide +kernel

private theorem box27938_13_gram9_run : box27938_13_gram8_left.bind (run row27938Orientation.signs 14 0xa130a310a072a281a371a07170312170731071a4a174827170317310) = box27938_13_gram9_run0 :=
  box27938_13_gram9_run0_eq

def box27938_13_gram9 : Tree 12 := .close 14 0xa130a310a072a281a371a07170312170731071a4a174827170317310
private theorem box27938_13_gram9_checked : box27938_13_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram9_run (by decide +kernel)

private def box27938_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram8_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_13_gram10_run0 : Option (Grid 12) := box27938_13_gram10_run0Rows.map Grid.ofRows
private theorem box27938_13_gram10_run0_eq : (box27938_13_gram8_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_13_gram10_run0 := by decide +kernel

private theorem box27938_13_gram10_run : box27938_13_gram8_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_13_gram10_run0 :=
  box27938_13_gram10_run0_eq

private def box27938_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram10_run0 0 0 0 7 (158078026403057) false).map Grid.toRows)
private def box27938_13_gram10_left : Option (Grid 12) := box27938_13_gram10_leftRows.map Grid.ofRows
private theorem box27938_13_gram10_left_eq : splitChild? row27938Orientation.signs box27938_13_gram10_run0 0 0 0 7 (158078026403057) false = box27938_13_gram10_left := by decide +kernel

private def box27938_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram10_run0 0 0 0 7 (158078026403057) true).map Grid.toRows)
private def box27938_13_gram10_right : Option (Grid 12) := box27938_13_gram10_rightRows.map Grid.ofRows
private theorem box27938_13_gram10_right_eq : splitChild? row27938Orientation.signs box27938_13_gram10_run0 0 0 0 7 (158078026403057) true = box27938_13_gram10_right := by decide +kernel

private theorem box27938_13_gram11_run : box27938_13_gram10_left.bind (run row27938Orientation.signs 0 0x0) = box27938_13_gram10_left :=
  run_from_zero row27938Orientation.signs 0 box27938_13_gram10_left

private def box27938_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram10_left 0 0 1 7 (-52944969985192) false).map Grid.toRows)
private def box27938_13_gram11_left : Option (Grid 12) := box27938_13_gram11_leftRows.map Grid.ofRows
private theorem box27938_13_gram11_left_eq : splitChild? row27938Orientation.signs box27938_13_gram10_left 0 0 1 7 (-52944969985192) false = box27938_13_gram11_left := by decide +kernel

private def box27938_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram10_left 0 0 1 7 (-52944969985192) true).map Grid.toRows)
private def box27938_13_gram11_right : Option (Grid 12) := box27938_13_gram11_rightRows.map Grid.ofRows
private theorem box27938_13_gram11_right_eq : splitChild? row27938Orientation.signs box27938_13_gram10_left 0 0 1 7 (-52944969985192) true = box27938_13_gram11_right := by decide +kernel

private def box27938_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram11_left.bind (run row27938Orientation.signs 13 0xa310a072a281a371a0312130321021a7a2848274a1748471a371))).map Grid.toRows)
private def box27938_13_gram12_run0 : Option (Grid 12) := box27938_13_gram12_run0Rows.map Grid.ofRows
private theorem box27938_13_gram12_run0_eq : (box27938_13_gram11_left.bind (run row27938Orientation.signs 13 0xa310a072a281a371a0312130321021a7a2848274a1748471a371)) = box27938_13_gram12_run0 := by decide +kernel

private theorem box27938_13_gram12_run : box27938_13_gram11_left.bind (run row27938Orientation.signs 13 0xa310a072a281a371a0312130321021a7a2848274a1748471a371) = box27938_13_gram12_run0 :=
  box27938_13_gram12_run0_eq

def box27938_13_gram12 : Tree 12 := .close 13 0xa310a072a281a371a0312130321021a7a2848274a1748471a371
private theorem box27938_13_gram12_checked : box27938_13_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram12_run (by decide +kernel)

private def box27938_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram11_right.bind (run row27938Orientation.signs 5 0xa031a371a284a1748471))).map Grid.toRows)
private def box27938_13_gram13_run0 : Option (Grid 12) := box27938_13_gram13_run0Rows.map Grid.ofRows
private theorem box27938_13_gram13_run0_eq : (box27938_13_gram11_right.bind (run row27938Orientation.signs 5 0xa031a371a284a1748471)) = box27938_13_gram13_run0 := by decide +kernel

private theorem box27938_13_gram13_run : box27938_13_gram11_right.bind (run row27938Orientation.signs 5 0xa031a371a284a1748471) = box27938_13_gram13_run0 :=
  box27938_13_gram13_run0_eq

private def box27938_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram13_run0 0 0 0 7 (136711083994814) false).map Grid.toRows)
private def box27938_13_gram13_left : Option (Grid 12) := box27938_13_gram13_leftRows.map Grid.ofRows
private theorem box27938_13_gram13_left_eq : splitChild? row27938Orientation.signs box27938_13_gram13_run0 0 0 0 7 (136711083994814) false = box27938_13_gram13_left := by decide +kernel

private def box27938_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram13_run0 0 0 0 7 (136711083994814) true).map Grid.toRows)
private def box27938_13_gram13_right : Option (Grid 12) := box27938_13_gram13_rightRows.map Grid.ofRows
private theorem box27938_13_gram13_right_eq : splitChild? row27938Orientation.signs box27938_13_gram13_run0 0 0 0 7 (136711083994814) true = box27938_13_gram13_right := by decide +kernel

private def box27938_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram13_left.bind (run row27938Orientation.signs 13 0x90729270976092a6a27696a09670762060a9a031a072a3717310))).map Grid.toRows)
private def box27938_13_gram14_run0 : Option (Grid 12) := box27938_13_gram14_run0Rows.map Grid.ofRows
private theorem box27938_13_gram14_run0_eq : (box27938_13_gram13_left.bind (run row27938Orientation.signs 13 0x90729270976092a6a27696a09670762060a9a031a072a3717310)) = box27938_13_gram14_run0 := by decide +kernel

private theorem box27938_13_gram14_run : box27938_13_gram13_left.bind (run row27938Orientation.signs 13 0x90729270976092a6a27696a09670762060a9a031a072a3717310) = box27938_13_gram14_run0 :=
  box27938_13_gram14_run0_eq

def box27938_13_gram14 : Tree 12 := .close 13 0x90729270976092a6a27696a09670762060a9a031a072a3717310
private theorem box27938_13_gram14_checked : box27938_13_gram14.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram14_run (by decide +kernel)

private def box27938_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram13_right.bind (run row27938Orientation.signs 30 0x972092a6a27690729270762060a992a6a28196a09670827021307620321060a921a7a0728072a28182712130321021a7a28482702130807132707310))).map Grid.toRows)
private def box27938_13_gram15_run0 : Option (Grid 12) := box27938_13_gram15_run0Rows.map Grid.ofRows
private theorem box27938_13_gram15_run0_eq : (box27938_13_gram13_right.bind (run row27938Orientation.signs 30 0x972092a6a27690729270762060a992a6a28196a09670827021307620321060a921a7a0728072a28182712130321021a7a28482702130807132707310)) = box27938_13_gram15_run0 := by decide +kernel

private theorem box27938_13_gram15_run : box27938_13_gram13_right.bind (run row27938Orientation.signs 30 0x972092a6a27690729270762060a992a6a28196a09670827021307620321060a921a7a0728072a28182712130321021a7a28482702130807132707310) = box27938_13_gram15_run0 :=
  box27938_13_gram15_run0_eq

def box27938_13_gram15 : Tree 12 := .close 30 0x972092a6a27690729270762060a992a6a28196a09670827021307620321060a921a7a0728072a28182712130321021a7a28482702130807132707310
private theorem box27938_13_gram15_checked : box27938_13_gram15.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27938_13_gram15_run (by decide +kernel)

def box27938_13_gram13 : Tree 12 := .split 5 0xa031a371a284a1748471 0 7 (136711083994814) box27938_13_gram14 box27938_13_gram15
private theorem box27938_13_gram13_checked : box27938_13_gram13.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram13_run box27938_13_gram13_left_eq box27938_13_gram13_right_eq box27938_13_gram14_checked box27938_13_gram15_checked

def box27938_13_gram11 : Tree 12 := .split 0 0x0 1 7 (-52944969985192) box27938_13_gram12 box27938_13_gram13
private theorem box27938_13_gram11_checked : box27938_13_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27938_13_gram11_run box27938_13_gram11_left_eq box27938_13_gram11_right_eq box27938_13_gram12_checked box27938_13_gram13_checked

private def box27938_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram10_right.bind (run row27938Orientation.signs 2 0x82708071))).map Grid.toRows)
private def box27938_13_gram16_run0 : Option (Grid 12) := box27938_13_gram16_run0Rows.map Grid.ofRows
private theorem box27938_13_gram16_run0_eq : (box27938_13_gram10_right.bind (run row27938Orientation.signs 2 0x82708071)) = box27938_13_gram16_run0 := by decide +kernel

private theorem box27938_13_gram16_run : box27938_13_gram10_right.bind (run row27938Orientation.signs 2 0x82708071) = box27938_13_gram16_run0 :=
  box27938_13_gram16_run0_eq

private def box27938_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram16_run0 0 0 1 7 (-52860563430074) false).map Grid.toRows)
private def box27938_13_gram16_left : Option (Grid 12) := box27938_13_gram16_leftRows.map Grid.ofRows
private theorem box27938_13_gram16_left_eq : splitChild? row27938Orientation.signs box27938_13_gram16_run0 0 0 1 7 (-52860563430074) false = box27938_13_gram16_left := by decide +kernel

private def box27938_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_13_gram16_run0 0 0 1 7 (-52860563430074) true).map Grid.toRows)
private def box27938_13_gram16_right : Option (Grid 12) := box27938_13_gram16_rightRows.map Grid.ofRows
private theorem box27938_13_gram16_right_eq : splitChild? row27938Orientation.signs box27938_13_gram16_run0 0 0 1 7 (-52860563430074) true = box27938_13_gram16_right := by decide +kernel

private def box27938_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram16_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_13_gram17_run0 : Option (Grid 12) := box27938_13_gram17_run0Rows.map Grid.ofRows
private theorem box27938_13_gram17_run0_eq : (box27938_13_gram16_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_13_gram17_run0 := by decide +kernel

private theorem box27938_13_gram17_run : box27938_13_gram16_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_13_gram17_run0 :=
  box27938_13_gram17_run0_eq

def box27938_13_gram17 : Tree 12 := .close 1 0x7210
private theorem box27938_13_gram17_checked : box27938_13_gram17.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27938_13_gram17_run (by decide +kernel)

private def box27938_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_13_gram16_right.bind (run row27938Orientation.signs 30 0x1074709292409230321021a792a6a28182712130321021a7a28182712130321021a7a28194602130321021602130321021a7a284a174604284714071))).map Grid.toRows)
private def box27938_13_gram18_run0 : Option (Grid 12) := box27938_13_gram18_run0Rows.map Grid.ofRows
private theorem box27938_13_gram18_run0_eq : (box27938_13_gram16_right.bind (run row27938Orientation.signs 30 0x1074709292409230321021a792a6a28182712130321021a7a28182712130321021a7a28194602130321021602130321021a7a284a174604284714071)) = box27938_13_gram18_run0 := by decide +kernel

private theorem box27938_13_gram18_run : box27938_13_gram16_right.bind (run row27938Orientation.signs 30 0x1074709292409230321021a792a6a28182712130321021a7a28182712130321021a7a28194602130321021602130321021a7a284a174604284714071) = box27938_13_gram18_run0 :=
  box27938_13_gram18_run0_eq

def box27938_13_gram18 : Tree 12 := .close 30 0x1074709292409230321021a792a6a28182712130321021a7a28182712130321021a7a28194602130321021602130321021a7a284a174604284714071
private theorem box27938_13_gram18_checked : box27938_13_gram18.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27938_13_gram18_run (by decide +kernel)

def box27938_13_gram16 : Tree 12 := .split 2 0x82708071 1 7 (-52860563430074) box27938_13_gram17 box27938_13_gram18
private theorem box27938_13_gram16_checked : box27938_13_gram16.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram16_run box27938_13_gram16_left_eq box27938_13_gram16_right_eq box27938_13_gram17_checked box27938_13_gram18_checked

def box27938_13_gram10 : Tree 12 := .split 1 0xa174 0 7 (158078026403057) box27938_13_gram11 box27938_13_gram16
private theorem box27938_13_gram10_checked : box27938_13_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram10_run box27938_13_gram10_left_eq box27938_13_gram10_right_eq box27938_13_gram11_checked box27938_13_gram16_checked

def box27938_13_gram8 : Tree 12 := .split 5 0x82719640604260727130 1 7 (-76013568016782) box27938_13_gram9 box27938_13_gram10
private theorem box27938_13_gram8_checked : box27938_13_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_13_gram8_run box27938_13_gram8_left_eq box27938_13_gram8_right_eq box27938_13_gram9_checked box27938_13_gram10_checked

def box27938_13_gram0 : Tree 12 := .split 8 0x32107184213032107642704221303210 0 7 (115344141586572) box27938_13_gram1 box27938_13_gram8
private theorem box27938_13_gram0_checked : box27938_13_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_13_start = true :=
  Tree.checkToFrom_split_eq box27938_13_gram0_run box27938_13_gram0_left_eq box27938_13_gram0_right_eq box27938_13_gram1_checked box27938_13_gram8_checked

def box27938_13 : CoherenceTree 12 := .box box27938_13_gram0

theorem box27938_13_checked : box27938_13.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27938_13_gram0)
    box27938_13_start_eq box27938_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
