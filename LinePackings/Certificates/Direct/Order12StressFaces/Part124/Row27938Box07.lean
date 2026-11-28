module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27938_7_start : Option (Grid 12) := box27938_7_startRows.map Grid.ofRows
private theorem box27938_7_start_eq : (some (angleStart row27938Pattern row27938Cuts (207112806300908, 207482242207841))) = box27938_7_start := by decide +kernel

private def box27938_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_start.bind (run row27938Orientation.signs 21 0x213032107132213032102130321096402130321094609640213032102130321094602160964076426042))).map Grid.toRows)
private def box27938_7_gram0_run0 : Option (Grid 12) := box27938_7_gram0_run0Rows.map Grid.ofRows
private theorem box27938_7_gram0_run0_eq : (box27938_7_start.bind (run row27938Orientation.signs 21 0x213032107132213032102130321096402130321094609640213032102130321094602160964076426042)) = box27938_7_gram0_run0 := by decide +kernel

private theorem box27938_7_gram0_run : box27938_7_start.bind (run row27938Orientation.signs 21 0x213032107132213032102130321096402130321094609640213032102130321094602160964076426042) = box27938_7_gram0_run0 :=
  box27938_7_gram0_run0_eq

private def box27938_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram0_run0 0 0 0 7 (118191997525044) false).map Grid.toRows)
private def box27938_7_gram0_left : Option (Grid 12) := box27938_7_gram0_leftRows.map Grid.ofRows
private theorem box27938_7_gram0_left_eq : splitChild? row27938Orientation.signs box27938_7_gram0_run0 0 0 0 7 (118191997525044) false = box27938_7_gram0_left := by decide +kernel

private def box27938_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram0_run0 0 0 0 7 (118191997525044) true).map Grid.toRows)
private def box27938_7_gram0_right : Option (Grid 12) := box27938_7_gram0_rightRows.map Grid.ofRows
private theorem box27938_7_gram0_right_eq : splitChild? row27938Orientation.signs box27938_7_gram0_run0 0 0 0 7 (118191997525044) true = box27938_7_gram0_right := by decide +kernel

private def box27938_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120))).map Grid.toRows)
private def box27938_7_gram1_run0 : Option (Grid 12) := box27938_7_gram1_run0Rows.map Grid.ofRows
private theorem box27938_7_gram1_run0_eq : (box27938_7_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120)) = box27938_7_gram1_run0 := by decide +kernel

private theorem box27938_7_gram1_run : box27938_7_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120) = box27938_7_gram1_run0 :=
  box27938_7_gram1_run0_eq

private def box27938_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram1_run0 0 0 1 7 (-83655319121178) false).map Grid.toRows)
private def box27938_7_gram1_left : Option (Grid 12) := box27938_7_gram1_leftRows.map Grid.ofRows
private theorem box27938_7_gram1_left_eq : splitChild? row27938Orientation.signs box27938_7_gram1_run0 0 0 1 7 (-83655319121178) false = box27938_7_gram1_left := by decide +kernel

private def box27938_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram1_run0 0 0 1 7 (-83655319121178) true).map Grid.toRows)
private def box27938_7_gram1_right : Option (Grid 12) := box27938_7_gram1_rightRows.map Grid.ofRows
private theorem box27938_7_gram1_right_eq : splitChild? row27938Orientation.signs box27938_7_gram1_run0 0 0 1 7 (-83655319121178) true = box27938_7_gram1_right := by decide +kernel

private def box27938_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram1_left.bind (run row27938Orientation.signs 8 0xa186a174817461736372867173617631))).map Grid.toRows)
private def box27938_7_gram2_run0 : Option (Grid 12) := box27938_7_gram2_run0Rows.map Grid.ofRows
private theorem box27938_7_gram2_run0_eq : (box27938_7_gram1_left.bind (run row27938Orientation.signs 8 0xa186a174817461736372867173617631)) = box27938_7_gram2_run0 := by decide +kernel

private theorem box27938_7_gram2_run : box27938_7_gram1_left.bind (run row27938Orientation.signs 8 0xa186a174817461736372867173617631) = box27938_7_gram2_run0 :=
  box27938_7_gram2_run0_eq

def box27938_7_gram2 : Tree 12 := .close 8 0xa186a174817461736372867173617631
private theorem box27938_7_gram2_checked : box27938_7_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_7_gram2_run (by decide +kernel)

private def box27938_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram1_right.bind (run row27938Orientation.signs 4 0xa031a381a1748471))).map Grid.toRows)
private def box27938_7_gram3_run0 : Option (Grid 12) := box27938_7_gram3_run0Rows.map Grid.ofRows
private theorem box27938_7_gram3_run0_eq : (box27938_7_gram1_right.bind (run row27938Orientation.signs 4 0xa031a381a1748471)) = box27938_7_gram3_run0 := by decide +kernel

private theorem box27938_7_gram3_run : box27938_7_gram1_right.bind (run row27938Orientation.signs 4 0xa031a381a1748471) = box27938_7_gram3_run0 :=
  box27938_7_gram3_run0_eq

private def box27938_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram3_run0 0 0 0 7 (74074342346569) false).map Grid.toRows)
private def box27938_7_gram3_left : Option (Grid 12) := box27938_7_gram3_leftRows.map Grid.ofRows
private theorem box27938_7_gram3_left_eq : splitChild? row27938Orientation.signs box27938_7_gram3_run0 0 0 0 7 (74074342346569) false = box27938_7_gram3_left := by decide +kernel

private def box27938_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram3_run0 0 0 0 7 (74074342346569) true).map Grid.toRows)
private def box27938_7_gram3_right : Option (Grid 12) := box27938_7_gram3_rightRows.map Grid.ofRows
private theorem box27938_7_gram3_right_eq : splitChild? row27938Orientation.signs box27938_7_gram3_run0 0 0 0 7 (74074342346569) true = box27938_7_gram3_right := by decide +kernel

private def box27938_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram3_left.bind (run row27938Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27938_7_gram4_run0 : Option (Grid 12) := box27938_7_gram4_run0Rows.map Grid.ofRows
private theorem box27938_7_gram4_run0_eq : (box27938_7_gram3_left.bind (run row27938Orientation.signs 2 0x73207310)) = box27938_7_gram4_run0 := by decide +kernel

private theorem box27938_7_gram4_run : box27938_7_gram3_left.bind (run row27938Orientation.signs 2 0x73207310) = box27938_7_gram4_run0 :=
  box27938_7_gram4_run0_eq

def box27938_7_gram4 : Tree 12 := .close 2 0x73207310
private theorem box27938_7_gram4_checked : box27938_7_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_7_gram4_run (by decide +kernel)

private def box27938_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram3_right.bind (run row27938Orientation.signs 32 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096408264607286717690))).map Grid.toRows)
private def box27938_7_gram5_run0 : Option (Grid 12) := box27938_7_gram5_run0Rows.map Grid.ofRows
private theorem box27938_7_gram5_run0_eq : (box27938_7_gram3_right.bind (run row27938Orientation.signs 32 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096408264607286717690)) = box27938_7_gram5_run0 := by decide +kernel

private def box27938_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram5_run0.bind (run row27938Orientation.signs 32 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460))).map Grid.toRows)
private def box27938_7_gram5_run32 : Option (Grid 12) := box27938_7_gram5_run32Rows.map Grid.ofRows
private theorem box27938_7_gram5_run32_eq : (box27938_7_gram5_run0.bind (run row27938Orientation.signs 32 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460)) = box27938_7_gram5_run32 := by decide +kernel

private def box27938_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram5_run32.bind (run row27938Orientation.signs 8 0x9430431040a9a07690a44372a0726072))).map Grid.toRows)
private def box27938_7_gram5_run64 : Option (Grid 12) := box27938_7_gram5_run64Rows.map Grid.ofRows
private theorem box27938_7_gram5_run64_eq : (box27938_7_gram5_run32.bind (run row27938Orientation.signs 8 0x9430431040a9a07690a44372a0726072)) = box27938_7_gram5_run64 := by decide +kernel

private theorem box27938_7_gram5_run : box27938_7_gram3_right.bind (run row27938Orientation.signs 72 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096408264607286717690) = box27938_7_gram5_run64 :=
  run_from_eq row27938Orientation.signs 32 40 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096408264607286717690 box27938_7_gram5_run0_eq (run_from_eq row27938Orientation.signs 32 8 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460 box27938_7_gram5_run32_eq (box27938_7_gram5_run64_eq))

def box27938_7_gram5 : Tree 12 := .close 72 0x9430431040a9a07690a44372a0726072a2817690946096402130321040a990a4a1748264a0726072a281867184717690946021609640713021307320321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096402130321040a990a48264a0726072a281867176909460216096408264607286717690
private theorem box27938_7_gram5_checked : box27938_7_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27938_7_gram5_run (by decide +kernel)

def box27938_7_gram3 : Tree 12 := .split 4 0xa031a381a1748471 0 7 (74074342346569) box27938_7_gram4 box27938_7_gram5
private theorem box27938_7_gram3_checked : box27938_7_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_7_gram3_run box27938_7_gram3_left_eq box27938_7_gram3_right_eq box27938_7_gram4_checked box27938_7_gram5_checked

def box27938_7_gram1 : Tree 12 := .split 4 0x8653631076906120 1 7 (-83655319121178) box27938_7_gram2 box27938_7_gram3
private theorem box27938_7_gram1_checked : box27938_7_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_7_gram1_run box27938_7_gram1_left_eq box27938_7_gram1_right_eq box27938_7_gram2_checked box27938_7_gram3_checked

private def box27938_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram0_right.bind (run row27938Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27938_7_gram6_run0 : Option (Grid 12) := box27938_7_gram6_run0Rows.map Grid.ofRows
private theorem box27938_7_gram6_run0_eq : (box27938_7_gram0_right.bind (run row27938Orientation.signs 1 0x6120)) = box27938_7_gram6_run0 := by decide +kernel

private theorem box27938_7_gram6_run : box27938_7_gram0_right.bind (run row27938Orientation.signs 1 0x6120) = box27938_7_gram6_run0 :=
  box27938_7_gram6_run0_eq

private def box27938_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram6_run0 0 0 1 7 (-74627105969652) false).map Grid.toRows)
private def box27938_7_gram6_left : Option (Grid 12) := box27938_7_gram6_leftRows.map Grid.ofRows
private theorem box27938_7_gram6_left_eq : splitChild? row27938Orientation.signs box27938_7_gram6_run0 0 0 1 7 (-74627105969652) false = box27938_7_gram6_left := by decide +kernel

private def box27938_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram6_run0 0 0 1 7 (-74627105969652) true).map Grid.toRows)
private def box27938_7_gram6_right : Option (Grid 12) := box27938_7_gram6_rightRows.map Grid.ofRows
private theorem box27938_7_gram6_right_eq : splitChild? row27938Orientation.signs box27938_7_gram6_run0 0 0 1 7 (-74627105969652) true = box27938_7_gram6_right := by decide +kernel

private def box27938_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031731071a4a174))).map Grid.toRows)
private def box27938_7_gram7_run0 : Option (Grid 12) := box27938_7_gram7_run0Rows.map Grid.ofRows
private theorem box27938_7_gram7_run0_eq : (box27938_7_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031731071a4a174)) = box27938_7_gram7_run0 := by decide +kernel

private theorem box27938_7_gram7_run : box27938_7_gram6_left.bind (run row27938Orientation.signs 8 0x60a9a072a281a0717031731071a4a174) = box27938_7_gram7_run0 :=
  box27938_7_gram7_run0_eq

def box27938_7_gram7 : Tree 12 := .close 8 0x60a9a072a281a0717031731071a4a174
private theorem box27938_7_gram7_checked : box27938_7_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27938_7_gram7_run (by decide +kernel)

private def box27938_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram6_right.bind (run row27938Orientation.signs 5 0xa03192a6a381a281a174))).map Grid.toRows)
private def box27938_7_gram8_run0 : Option (Grid 12) := box27938_7_gram8_run0Rows.map Grid.ofRows
private theorem box27938_7_gram8_run0_eq : (box27938_7_gram6_right.bind (run row27938Orientation.signs 5 0xa03192a6a381a281a174)) = box27938_7_gram8_run0 := by decide +kernel

private theorem box27938_7_gram8_run : box27938_7_gram6_right.bind (run row27938Orientation.signs 5 0xa03192a6a381a281a174) = box27938_7_gram8_run0 :=
  box27938_7_gram8_run0_eq

private def box27938_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram8_run0 0 0 0 7 (162309652703518) false).map Grid.toRows)
private def box27938_7_gram8_left : Option (Grid 12) := box27938_7_gram8_leftRows.map Grid.ofRows
private theorem box27938_7_gram8_left_eq : splitChild? row27938Orientation.signs box27938_7_gram8_run0 0 0 0 7 (162309652703518) false = box27938_7_gram8_left := by decide +kernel

private def box27938_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram8_run0 0 0 0 7 (162309652703518) true).map Grid.toRows)
private def box27938_7_gram8_right : Option (Grid 12) := box27938_7_gram8_rightRows.map Grid.ofRows
private theorem box27938_7_gram8_right_eq : splitChild? row27938Orientation.signs box27938_7_gram8_run0 0 0 0 7 (162309652703518) true = box27938_7_gram8_right := by decide +kernel

private def box27938_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram8_left.bind (run row27938Orientation.signs 20 0xa096a086a0948653a07290726072a281867196a07690927094609260216096406310a07260727690))).map Grid.toRows)
private def box27938_7_gram9_run0 : Option (Grid 12) := box27938_7_gram9_run0Rows.map Grid.ofRows
private theorem box27938_7_gram9_run0_eq : (box27938_7_gram8_left.bind (run row27938Orientation.signs 20 0xa096a086a0948653a07290726072a281867196a07690927094609260216096406310a07260727690)) = box27938_7_gram9_run0 := by decide +kernel

private theorem box27938_7_gram9_run : box27938_7_gram8_left.bind (run row27938Orientation.signs 20 0xa096a086a0948653a07290726072a281867196a07690927094609260216096406310a07260727690) = box27938_7_gram9_run0 :=
  box27938_7_gram9_run0_eq

def box27938_7_gram9 : Tree 12 := .close 20 0xa096a086a0948653a07290726072a281867196a07690927094609260216096406310a07260727690
private theorem box27938_7_gram9_checked : box27938_7_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_7_gram9_run (by decide +kernel)

private theorem box27938_7_gram10_run : box27938_7_gram8_right.bind (run row27938Orientation.signs 0 0x0) = box27938_7_gram8_right :=
  run_from_zero row27938Orientation.signs 0 box27938_7_gram8_right

private def box27938_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram8_right 0 0 1 7 (-47735167576982) false).map Grid.toRows)
private def box27938_7_gram10_left : Option (Grid 12) := box27938_7_gram10_leftRows.map Grid.ofRows
private theorem box27938_7_gram10_left_eq : splitChild? row27938Orientation.signs box27938_7_gram8_right 0 0 1 7 (-47735167576982) false = box27938_7_gram10_left := by decide +kernel

private def box27938_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_7_gram8_right 0 0 1 7 (-47735167576982) true).map Grid.toRows)
private def box27938_7_gram10_right : Option (Grid 12) := box27938_7_gram10_rightRows.map Grid.ofRows
private theorem box27938_7_gram10_right_eq : splitChild? row27938Orientation.signs box27938_7_gram8_right 0 0 1 7 (-47735167576982) true = box27938_7_gram10_right := by decide +kernel

private def box27938_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram10_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_7_gram11_run0 : Option (Grid 12) := box27938_7_gram11_run0Rows.map Grid.ofRows
private theorem box27938_7_gram11_run0_eq : (box27938_7_gram10_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_7_gram11_run0 := by decide +kernel

private theorem box27938_7_gram11_run : box27938_7_gram10_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_7_gram11_run0 :=
  box27938_7_gram11_run0_eq

def box27938_7_gram11 : Tree 12 := .close 1 0x7210
private theorem box27938_7_gram11_checked : box27938_7_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27938_7_gram11_run (by decide +kernel)

private def box27938_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_7_gram10_right.bind (run row27938Orientation.signs 8 0x907292409230321021a792a6a2818271))).map Grid.toRows)
private def box27938_7_gram12_run0 : Option (Grid 12) := box27938_7_gram12_run0Rows.map Grid.ofRows
private theorem box27938_7_gram12_run0_eq : (box27938_7_gram10_right.bind (run row27938Orientation.signs 8 0x907292409230321021a792a6a2818271)) = box27938_7_gram12_run0 := by decide +kernel

private theorem box27938_7_gram12_run : box27938_7_gram10_right.bind (run row27938Orientation.signs 8 0x907292409230321021a792a6a2818271) = box27938_7_gram12_run0 :=
  box27938_7_gram12_run0_eq

def box27938_7_gram12 : Tree 12 := .close 8 0x907292409230321021a792a6a2818271
private theorem box27938_7_gram12_checked : box27938_7_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27938_7_gram12_run (by decide +kernel)

def box27938_7_gram10 : Tree 12 := .split 0 0x0 1 7 (-47735167576982) box27938_7_gram11 box27938_7_gram12
private theorem box27938_7_gram10_checked : box27938_7_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_7_gram10_run box27938_7_gram10_left_eq box27938_7_gram10_right_eq box27938_7_gram11_checked box27938_7_gram12_checked

def box27938_7_gram8 : Tree 12 := .split 5 0xa03192a6a381a281a174 0 7 (162309652703518) box27938_7_gram9 box27938_7_gram10
private theorem box27938_7_gram8_checked : box27938_7_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27938_7_gram8_run box27938_7_gram8_left_eq box27938_7_gram8_right_eq box27938_7_gram9_checked box27938_7_gram10_checked

def box27938_7_gram6 : Tree 12 := .split 1 0x6120 1 7 (-74627105969652) box27938_7_gram7 box27938_7_gram8
private theorem box27938_7_gram6_checked : box27938_7_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_7_gram6_run box27938_7_gram6_left_eq box27938_7_gram6_right_eq box27938_7_gram7_checked box27938_7_gram8_checked

def box27938_7_gram0 : Tree 12 := .split 21 0x213032107132213032102130321096402130321094609640213032102130321094602160964076426042 0 7 (118191997525044) box27938_7_gram1 box27938_7_gram6
private theorem box27938_7_gram0_checked : box27938_7_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_7_start = true :=
  Tree.checkToFrom_split_eq box27938_7_gram0_run box27938_7_gram0_left_eq box27938_7_gram0_right_eq box27938_7_gram1_checked box27938_7_gram6_checked

def box27938_7 : CoherenceTree 12 := .box box27938_7_gram0

theorem box27938_7_checked : box27938_7.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27938_7_gram0)
    box27938_7_start_eq box27938_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
