module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12446_6_start : Option (Grid 12) := box12446_6_startRows.map Grid.ofRows
private theorem box12446_6_start_eq : (some (angleStart row12446Pattern row12446Cuts (206004498580110, 206373934487043))) = box12446_6_start := by decide +kernel

private def box12446_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270))).map Grid.toRows)
private def box12446_6_gram0_run0 : Option (Grid 12) := box12446_6_gram0_run0Rows.map Grid.ofRows
private theorem box12446_6_gram0_run0_eq : (box12446_6_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270)) = box12446_6_gram0_run0 := by decide +kernel

private theorem box12446_6_gram0_run : box12446_6_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270) = box12446_6_gram0_run0 :=
  box12446_6_gram0_run0_eq

private def box12446_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram0_run0 0 0 3 4 (104125013520710) false).map Grid.toRows)
private def box12446_6_gram0_left : Option (Grid 12) := box12446_6_gram0_leftRows.map Grid.ofRows
private theorem box12446_6_gram0_left_eq : splitChild? row12446Orientation.signs box12446_6_gram0_run0 0 0 3 4 (104125013520710) false = box12446_6_gram0_left := by decide +kernel

private def box12446_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram0_run0 0 0 3 4 (104125013520710) true).map Grid.toRows)
private def box12446_6_gram0_right : Option (Grid 12) := box12446_6_gram0_rightRows.map Grid.ofRows
private theorem box12446_6_gram0_right_eq : splitChild? row12446Orientation.signs box12446_6_gram0_run0 0 0 3 4 (104125013520710) true = box12446_6_gram0_right := by decide +kernel

private theorem box12446_6_gram1_run : box12446_6_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_6_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_6_gram0_left

private def box12446_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram0_left 0 0 3 10 (-104643772680432) false).map Grid.toRows)
private def box12446_6_gram1_left : Option (Grid 12) := box12446_6_gram1_leftRows.map Grid.ofRows
private theorem box12446_6_gram1_left_eq : splitChild? row12446Orientation.signs box12446_6_gram0_left 0 0 3 10 (-104643772680432) false = box12446_6_gram1_left := by decide +kernel

private def box12446_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram0_left 0 0 3 10 (-104643772680432) true).map Grid.toRows)
private def box12446_6_gram1_right : Option (Grid 12) := box12446_6_gram1_rightRows.map Grid.ofRows
private theorem box12446_6_gram1_right_eq : splitChild? row12446Orientation.signs box12446_6_gram0_left 0 0 3 10 (-104643772680432) true = box12446_6_gram1_right := by decide +kernel

private def box12446_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box12446_6_gram2_run0 : Option (Grid 12) := box12446_6_gram2_run0Rows.map Grid.ofRows
private theorem box12446_6_gram2_run0_eq : (box12446_6_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831)) = box12446_6_gram2_run0 := by decide +kernel

private theorem box12446_6_gram2_run : box12446_6_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831) = box12446_6_gram2_run0 :=
  box12446_6_gram2_run0_eq

private def box12446_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram2_run0 0 0 3 4 (62094560803344) false).map Grid.toRows)
private def box12446_6_gram2_left : Option (Grid 12) := box12446_6_gram2_leftRows.map Grid.ofRows
private theorem box12446_6_gram2_left_eq : splitChild? row12446Orientation.signs box12446_6_gram2_run0 0 0 3 4 (62094560803344) false = box12446_6_gram2_left := by decide +kernel

private def box12446_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram2_run0 0 0 3 4 (62094560803344) true).map Grid.toRows)
private def box12446_6_gram2_right : Option (Grid 12) := box12446_6_gram2_rightRows.map Grid.ofRows
private theorem box12446_6_gram2_right_eq : splitChild? row12446Orientation.signs box12446_6_gram2_run0 0 0 3 4 (62094560803344) true = box12446_6_gram2_right := by decide +kernel

private def box12446_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394))).map Grid.toRows)
private def box12446_6_gram3_run0 : Option (Grid 12) := box12446_6_gram3_run0Rows.map Grid.ofRows
private theorem box12446_6_gram3_run0_eq : (box12446_6_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394)) = box12446_6_gram3_run0 := by decide +kernel

private theorem box12446_6_gram3_run : box12446_6_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394) = box12446_6_gram3_run0 :=
  box12446_6_gram3_run0_eq

private def box12446_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram3_run0 0 0 3 10 (-137661894199710) false).map Grid.toRows)
private def box12446_6_gram3_left : Option (Grid 12) := box12446_6_gram3_leftRows.map Grid.ofRows
private theorem box12446_6_gram3_left_eq : splitChild? row12446Orientation.signs box12446_6_gram3_run0 0 0 3 10 (-137661894199710) false = box12446_6_gram3_left := by decide +kernel

private def box12446_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram3_run0 0 0 3 10 (-137661894199710) true).map Grid.toRows)
private def box12446_6_gram3_right : Option (Grid 12) := box12446_6_gram3_rightRows.map Grid.ofRows
private theorem box12446_6_gram3_right_eq : splitChild? row12446Orientation.signs box12446_6_gram3_run0 0 0 3 10 (-137661894199710) true = box12446_6_gram3_right := by decide +kernel

private def box12446_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a8b19853a7b9a4b3a463a4a89484a381a3ba43a543))).map Grid.toRows)
private def box12446_6_gram4_run0 : Option (Grid 12) := box12446_6_gram4_run0Rows.map Grid.ofRows
private theorem box12446_6_gram4_run0_eq : (box12446_6_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a8b19853a7b9a4b3a463a4a89484a381a3ba43a543)) = box12446_6_gram4_run0 := by decide +kernel

private theorem box12446_6_gram4_run : box12446_6_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a8b19853a7b9a4b3a463a4a89484a381a3ba43a543) = box12446_6_gram4_run0 :=
  box12446_6_gram4_run0_eq

def box12446_6_gram4 : Tree 12 := .close 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a8b19853a7b9a4b3a463a4a89484a381a3ba43a543
private theorem box12446_6_gram4_checked : box12446_6_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_6_gram4_run (by decide +kernel)

private theorem box12446_6_gram5_run : box12446_6_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_6_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_6_gram3_right

private def box12446_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram3_right 0 0 3 4 (41079334444661) false).map Grid.toRows)
private def box12446_6_gram5_left : Option (Grid 12) := box12446_6_gram5_leftRows.map Grid.ofRows
private theorem box12446_6_gram5_left_eq : splitChild? row12446Orientation.signs box12446_6_gram3_right 0 0 3 4 (41079334444661) false = box12446_6_gram5_left := by decide +kernel

private def box12446_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram3_right 0 0 3 4 (41079334444661) true).map Grid.toRows)
private def box12446_6_gram5_right : Option (Grid 12) := box12446_6_gram5_rightRows.map Grid.ofRows
private theorem box12446_6_gram5_right_eq : splitChild? row12446Orientation.signs box12446_6_gram3_right 0 0 3 4 (41079334444661) true = box12446_6_gram5_right := by decide +kernel

private def box12446_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram5_left.bind (run row12446Orientation.signs 1 0xb364))).map Grid.toRows)
private def box12446_6_gram6_run0 : Option (Grid 12) := box12446_6_gram6_run0Rows.map Grid.ofRows
private theorem box12446_6_gram6_run0_eq : (box12446_6_gram5_left.bind (run row12446Orientation.signs 1 0xb364)) = box12446_6_gram6_run0 := by decide +kernel

private theorem box12446_6_gram6_run : box12446_6_gram5_left.bind (run row12446Orientation.signs 1 0xb364) = box12446_6_gram6_run0 :=
  box12446_6_gram6_run0_eq

private def box12446_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram6_run0 0 0 3 10 (-121152833440071) false).map Grid.toRows)
private def box12446_6_gram6_left : Option (Grid 12) := box12446_6_gram6_leftRows.map Grid.ofRows
private theorem box12446_6_gram6_left_eq : splitChild? row12446Orientation.signs box12446_6_gram6_run0 0 0 3 10 (-121152833440071) false = box12446_6_gram6_left := by decide +kernel

private def box12446_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram6_run0 0 0 3 10 (-121152833440071) true).map Grid.toRows)
private def box12446_6_gram6_right : Option (Grid 12) := box12446_6_gram6_rightRows.map Grid.ofRows
private theorem box12446_6_gram6_right_eq : splitChild? row12446Orientation.signs box12446_6_gram6_run0 0 0 3 10 (-121152833440071) true = box12446_6_gram6_right := by decide +kernel

private theorem box12446_6_gram7_run : box12446_6_gram6_left.bind (run row12446Orientation.signs 0 0x0) = box12446_6_gram6_left :=
  run_from_zero row12446Orientation.signs 0 box12446_6_gram6_left

private def box12446_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram6_left 0 0 3 4 (30571721265319) false).map Grid.toRows)
private def box12446_6_gram7_left : Option (Grid 12) := box12446_6_gram7_leftRows.map Grid.ofRows
private theorem box12446_6_gram7_left_eq : splitChild? row12446Orientation.signs box12446_6_gram6_left 0 0 3 4 (30571721265319) false = box12446_6_gram7_left := by decide +kernel

private def box12446_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram6_left 0 0 3 4 (30571721265319) true).map Grid.toRows)
private def box12446_6_gram7_right : Option (Grid 12) := box12446_6_gram7_rightRows.map Grid.ofRows
private theorem box12446_6_gram7_right_eq : splitChild? row12446Orientation.signs box12446_6_gram6_left 0 0 3 4 (30571721265319) true = box12446_6_gram7_right := by decide +kernel

private def box12446_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031))).map Grid.toRows)
private def box12446_6_gram8_run0 : Option (Grid 12) := box12446_6_gram8_run0Rows.map Grid.ofRows
private theorem box12446_6_gram8_run0_eq : (box12446_6_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031)) = box12446_6_gram8_run0 := by decide +kernel

private theorem box12446_6_gram8_run : box12446_6_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031) = box12446_6_gram8_run0 :=
  box12446_6_gram8_run0_eq

def box12446_6_gram8 : Tree 12 := .close 12 0xb2644253b2433240b36442533240421053a763a4a5434031
private theorem box12446_6_gram8_checked : box12446_6_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_6_gram8_run (by decide +kernel)

private def box12446_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box12446_6_gram9_run0 : Option (Grid 12) := box12446_6_gram9_run0Rows.map Grid.ofRows
private theorem box12446_6_gram9_run0_eq : (box12446_6_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031)) = box12446_6_gram9_run0 := by decide +kernel

private theorem box12446_6_gram9_run : box12446_6_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031) = box12446_6_gram9_run0 :=
  box12446_6_gram9_run0_eq

def box12446_6_gram9 : Tree 12 := .close 4 0x643063a460434031
private theorem box12446_6_gram9_checked : box12446_6_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram9_run (by decide +kernel)

def box12446_6_gram7 : Tree 12 := .split 0 0x0 3 4 (30571721265319) box12446_6_gram8 box12446_6_gram9
private theorem box12446_6_gram7_checked : box12446_6_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram7_run box12446_6_gram7_left_eq box12446_6_gram7_right_eq box12446_6_gram8_checked box12446_6_gram9_checked

private def box12446_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram6_right.bind (run row12446Orientation.signs 8 0x53a721304253a543327093a470a3a031))).map Grid.toRows)
private def box12446_6_gram10_run0 : Option (Grid 12) := box12446_6_gram10_run0Rows.map Grid.ofRows
private theorem box12446_6_gram10_run0_eq : (box12446_6_gram6_right.bind (run row12446Orientation.signs 8 0x53a721304253a543327093a470a3a031)) = box12446_6_gram10_run0 := by decide +kernel

private theorem box12446_6_gram10_run : box12446_6_gram6_right.bind (run row12446Orientation.signs 8 0x53a721304253a543327093a470a3a031) = box12446_6_gram10_run0 :=
  box12446_6_gram10_run0_eq

private def box12446_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram10_run0 0 0 3 4 (30571721265319) false).map Grid.toRows)
private def box12446_6_gram10_left : Option (Grid 12) := box12446_6_gram10_leftRows.map Grid.ofRows
private theorem box12446_6_gram10_left_eq : splitChild? row12446Orientation.signs box12446_6_gram10_run0 0 0 3 4 (30571721265319) false = box12446_6_gram10_left := by decide +kernel

private def box12446_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram10_run0 0 0 3 4 (30571721265319) true).map Grid.toRows)
private def box12446_6_gram10_right : Option (Grid 12) := box12446_6_gram10_rightRows.map Grid.ofRows
private theorem box12446_6_gram10_right_eq : splitChild? row12446Orientation.signs box12446_6_gram10_run0 0 0 3 4 (30571721265319) true = box12446_6_gram10_right := by decide +kernel

private def box12446_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram10_left.bind (run row12446Orientation.signs 23 0x4320421042b632b5b24342a1a230213053a732b5b3848493a543b24332404210b39853a793a4b943a543a0434031))).map Grid.toRows)
private def box12446_6_gram11_run0 : Option (Grid 12) := box12446_6_gram11_run0Rows.map Grid.ofRows
private theorem box12446_6_gram11_run0_eq : (box12446_6_gram10_left.bind (run row12446Orientation.signs 23 0x4320421042b632b5b24342a1a230213053a732b5b3848493a543b24332404210b39853a793a4b943a543a0434031)) = box12446_6_gram11_run0 := by decide +kernel

private theorem box12446_6_gram11_run : box12446_6_gram10_left.bind (run row12446Orientation.signs 23 0x4320421042b632b5b24342a1a230213053a732b5b3848493a543b24332404210b39853a793a4b943a543a0434031) = box12446_6_gram11_run0 :=
  box12446_6_gram11_run0_eq

def box12446_6_gram11 : Tree 12 := .close 23 0x4320421042b632b5b24342a1a230213053a732b5b3848493a543b24332404210b39853a793a4b943a543a0434031
private theorem box12446_6_gram11_checked : box12446_6_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12446_6_gram11_run (by decide +kernel)

private def box12446_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031))).map Grid.toRows)
private def box12446_6_gram12_run0 : Option (Grid 12) := box12446_6_gram12_run0Rows.map Grid.ofRows
private theorem box12446_6_gram12_run0_eq : (box12446_6_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031)) = box12446_6_gram12_run0 := by decide +kernel

private theorem box12446_6_gram12_run : box12446_6_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031) = box12446_6_gram12_run0 :=
  box12446_6_gram12_run0_eq

def box12446_6_gram12 : Tree 12 := .close 8 0x6043603263403240421063a460434031
private theorem box12446_6_gram12_checked : box12446_6_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram12_run (by decide +kernel)

def box12446_6_gram10 : Tree 12 := .split 8 0x53a721304253a543327093a470a3a031 3 4 (30571721265319) box12446_6_gram11 box12446_6_gram12
private theorem box12446_6_gram10_checked : box12446_6_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_6_gram10_run box12446_6_gram10_left_eq box12446_6_gram10_right_eq box12446_6_gram11_checked box12446_6_gram12_checked

def box12446_6_gram6 : Tree 12 := .split 1 0xb364 3 10 (-121152833440071) box12446_6_gram7 box12446_6_gram10
private theorem box12446_6_gram6_checked : box12446_6_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram6_run box12446_6_gram6_left_eq box12446_6_gram6_right_eq box12446_6_gram7_checked box12446_6_gram10_checked

private def box12446_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031))).map Grid.toRows)
private def box12446_6_gram13_run0 : Option (Grid 12) := box12446_6_gram13_run0Rows.map Grid.ofRows
private theorem box12446_6_gram13_run0_eq : (box12446_6_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031)) = box12446_6_gram13_run0 := by decide +kernel

private theorem box12446_6_gram13_run : box12446_6_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031) = box12446_6_gram13_run0 :=
  box12446_6_gram13_run0_eq

def box12446_6_gram13 : Tree 12 := .close 7 0x43606340432063a4425360434031
private theorem box12446_6_gram13_checked : box12446_6_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram13_run (by decide +kernel)

def box12446_6_gram5 : Tree 12 := .split 0 0x0 3 4 (41079334444661) box12446_6_gram6 box12446_6_gram13
private theorem box12446_6_gram5_checked : box12446_6_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_6_gram5_run box12446_6_gram5_left_eq box12446_6_gram5_right_eq box12446_6_gram6_checked box12446_6_gram13_checked

def box12446_6_gram3 : Tree 12 := .split 2 0x63a4a394 3 10 (-137661894199710) box12446_6_gram4 box12446_6_gram5
private theorem box12446_6_gram3_checked : box12446_6_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram3_run box12446_6_gram3_left_eq box12446_6_gram3_right_eq box12446_6_gram4_checked box12446_6_gram5_checked

private def box12446_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_6_gram14_run0 : Option (Grid 12) := box12446_6_gram14_run0Rows.map Grid.ofRows
private theorem box12446_6_gram14_run0_eq : (box12446_6_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_6_gram14_run0 := by decide +kernel

private theorem box12446_6_gram14_run : box12446_6_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_6_gram14_run0 :=
  box12446_6_gram14_run0_eq

def box12446_6_gram14 : Tree 12 := .close 2 0x43204031
private theorem box12446_6_gram14_checked : box12446_6_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram14_run (by decide +kernel)

def box12446_6_gram2 : Tree 12 := .split 3 0x84a9a083a831 3 4 (62094560803344) box12446_6_gram3 box12446_6_gram14
private theorem box12446_6_gram2_checked : box12446_6_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram2_run box12446_6_gram2_left_eq box12446_6_gram2_right_eq box12446_6_gram3_checked box12446_6_gram14_checked

private theorem box12446_6_gram15_run : box12446_6_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_6_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_6_gram1_right

private def box12446_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram1_right 0 0 3 4 (62094560803344) false).map Grid.toRows)
private def box12446_6_gram15_left : Option (Grid 12) := box12446_6_gram15_leftRows.map Grid.ofRows
private theorem box12446_6_gram15_left_eq : splitChild? row12446Orientation.signs box12446_6_gram1_right 0 0 3 4 (62094560803344) false = box12446_6_gram15_left := by decide +kernel

private def box12446_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram1_right 0 0 3 4 (62094560803344) true).map Grid.toRows)
private def box12446_6_gram15_right : Option (Grid 12) := box12446_6_gram15_rightRows.map Grid.ofRows
private theorem box12446_6_gram15_right_eq : splitChild? row12446Orientation.signs box12446_6_gram1_right 0 0 3 4 (62094560803344) true = box12446_6_gram15_right := by decide +kernel

private theorem box12446_6_gram16_run : box12446_6_gram15_left.bind (run row12446Orientation.signs 0 0x0) = box12446_6_gram15_left :=
  run_from_zero row12446Orientation.signs 0 box12446_6_gram15_left

private def box12446_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram15_left 0 0 3 10 (-66665608684635) false).map Grid.toRows)
private def box12446_6_gram16_left : Option (Grid 12) := box12446_6_gram16_leftRows.map Grid.ofRows
private theorem box12446_6_gram16_left_eq : splitChild? row12446Orientation.signs box12446_6_gram15_left 0 0 3 10 (-66665608684635) false = box12446_6_gram16_left := by decide +kernel

private def box12446_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram15_left 0 0 3 10 (-66665608684635) true).map Grid.toRows)
private def box12446_6_gram16_right : Option (Grid 12) := box12446_6_gram16_rightRows.map Grid.ofRows
private theorem box12446_6_gram16_right_eq : splitChild? row12446Orientation.signs box12446_6_gram15_left 0 0 3 10 (-66665608684635) true = box12446_6_gram16_right := by decide +kernel

private def box12446_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram16_left.bind (run row12446Orientation.signs 7 0x327021307032327070a3a031a083))).map Grid.toRows)
private def box12446_6_gram17_run0 : Option (Grid 12) := box12446_6_gram17_run0Rows.map Grid.ofRows
private theorem box12446_6_gram17_run0_eq : (box12446_6_gram16_left.bind (run row12446Orientation.signs 7 0x327021307032327070a3a031a083)) = box12446_6_gram17_run0 := by decide +kernel

private theorem box12446_6_gram17_run : box12446_6_gram16_left.bind (run row12446Orientation.signs 7 0x327021307032327070a3a031a083) = box12446_6_gram17_run0 :=
  box12446_6_gram17_run0_eq

private def box12446_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram17_run0 0 0 3 4 (41079334444661) false).map Grid.toRows)
private def box12446_6_gram17_left : Option (Grid 12) := box12446_6_gram17_leftRows.map Grid.ofRows
private theorem box12446_6_gram17_left_eq : splitChild? row12446Orientation.signs box12446_6_gram17_run0 0 0 3 4 (41079334444661) false = box12446_6_gram17_left := by decide +kernel

private def box12446_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram17_run0 0 0 3 4 (41079334444661) true).map Grid.toRows)
private def box12446_6_gram17_right : Option (Grid 12) := box12446_6_gram17_rightRows.map Grid.ofRows
private theorem box12446_6_gram17_right_eq : splitChild? row12446Orientation.signs box12446_6_gram17_run0 0 0 3 4 (41079334444661) true = box12446_6_gram17_right := by decide +kernel

private def box12446_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_6_gram18_run0 : Option (Grid 12) := box12446_6_gram18_run0Rows.map Grid.ofRows
private theorem box12446_6_gram18_run0_eq : (box12446_6_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_6_gram18_run0 := by decide +kernel

private theorem box12446_6_gram18_run : box12446_6_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_6_gram18_run0 :=
  box12446_6_gram18_run0_eq

private def box12446_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram18_run0 0 0 3 10 (-85654690682534) false).map Grid.toRows)
private def box12446_6_gram18_left : Option (Grid 12) := box12446_6_gram18_leftRows.map Grid.ofRows
private theorem box12446_6_gram18_left_eq : splitChild? row12446Orientation.signs box12446_6_gram18_run0 0 0 3 10 (-85654690682534) false = box12446_6_gram18_left := by decide +kernel

private def box12446_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram18_run0 0 0 3 10 (-85654690682534) true).map Grid.toRows)
private def box12446_6_gram18_right : Option (Grid 12) := box12446_6_gram18_rightRows.map Grid.ofRows
private theorem box12446_6_gram18_right_eq : splitChild? row12446Orientation.signs box12446_6_gram18_run0 0 0 3 10 (-85654690682534) true = box12446_6_gram18_right := by decide +kernel

private def box12446_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram18_left.bind (run row12446Orientation.signs 5 0x2130327093a470a3a031))).map Grid.toRows)
private def box12446_6_gram19_run0 : Option (Grid 12) := box12446_6_gram19_run0Rows.map Grid.ofRows
private theorem box12446_6_gram19_run0_eq : (box12446_6_gram18_left.bind (run row12446Orientation.signs 5 0x2130327093a470a3a031)) = box12446_6_gram19_run0 := by decide +kernel

private theorem box12446_6_gram19_run : box12446_6_gram18_left.bind (run row12446Orientation.signs 5 0x2130327093a470a3a031) = box12446_6_gram19_run0 :=
  box12446_6_gram19_run0_eq

private def box12446_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram19_run0 0 0 3 4 (30571721265319) false).map Grid.toRows)
private def box12446_6_gram19_left : Option (Grid 12) := box12446_6_gram19_leftRows.map Grid.ofRows
private theorem box12446_6_gram19_left_eq : splitChild? row12446Orientation.signs box12446_6_gram19_run0 0 0 3 4 (30571721265319) false = box12446_6_gram19_left := by decide +kernel

private def box12446_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_6_gram19_run0 0 0 3 4 (30571721265319) true).map Grid.toRows)
private def box12446_6_gram19_right : Option (Grid 12) := box12446_6_gram19_rightRows.map Grid.ofRows
private theorem box12446_6_gram19_right_eq : splitChild? row12446Orientation.signs box12446_6_gram19_run0 0 0 3 4 (30571721265319) true = box12446_6_gram19_right := by decide +kernel

private def box12446_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram19_left.bind (run row12446Orientation.signs 20 0xb062b2404210b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a0434031))).map Grid.toRows)
private def box12446_6_gram20_run0 : Option (Grid 12) := box12446_6_gram20_run0Rows.map Grid.ofRows
private theorem box12446_6_gram20_run0_eq : (box12446_6_gram19_left.bind (run row12446Orientation.signs 20 0xb062b2404210b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a0434031)) = box12446_6_gram20_run0 := by decide +kernel

private theorem box12446_6_gram20_run : box12446_6_gram19_left.bind (run row12446Orientation.signs 20 0xb062b2404210b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a0434031) = box12446_6_gram20_run0 :=
  box12446_6_gram20_run0_eq

def box12446_6_gram20 : Tree 12 := .close 20 0xb062b2404210b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a0434031
private theorem box12446_6_gram20_checked : box12446_6_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12446_6_gram20_run (by decide +kernel)

private def box12446_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031))).map Grid.toRows)
private def box12446_6_gram21_run0 : Option (Grid 12) := box12446_6_gram21_run0Rows.map Grid.ofRows
private theorem box12446_6_gram21_run0_eq : (box12446_6_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031)) = box12446_6_gram21_run0 := by decide +kernel

private theorem box12446_6_gram21_run : box12446_6_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031) = box12446_6_gram21_run0 :=
  box12446_6_gram21_run0_eq

def box12446_6_gram21 : Tree 12 := .close 8 0x32a663a03240a230421063a4a0434031
private theorem box12446_6_gram21_checked : box12446_6_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram21_run (by decide +kernel)

def box12446_6_gram19 : Tree 12 := .split 5 0x2130327093a470a3a031 3 4 (30571721265319) box12446_6_gram20 box12446_6_gram21
private theorem box12446_6_gram19_checked : box12446_6_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram19_run box12446_6_gram19_left_eq box12446_6_gram19_right_eq box12446_6_gram20_checked box12446_6_gram21_checked

private def box12446_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram18_right.bind (run row12446Orientation.signs 21 0x321032a621a6638421a3a23021306120321086b421a38493604363a02130321093a421a3a043a031a230))).map Grid.toRows)
private def box12446_6_gram22_run0 : Option (Grid 12) := box12446_6_gram22_run0Rows.map Grid.ofRows
private theorem box12446_6_gram22_run0_eq : (box12446_6_gram18_right.bind (run row12446Orientation.signs 21 0x321032a621a6638421a3a23021306120321086b421a38493604363a02130321093a421a3a043a031a230)) = box12446_6_gram22_run0 := by decide +kernel

private theorem box12446_6_gram22_run : box12446_6_gram18_right.bind (run row12446Orientation.signs 21 0x321032a621a6638421a3a23021306120321086b421a38493604363a02130321093a421a3a043a031a230) = box12446_6_gram22_run0 :=
  box12446_6_gram22_run0_eq

def box12446_6_gram22 : Tree 12 := .close 21 0x321032a621a6638421a3a23021306120321086b421a38493604363a02130321093a421a3a043a031a230
private theorem box12446_6_gram22_checked : box12446_6_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram22_run (by decide +kernel)

def box12446_6_gram18 : Tree 12 := .split 2 0x63a44031 3 10 (-85654690682534) box12446_6_gram19 box12446_6_gram22
private theorem box12446_6_gram18_checked : box12446_6_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram18_run box12446_6_gram18_left_eq box12446_6_gram18_right_eq box12446_6_gram19_checked box12446_6_gram22_checked

private def box12446_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b2646342423132402140421063a442534031))).map Grid.toRows)
private def box12446_6_gram23_run0 : Option (Grid 12) := box12446_6_gram23_run0Rows.map Grid.ofRows
private theorem box12446_6_gram23_run0_eq : (box12446_6_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b2646342423132402140421063a442534031)) = box12446_6_gram23_run0 := by decide +kernel

private theorem box12446_6_gram23_run : box12446_6_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b2646342423132402140421063a442534031) = box12446_6_gram23_run0 :=
  box12446_6_gram23_run0_eq

def box12446_6_gram23 : Tree 12 := .close 11 0x32b4b364b2646342423132402140421063a442534031
private theorem box12446_6_gram23_checked : box12446_6_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram23_run (by decide +kernel)

def box12446_6_gram17 : Tree 12 := .split 7 0x327021307032327070a3a031a083 3 4 (41079334444661) box12446_6_gram18 box12446_6_gram23
private theorem box12446_6_gram17_checked : box12446_6_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram17_run box12446_6_gram17_left_eq box12446_6_gram17_right_eq box12446_6_gram18_checked box12446_6_gram23_checked

private def box12446_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram16_right.bind (run row12446Orientation.signs 10 0x72a6a2317621723021306120321021a370a3a031))).map Grid.toRows)
private def box12446_6_gram24_run0 : Option (Grid 12) := box12446_6_gram24_run0Rows.map Grid.ofRows
private theorem box12446_6_gram24_run0_eq : (box12446_6_gram16_right.bind (run row12446Orientation.signs 10 0x72a6a2317621723021306120321021a370a3a031)) = box12446_6_gram24_run0 := by decide +kernel

private theorem box12446_6_gram24_run : box12446_6_gram16_right.bind (run row12446Orientation.signs 10 0x72a6a2317621723021306120321021a370a3a031) = box12446_6_gram24_run0 :=
  box12446_6_gram24_run0_eq

def box12446_6_gram24 : Tree 12 := .close 10 0x72a6a2317621723021306120321021a370a3a031
private theorem box12446_6_gram24_checked : box12446_6_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram24_run (by decide +kernel)

def box12446_6_gram16 : Tree 12 := .split 0 0x0 3 10 (-66665608684635) box12446_6_gram17 box12446_6_gram24
private theorem box12446_6_gram16_checked : box12446_6_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram16_run box12446_6_gram16_left_eq box12446_6_gram16_right_eq box12446_6_gram17_checked box12446_6_gram24_checked

private def box12446_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_6_gram25_run0 : Option (Grid 12) := box12446_6_gram25_run0Rows.map Grid.ofRows
private theorem box12446_6_gram25_run0_eq : (box12446_6_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_6_gram25_run0 := by decide +kernel

private theorem box12446_6_gram25_run : box12446_6_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_6_gram25_run0 :=
  box12446_6_gram25_run0_eq

def box12446_6_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_6_gram25_checked : box12446_6_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram25_run (by decide +kernel)

def box12446_6_gram15 : Tree 12 := .split 0 0x0 3 4 (62094560803344) box12446_6_gram16 box12446_6_gram25
private theorem box12446_6_gram15_checked : box12446_6_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_6_gram15_run box12446_6_gram15_left_eq box12446_6_gram15_right_eq box12446_6_gram16_checked box12446_6_gram25_checked

def box12446_6_gram1 : Tree 12 := .split 0 0x0 3 10 (-104643772680432) box12446_6_gram2 box12446_6_gram15
private theorem box12446_6_gram1_checked : box12446_6_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_6_gram1_run box12446_6_gram1_left_eq box12446_6_gram1_right_eq box12446_6_gram2_checked box12446_6_gram15_checked

private def box12446_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_6_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_6_gram26_run0 : Option (Grid 12) := box12446_6_gram26_run0Rows.map Grid.ofRows
private theorem box12446_6_gram26_run0_eq : (box12446_6_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_6_gram26_run0 := by decide +kernel

private theorem box12446_6_gram26_run : box12446_6_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_6_gram26_run0 :=
  box12446_6_gram26_run0_eq

def box12446_6_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_6_gram26_checked : box12446_6_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_6_gram26_run (by decide +kernel)

def box12446_6_gram0 : Tree 12 := .split 6 0x2130a27663b461a4a0723270 3 4 (104125013520710) box12446_6_gram1 box12446_6_gram26
private theorem box12446_6_gram0_checked : box12446_6_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_6_start = true :=
  Tree.checkToFrom_split_eq box12446_6_gram0_run box12446_6_gram0_left_eq box12446_6_gram0_right_eq box12446_6_gram1_checked box12446_6_gram26_checked

def box12446_6 : CoherenceTree 12 := .box box12446_6_gram0

theorem box12446_6_checked : box12446_6.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12446_6_gram0)
    box12446_6_start_eq box12446_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
