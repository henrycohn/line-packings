module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12446_5_start : Option (Grid 12) := box12446_5_startRows.map Grid.ofRows
private theorem box12446_5_start_eq : (some (angleStart row12446Pattern row12446Cuts (205635062673177, 206004498580110))) = box12446_5_start := by decide +kernel

private def box12446_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_start.bind (run row12446Orientation.signs 5 0x2130a27663b461a43270))).map Grid.toRows)
private def box12446_5_gram0_run0 : Option (Grid 12) := box12446_5_gram0_run0Rows.map Grid.ofRows
private theorem box12446_5_gram0_run0_eq : (box12446_5_start.bind (run row12446Orientation.signs 5 0x2130a27663b461a43270)) = box12446_5_gram0_run0 := by decide +kernel

private theorem box12446_5_gram0_run : box12446_5_start.bind (run row12446Orientation.signs 5 0x2130a27663b461a43270) = box12446_5_gram0_run0 :=
  box12446_5_gram0_run0_eq

private def box12446_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram0_run0 0 0 3 4 (104008834392724) false).map Grid.toRows)
private def box12446_5_gram0_left : Option (Grid 12) := box12446_5_gram0_leftRows.map Grid.ofRows
private theorem box12446_5_gram0_left_eq : splitChild? row12446Orientation.signs box12446_5_gram0_run0 0 0 3 4 (104008834392724) false = box12446_5_gram0_left := by decide +kernel

private def box12446_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram0_run0 0 0 3 4 (104008834392724) true).map Grid.toRows)
private def box12446_5_gram0_right : Option (Grid 12) := box12446_5_gram0_rightRows.map Grid.ofRows
private theorem box12446_5_gram0_right_eq : splitChild? row12446Orientation.signs box12446_5_gram0_run0 0 0 3 4 (104008834392724) true = box12446_5_gram0_right := by decide +kernel

private theorem box12446_5_gram1_run : box12446_5_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_5_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_5_gram0_left

private def box12446_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram0_left 0 0 3 10 (-104534428700003) false).map Grid.toRows)
private def box12446_5_gram1_left : Option (Grid 12) := box12446_5_gram1_leftRows.map Grid.ofRows
private theorem box12446_5_gram1_left_eq : splitChild? row12446Orientation.signs box12446_5_gram0_left 0 0 3 10 (-104534428700003) false = box12446_5_gram1_left := by decide +kernel

private def box12446_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram0_left 0 0 3 10 (-104534428700003) true).map Grid.toRows)
private def box12446_5_gram1_right : Option (Grid 12) := box12446_5_gram1_rightRows.map Grid.ofRows
private theorem box12446_5_gram1_right_eq : splitChild? row12446Orientation.signs box12446_5_gram0_left 0 0 3 10 (-104534428700003) true = box12446_5_gram1_right := by decide +kernel

private def box12446_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram1_left.bind (run row12446Orientation.signs 2 0x84a9a831))).map Grid.toRows)
private def box12446_5_gram2_run0 : Option (Grid 12) := box12446_5_gram2_run0Rows.map Grid.ofRows
private theorem box12446_5_gram2_run0_eq : (box12446_5_gram1_left.bind (run row12446Orientation.signs 2 0x84a9a831)) = box12446_5_gram2_run0 := by decide +kernel

private theorem box12446_5_gram2_run : box12446_5_gram1_left.bind (run row12446Orientation.signs 2 0x84a9a831) = box12446_5_gram2_run0 :=
  box12446_5_gram2_run0_eq

private def box12446_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram2_run0 0 0 3 4 (61496194315205) false).map Grid.toRows)
private def box12446_5_gram2_left : Option (Grid 12) := box12446_5_gram2_leftRows.map Grid.ofRows
private theorem box12446_5_gram2_left_eq : splitChild? row12446Orientation.signs box12446_5_gram2_run0 0 0 3 4 (61496194315205) false = box12446_5_gram2_left := by decide +kernel

private def box12446_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram2_run0 0 0 3 4 (61496194315205) true).map Grid.toRows)
private def box12446_5_gram2_right : Option (Grid 12) := box12446_5_gram2_rightRows.map Grid.ofRows
private theorem box12446_5_gram2_right_eq : splitChild? row12446Orientation.signs box12446_5_gram2_run0 0 0 3 4 (61496194315205) true = box12446_5_gram2_right := by decide +kernel

private def box12446_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031))).map Grid.toRows)
private def box12446_5_gram3_run0 : Option (Grid 12) := box12446_5_gram3_run0Rows.map Grid.ofRows
private theorem box12446_5_gram3_run0_eq : (box12446_5_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031)) = box12446_5_gram3_run0 := by decide +kernel

private theorem box12446_5_gram3_run : box12446_5_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031) = box12446_5_gram3_run0 :=
  box12446_5_gram3_run0_eq

private def box12446_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram3_run0 0 0 3 10 (-138348643912153) false).map Grid.toRows)
private def box12446_5_gram3_left : Option (Grid 12) := box12446_5_gram3_leftRows.map Grid.ofRows
private theorem box12446_5_gram3_left_eq : splitChild? row12446Orientation.signs box12446_5_gram3_run0 0 0 3 10 (-138348643912153) false = box12446_5_gram3_left := by decide +kernel

private def box12446_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram3_run0 0 0 3 10 (-138348643912153) true).map Grid.toRows)
private def box12446_5_gram3_right : Option (Grid 12) := box12446_5_gram3_rightRows.map Grid.ofRows
private theorem box12446_5_gram3_right_eq : splitChild? row12446Orientation.signs box12446_5_gram3_run0 0 0 3 10 (-138348643912153) true = box12446_5_gram3_right := by decide +kernel

private def box12446_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram3_left.bind (run row12446Orientation.signs 24 0x402142302130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543))).map Grid.toRows)
private def box12446_5_gram4_run0 : Option (Grid 12) := box12446_5_gram4_run0Rows.map Grid.ofRows
private theorem box12446_5_gram4_run0_eq : (box12446_5_gram3_left.bind (run row12446Orientation.signs 24 0x402142302130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543)) = box12446_5_gram4_run0 := by decide +kernel

private theorem box12446_5_gram4_run : box12446_5_gram3_left.bind (run row12446Orientation.signs 24 0x402142302130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543) = box12446_5_gram4_run0 :=
  box12446_5_gram4_run0_eq

def box12446_5_gram4 : Tree 12 := .close 24 0x402142302130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543
private theorem box12446_5_gram4_checked : box12446_5_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_5_gram4_run (by decide +kernel)

private theorem box12446_5_gram5_run : box12446_5_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_5_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_5_gram3_right

private def box12446_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram3_right 0 0 3 4 (40239874276445) false).map Grid.toRows)
private def box12446_5_gram5_left : Option (Grid 12) := box12446_5_gram5_leftRows.map Grid.ofRows
private theorem box12446_5_gram5_left_eq : splitChild? row12446Orientation.signs box12446_5_gram3_right 0 0 3 4 (40239874276445) false = box12446_5_gram5_left := by decide +kernel

private def box12446_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram3_right 0 0 3 4 (40239874276445) true).map Grid.toRows)
private def box12446_5_gram5_right : Option (Grid 12) := box12446_5_gram5_rightRows.map Grid.ofRows
private theorem box12446_5_gram5_right_eq : splitChild? row12446Orientation.signs box12446_5_gram3_right 0 0 3 4 (40239874276445) true = box12446_5_gram5_right := by decide +kernel

private def box12446_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram5_left.bind (run row12446Orientation.signs 2 0xb36463a4))).map Grid.toRows)
private def box12446_5_gram6_run0 : Option (Grid 12) := box12446_5_gram6_run0Rows.map Grid.ofRows
private theorem box12446_5_gram6_run0_eq : (box12446_5_gram5_left.bind (run row12446Orientation.signs 2 0xb36463a4)) = box12446_5_gram6_run0 := by decide +kernel

private theorem box12446_5_gram6_run : box12446_5_gram5_left.bind (run row12446Orientation.signs 2 0xb36463a4) = box12446_5_gram6_run0 :=
  box12446_5_gram6_run0_eq

private def box12446_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram6_run0 0 0 3 10 (-121441536306078) false).map Grid.toRows)
private def box12446_5_gram6_left : Option (Grid 12) := box12446_5_gram6_leftRows.map Grid.ofRows
private theorem box12446_5_gram6_left_eq : splitChild? row12446Orientation.signs box12446_5_gram6_run0 0 0 3 10 (-121441536306078) false = box12446_5_gram6_left := by decide +kernel

private def box12446_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram6_run0 0 0 3 10 (-121441536306078) true).map Grid.toRows)
private def box12446_5_gram6_right : Option (Grid 12) := box12446_5_gram6_rightRows.map Grid.ofRows
private theorem box12446_5_gram6_right_eq : splitChild? row12446Orientation.signs box12446_5_gram6_run0 0 0 3 10 (-121441536306078) true = box12446_5_gram6_right := by decide +kernel

private theorem box12446_5_gram7_run : box12446_5_gram6_left.bind (run row12446Orientation.signs 0 0x0) = box12446_5_gram6_left :=
  run_from_zero row12446Orientation.signs 0 box12446_5_gram6_left

private def box12446_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram6_left 0 0 3 4 (29611714257065) false).map Grid.toRows)
private def box12446_5_gram7_left : Option (Grid 12) := box12446_5_gram7_leftRows.map Grid.ofRows
private theorem box12446_5_gram7_left_eq : splitChild? row12446Orientation.signs box12446_5_gram6_left 0 0 3 4 (29611714257065) false = box12446_5_gram7_left := by decide +kernel

private def box12446_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram6_left 0 0 3 4 (29611714257065) true).map Grid.toRows)
private def box12446_5_gram7_right : Option (Grid 12) := box12446_5_gram7_rightRows.map Grid.ofRows
private theorem box12446_5_gram7_right_eq : splitChild? row12446Orientation.signs box12446_5_gram6_left 0 0 3 4 (29611714257065) true = box12446_5_gram7_right := by decide +kernel

private def box12446_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031))).map Grid.toRows)
private def box12446_5_gram8_run0 : Option (Grid 12) := box12446_5_gram8_run0Rows.map Grid.ofRows
private theorem box12446_5_gram8_run0_eq : (box12446_5_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031)) = box12446_5_gram8_run0 := by decide +kernel

private theorem box12446_5_gram8_run : box12446_5_gram7_left.bind (run row12446Orientation.signs 12 0xb2644253b2433240b36442533240421053a763a4a5434031) = box12446_5_gram8_run0 :=
  box12446_5_gram8_run0_eq

def box12446_5_gram8 : Tree 12 := .close 12 0xb2644253b2433240b36442533240421053a763a4a5434031
private theorem box12446_5_gram8_checked : box12446_5_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_5_gram8_run (by decide +kernel)

private def box12446_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box12446_5_gram9_run0 : Option (Grid 12) := box12446_5_gram9_run0Rows.map Grid.ofRows
private theorem box12446_5_gram9_run0_eq : (box12446_5_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031)) = box12446_5_gram9_run0 := by decide +kernel

private theorem box12446_5_gram9_run : box12446_5_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031) = box12446_5_gram9_run0 :=
  box12446_5_gram9_run0_eq

def box12446_5_gram9 : Tree 12 := .close 4 0x643063a460434031
private theorem box12446_5_gram9_checked : box12446_5_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram9_run (by decide +kernel)

def box12446_5_gram7 : Tree 12 := .split 0 0x0 3 4 (29611714257065) box12446_5_gram8 box12446_5_gram9
private theorem box12446_5_gram7_checked : box12446_5_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram7_run box12446_5_gram7_left_eq box12446_5_gram7_right_eq box12446_5_gram8_checked box12446_5_gram9_checked

private def box12446_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram6_right.bind (run row12446Orientation.signs 32 0xb39853a74253b943a543b39853a7b943a543b39853a7b943b398b943a543b39853a7b943a543b39853a7b943a543b39853a7b943b398b943b398b943a543b398b94393a4))).map Grid.toRows)
private def box12446_5_gram10_run0 : Option (Grid 12) := box12446_5_gram10_run0Rows.map Grid.ofRows
private theorem box12446_5_gram10_run0_eq : (box12446_5_gram6_right.bind (run row12446Orientation.signs 32 0xb39853a74253b943a543b39853a7b943a543b39853a7b943b398b943a543b39853a7b943a543b39853a7b943a543b39853a7b943b398b943b398b943a543b398b94393a4)) = box12446_5_gram10_run0 := by decide +kernel

private def box12446_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram10_run0.bind (run row12446Orientation.signs 2 0xb39853a7))).map Grid.toRows)
private def box12446_5_gram10_run32 : Option (Grid 12) := box12446_5_gram10_run32Rows.map Grid.ofRows
private theorem box12446_5_gram10_run32_eq : (box12446_5_gram10_run0.bind (run row12446Orientation.signs 2 0xb39853a7)) = box12446_5_gram10_run32 := by decide +kernel

private theorem box12446_5_gram10_run : box12446_5_gram6_right.bind (run row12446Orientation.signs 34 0xb39853a74253b943a543b39853a7b943a543b39853a7b943b398b943a543b39853a7b943a543b39853a7b943a543b39853a7b943b398b943b398b943a543b398b94393a4) = box12446_5_gram10_run32 :=
  run_from_eq row12446Orientation.signs 32 2 0xb39853a74253b943a543b39853a7b943a543b39853a7b943b398b943a543b39853a7b943a543b39853a7b943a543b39853a7b943b398b943b398b943a543b398b94393a4 box12446_5_gram10_run0_eq (box12446_5_gram10_run32_eq)

private def box12446_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram10_run32 0 0 3 4 (29611714257065) false).map Grid.toRows)
private def box12446_5_gram10_left : Option (Grid 12) := box12446_5_gram10_leftRows.map Grid.ofRows
private theorem box12446_5_gram10_left_eq : splitChild? row12446Orientation.signs box12446_5_gram10_run32 0 0 3 4 (29611714257065) false = box12446_5_gram10_left := by decide +kernel

private def box12446_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram10_run32 0 0 3 4 (29611714257065) true).map Grid.toRows)
private def box12446_5_gram10_right : Option (Grid 12) := box12446_5_gram10_rightRows.map Grid.ofRows
private theorem box12446_5_gram10_right_eq : splitChild? row12446Orientation.signs box12446_5_gram10_run32 0 0 3 4 (29611714257065) true = box12446_5_gram10_right := by decide +kernel

private def box12446_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram10_left.bind (run row12446Orientation.signs 17 0x302121404230213042b632b5b3848493b24332404210b39853a793a4b943a5434031))).map Grid.toRows)
private def box12446_5_gram11_run0 : Option (Grid 12) := box12446_5_gram11_run0Rows.map Grid.ofRows
private theorem box12446_5_gram11_run0_eq : (box12446_5_gram10_left.bind (run row12446Orientation.signs 17 0x302121404230213042b632b5b3848493b24332404210b39853a793a4b943a5434031)) = box12446_5_gram11_run0 := by decide +kernel

private theorem box12446_5_gram11_run : box12446_5_gram10_left.bind (run row12446Orientation.signs 17 0x302121404230213042b632b5b3848493b24332404210b39853a793a4b943a5434031) = box12446_5_gram11_run0 :=
  box12446_5_gram11_run0_eq

def box12446_5_gram11 : Tree 12 := .close 17 0x302121404230213042b632b5b3848493b24332404210b39853a793a4b943a5434031
private theorem box12446_5_gram11_checked : box12446_5_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12446_5_gram11_run (by decide +kernel)

private def box12446_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram10_right.bind (run row12446Orientation.signs 7 0x604360326340324063a460434031))).map Grid.toRows)
private def box12446_5_gram12_run0 : Option (Grid 12) := box12446_5_gram12_run0Rows.map Grid.ofRows
private theorem box12446_5_gram12_run0_eq : (box12446_5_gram10_right.bind (run row12446Orientation.signs 7 0x604360326340324063a460434031)) = box12446_5_gram12_run0 := by decide +kernel

private theorem box12446_5_gram12_run : box12446_5_gram10_right.bind (run row12446Orientation.signs 7 0x604360326340324063a460434031) = box12446_5_gram12_run0 :=
  box12446_5_gram12_run0_eq

def box12446_5_gram12 : Tree 12 := .close 7 0x604360326340324063a460434031
private theorem box12446_5_gram12_checked : box12446_5_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram12_run (by decide +kernel)

def box12446_5_gram10 : Tree 12 := .split 34 0xb39853a74253b943a543b39853a7b943a543b39853a7b943b398b943a543b39853a7b943a543b39853a7b943a543b39853a7b943b398b943b398b943a543b398b94393a4 3 4 (29611714257065) box12446_5_gram11 box12446_5_gram12
private theorem box12446_5_gram10_checked : box12446_5_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_5_gram10_run box12446_5_gram10_left_eq box12446_5_gram10_right_eq box12446_5_gram11_checked box12446_5_gram12_checked

def box12446_5_gram6 : Tree 12 := .split 2 0xb36463a4 3 10 (-121441536306078) box12446_5_gram7 box12446_5_gram10
private theorem box12446_5_gram6_checked : box12446_5_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram6_run box12446_5_gram6_left_eq box12446_5_gram6_right_eq box12446_5_gram7_checked box12446_5_gram10_checked

private def box12446_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031))).map Grid.toRows)
private def box12446_5_gram13_run0 : Option (Grid 12) := box12446_5_gram13_run0Rows.map Grid.ofRows
private theorem box12446_5_gram13_run0_eq : (box12446_5_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031)) = box12446_5_gram13_run0 := by decide +kernel

private theorem box12446_5_gram13_run : box12446_5_gram5_right.bind (run row12446Orientation.signs 7 0x43606340432063a4425360434031) = box12446_5_gram13_run0 :=
  box12446_5_gram13_run0_eq

def box12446_5_gram13 : Tree 12 := .close 7 0x43606340432063a4425360434031
private theorem box12446_5_gram13_checked : box12446_5_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram13_run (by decide +kernel)

def box12446_5_gram5 : Tree 12 := .split 0 0x0 3 4 (40239874276445) box12446_5_gram6 box12446_5_gram13
private theorem box12446_5_gram5_checked : box12446_5_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_5_gram5_run box12446_5_gram5_left_eq box12446_5_gram5_right_eq box12446_5_gram6_checked box12446_5_gram13_checked

def box12446_5_gram3 : Tree 12 := .split 4 0x63a4a39460844031 3 10 (-138348643912153) box12446_5_gram4 box12446_5_gram5
private theorem box12446_5_gram3_checked : box12446_5_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram3_run box12446_5_gram3_left_eq box12446_5_gram3_right_eq box12446_5_gram4_checked box12446_5_gram5_checked

private def box12446_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_5_gram14_run0 : Option (Grid 12) := box12446_5_gram14_run0Rows.map Grid.ofRows
private theorem box12446_5_gram14_run0_eq : (box12446_5_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_5_gram14_run0 := by decide +kernel

private theorem box12446_5_gram14_run : box12446_5_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_5_gram14_run0 :=
  box12446_5_gram14_run0_eq

def box12446_5_gram14 : Tree 12 := .close 2 0x43204031
private theorem box12446_5_gram14_checked : box12446_5_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram14_run (by decide +kernel)

def box12446_5_gram2 : Tree 12 := .split 2 0x84a9a831 3 4 (61496194315205) box12446_5_gram3 box12446_5_gram14
private theorem box12446_5_gram2_checked : box12446_5_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram2_run box12446_5_gram2_left_eq box12446_5_gram2_right_eq box12446_5_gram3_checked box12446_5_gram14_checked

private theorem box12446_5_gram15_run : box12446_5_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_5_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_5_gram1_right

private def box12446_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram1_right 0 0 3 4 (61496194315205) false).map Grid.toRows)
private def box12446_5_gram15_left : Option (Grid 12) := box12446_5_gram15_leftRows.map Grid.ofRows
private theorem box12446_5_gram15_left_eq : splitChild? row12446Orientation.signs box12446_5_gram1_right 0 0 3 4 (61496194315205) false = box12446_5_gram15_left := by decide +kernel

private def box12446_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram1_right 0 0 3 4 (61496194315205) true).map Grid.toRows)
private def box12446_5_gram15_right : Option (Grid 12) := box12446_5_gram15_rightRows.map Grid.ofRows
private theorem box12446_5_gram15_right_eq : splitChild? row12446Orientation.signs box12446_5_gram1_right 0 0 3 4 (61496194315205) true = box12446_5_gram15_right := by decide +kernel

private theorem box12446_5_gram16_run : box12446_5_gram15_left.bind (run row12446Orientation.signs 0 0x0) = box12446_5_gram15_left :=
  run_from_zero row12446Orientation.signs 0 box12446_5_gram15_left

private def box12446_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram15_left 0 0 3 10 (-65610845032796) false).map Grid.toRows)
private def box12446_5_gram16_left : Option (Grid 12) := box12446_5_gram16_leftRows.map Grid.ofRows
private theorem box12446_5_gram16_left_eq : splitChild? row12446Orientation.signs box12446_5_gram15_left 0 0 3 10 (-65610845032796) false = box12446_5_gram16_left := by decide +kernel

private def box12446_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram15_left 0 0 3 10 (-65610845032796) true).map Grid.toRows)
private def box12446_5_gram16_right : Option (Grid 12) := box12446_5_gram16_rightRows.map Grid.ofRows
private theorem box12446_5_gram16_right_eq : splitChild? row12446Orientation.signs box12446_5_gram15_left 0 0 3 10 (-65610845032796) true = box12446_5_gram16_right := by decide +kernel

private def box12446_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram16_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_5_gram17_run0 : Option (Grid 12) := box12446_5_gram17_run0Rows.map Grid.ofRows
private theorem box12446_5_gram17_run0_eq : (box12446_5_gram16_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_5_gram17_run0 := by decide +kernel

private theorem box12446_5_gram17_run : box12446_5_gram16_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_5_gram17_run0 :=
  box12446_5_gram17_run0_eq

private def box12446_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram17_run0 0 0 3 4 (40239874276445) false).map Grid.toRows)
private def box12446_5_gram17_left : Option (Grid 12) := box12446_5_gram17_leftRows.map Grid.ofRows
private theorem box12446_5_gram17_left_eq : splitChild? row12446Orientation.signs box12446_5_gram17_run0 0 0 3 4 (40239874276445) false = box12446_5_gram17_left := by decide +kernel

private def box12446_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram17_run0 0 0 3 4 (40239874276445) true).map Grid.toRows)
private def box12446_5_gram17_right : Option (Grid 12) := box12446_5_gram17_rightRows.map Grid.ofRows
private theorem box12446_5_gram17_right_eq : splitChild? row12446Orientation.signs box12446_5_gram17_run0 0 0 3 4 (40239874276445) true = box12446_5_gram17_right := by decide +kernel

private def box12446_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram17_left.bind (run row12446Orientation.signs 10 0x327070a3a031a094904393a463a4814390414031))).map Grid.toRows)
private def box12446_5_gram18_run0 : Option (Grid 12) := box12446_5_gram18_run0Rows.map Grid.ofRows
private theorem box12446_5_gram18_run0_eq : (box12446_5_gram17_left.bind (run row12446Orientation.signs 10 0x327070a3a031a094904393a463a4814390414031)) = box12446_5_gram18_run0 := by decide +kernel

private theorem box12446_5_gram18_run : box12446_5_gram17_left.bind (run row12446Orientation.signs 10 0x327070a3a031a094904393a463a4814390414031) = box12446_5_gram18_run0 :=
  box12446_5_gram18_run0_eq

private def box12446_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram18_run0 0 0 3 10 (-85072636866400) false).map Grid.toRows)
private def box12446_5_gram18_left : Option (Grid 12) := box12446_5_gram18_leftRows.map Grid.ofRows
private theorem box12446_5_gram18_left_eq : splitChild? row12446Orientation.signs box12446_5_gram18_run0 0 0 3 10 (-85072636866400) false = box12446_5_gram18_left := by decide +kernel

private def box12446_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram18_run0 0 0 3 10 (-85072636866400) true).map Grid.toRows)
private def box12446_5_gram18_right : Option (Grid 12) := box12446_5_gram18_rightRows.map Grid.ofRows
private theorem box12446_5_gram18_right_eq : splitChild? row12446Orientation.signs box12446_5_gram18_run0 0 0 3 10 (-85072636866400) true = box12446_5_gram18_right := by decide +kernel

private def box12446_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram18_left.bind (run row12446Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12446_5_gram19_run0 : Option (Grid 12) := box12446_5_gram19_run0Rows.map Grid.ofRows
private theorem box12446_5_gram19_run0_eq : (box12446_5_gram18_left.bind (run row12446Orientation.signs 1 0x2130)) = box12446_5_gram19_run0 := by decide +kernel

private theorem box12446_5_gram19_run : box12446_5_gram18_left.bind (run row12446Orientation.signs 1 0x2130) = box12446_5_gram19_run0 :=
  box12446_5_gram19_run0_eq

private def box12446_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram19_run0 0 0 3 4 (29611714257065) false).map Grid.toRows)
private def box12446_5_gram19_left : Option (Grid 12) := box12446_5_gram19_leftRows.map Grid.ofRows
private theorem box12446_5_gram19_left_eq : splitChild? row12446Orientation.signs box12446_5_gram19_run0 0 0 3 4 (29611714257065) false = box12446_5_gram19_left := by decide +kernel

private def box12446_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_5_gram19_run0 0 0 3 4 (29611714257065) true).map Grid.toRows)
private def box12446_5_gram19_right : Option (Grid 12) := box12446_5_gram19_rightRows.map Grid.ofRows
private theorem box12446_5_gram19_right_eq : splitChild? row12446Orientation.signs box12446_5_gram19_run0 0 0 3 4 (29611714257065) true = box12446_5_gram19_right := by decide +kernel

private def box12446_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram19_left.bind (run row12446Orientation.signs 20 0x43204210321032a642b321a3a26363a032a0a230213063b4b3848493a03132a093a4a143a0434031))).map Grid.toRows)
private def box12446_5_gram20_run0 : Option (Grid 12) := box12446_5_gram20_run0Rows.map Grid.ofRows
private theorem box12446_5_gram20_run0_eq : (box12446_5_gram19_left.bind (run row12446Orientation.signs 20 0x43204210321032a642b321a3a26363a032a0a230213063b4b3848493a03132a093a4a143a0434031)) = box12446_5_gram20_run0 := by decide +kernel

private theorem box12446_5_gram20_run : box12446_5_gram19_left.bind (run row12446Orientation.signs 20 0x43204210321032a642b321a3a26363a032a0a230213063b4b3848493a03132a093a4a143a0434031) = box12446_5_gram20_run0 :=
  box12446_5_gram20_run0_eq

def box12446_5_gram20 : Tree 12 := .close 20 0x43204210321032a642b321a3a26363a032a0a230213063b4b3848493a03132a093a4a143a0434031
private theorem box12446_5_gram20_checked : box12446_5_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box12446_5_gram20_run (by decide +kernel)

private def box12446_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram19_right.bind (run row12446Orientation.signs 15 0x32b4b38442a384934263b24363a03240a2304210b3a493a463a4a0434031))).map Grid.toRows)
private def box12446_5_gram21_run0 : Option (Grid 12) := box12446_5_gram21_run0Rows.map Grid.ofRows
private theorem box12446_5_gram21_run0_eq : (box12446_5_gram19_right.bind (run row12446Orientation.signs 15 0x32b4b38442a384934263b24363a03240a2304210b3a493a463a4a0434031)) = box12446_5_gram21_run0 := by decide +kernel

private theorem box12446_5_gram21_run : box12446_5_gram19_right.bind (run row12446Orientation.signs 15 0x32b4b38442a384934263b24363a03240a2304210b3a493a463a4a0434031) = box12446_5_gram21_run0 :=
  box12446_5_gram21_run0_eq

def box12446_5_gram21 : Tree 12 := .close 15 0x32b4b38442a384934263b24363a03240a2304210b3a493a463a4a0434031
private theorem box12446_5_gram21_checked : box12446_5_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram21_run (by decide +kernel)

def box12446_5_gram19 : Tree 12 := .split 1 0x2130 3 4 (29611714257065) box12446_5_gram20 box12446_5_gram21
private theorem box12446_5_gram19_checked : box12446_5_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram19_run box12446_5_gram19_left_eq box12446_5_gram19_right_eq box12446_5_gram20_checked box12446_5_gram21_checked

private def box12446_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram18_right.bind (run row12446Orientation.signs 32 0x32b4b38442a38493b243938242a132a1a261a23192318231823021306120321092a682a686b4a894a19421a3849396439143604363a0a2302130321092a793a421a3a043a031a230))).map Grid.toRows)
private def box12446_5_gram22_run0 : Option (Grid 12) := box12446_5_gram22_run0Rows.map Grid.ofRows
private theorem box12446_5_gram22_run0_eq : (box12446_5_gram18_right.bind (run row12446Orientation.signs 32 0x32b4b38442a38493b243938242a132a1a261a23192318231823021306120321092a682a686b4a894a19421a3849396439143604363a0a2302130321092a793a421a3a043a031a230)) = box12446_5_gram22_run0 := by decide +kernel

private def box12446_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram22_run0.bind (run row12446Orientation.signs 4 0x32b4b38442a38493))).map Grid.toRows)
private def box12446_5_gram22_run32 : Option (Grid 12) := box12446_5_gram22_run32Rows.map Grid.ofRows
private theorem box12446_5_gram22_run32_eq : (box12446_5_gram22_run0.bind (run row12446Orientation.signs 4 0x32b4b38442a38493)) = box12446_5_gram22_run32 := by decide +kernel

private theorem box12446_5_gram22_run : box12446_5_gram18_right.bind (run row12446Orientation.signs 36 0x32b4b38442a38493b243938242a132a1a261a23192318231823021306120321092a682a686b4a894a19421a3849396439143604363a0a2302130321092a793a421a3a043a031a230) = box12446_5_gram22_run32 :=
  run_from_eq row12446Orientation.signs 32 4 0x32b4b38442a38493b243938242a132a1a261a23192318231823021306120321092a682a686b4a894a19421a3849396439143604363a0a2302130321092a793a421a3a043a031a230 box12446_5_gram22_run0_eq (box12446_5_gram22_run32_eq)

def box12446_5_gram22 : Tree 12 := .close 36 0x32b4b38442a38493b243938242a132a1a261a23192318231823021306120321092a682a686b4a894a19421a3849396439143604363a0a2302130321092a793a421a3a043a031a230
private theorem box12446_5_gram22_checked : box12446_5_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram22_run (by decide +kernel)

def box12446_5_gram18 : Tree 12 := .split 10 0x327070a3a031a094904393a463a4814390414031 3 10 (-85072636866400) box12446_5_gram19 box12446_5_gram22
private theorem box12446_5_gram18_checked : box12446_5_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram18_run box12446_5_gram18_left_eq box12446_5_gram18_right_eq box12446_5_gram19_checked box12446_5_gram22_checked

private def box12446_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram17_right.bind (run row12446Orientation.signs 11 0x32a6a24363424231324021404320421063a442534031))).map Grid.toRows)
private def box12446_5_gram23_run0 : Option (Grid 12) := box12446_5_gram23_run0Rows.map Grid.ofRows
private theorem box12446_5_gram23_run0_eq : (box12446_5_gram17_right.bind (run row12446Orientation.signs 11 0x32a6a24363424231324021404320421063a442534031)) = box12446_5_gram23_run0 := by decide +kernel

private theorem box12446_5_gram23_run : box12446_5_gram17_right.bind (run row12446Orientation.signs 11 0x32a6a24363424231324021404320421063a442534031) = box12446_5_gram23_run0 :=
  box12446_5_gram23_run0_eq

def box12446_5_gram23 : Tree 12 := .close 11 0x32a6a24363424231324021404320421063a442534031
private theorem box12446_5_gram23_checked : box12446_5_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram23_run (by decide +kernel)

def box12446_5_gram17 : Tree 12 := .split 1 0xa083 3 4 (40239874276445) box12446_5_gram18 box12446_5_gram23
private theorem box12446_5_gram17_checked : box12446_5_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram17_run box12446_5_gram17_left_eq box12446_5_gram17_right_eq box12446_5_gram18_checked box12446_5_gram23_checked

private def box12446_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram16_right.bind (run row12446Orientation.signs 7 0x72a6a231762121306120321021a3))).map Grid.toRows)
private def box12446_5_gram24_run0 : Option (Grid 12) := box12446_5_gram24_run0Rows.map Grid.ofRows
private theorem box12446_5_gram24_run0_eq : (box12446_5_gram16_right.bind (run row12446Orientation.signs 7 0x72a6a231762121306120321021a3)) = box12446_5_gram24_run0 := by decide +kernel

private theorem box12446_5_gram24_run : box12446_5_gram16_right.bind (run row12446Orientation.signs 7 0x72a6a231762121306120321021a3) = box12446_5_gram24_run0 :=
  box12446_5_gram24_run0_eq

def box12446_5_gram24 : Tree 12 := .close 7 0x72a6a231762121306120321021a3
private theorem box12446_5_gram24_checked : box12446_5_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram24_run (by decide +kernel)

def box12446_5_gram16 : Tree 12 := .split 0 0x0 3 10 (-65610845032796) box12446_5_gram17 box12446_5_gram24
private theorem box12446_5_gram16_checked : box12446_5_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram16_run box12446_5_gram16_left_eq box12446_5_gram16_right_eq box12446_5_gram17_checked box12446_5_gram24_checked

private def box12446_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_5_gram25_run0 : Option (Grid 12) := box12446_5_gram25_run0Rows.map Grid.ofRows
private theorem box12446_5_gram25_run0_eq : (box12446_5_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_5_gram25_run0 := by decide +kernel

private theorem box12446_5_gram25_run : box12446_5_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_5_gram25_run0 :=
  box12446_5_gram25_run0_eq

def box12446_5_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_5_gram25_checked : box12446_5_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram25_run (by decide +kernel)

def box12446_5_gram15 : Tree 12 := .split 0 0x0 3 4 (61496194315205) box12446_5_gram16 box12446_5_gram25
private theorem box12446_5_gram15_checked : box12446_5_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_5_gram15_run box12446_5_gram15_left_eq box12446_5_gram15_right_eq box12446_5_gram16_checked box12446_5_gram25_checked

def box12446_5_gram1 : Tree 12 := .split 0 0x0 3 10 (-104534428700003) box12446_5_gram2 box12446_5_gram15
private theorem box12446_5_gram1_checked : box12446_5_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_5_gram1_run box12446_5_gram1_left_eq box12446_5_gram1_right_eq box12446_5_gram2_checked box12446_5_gram15_checked

private def box12446_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_5_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_5_gram26_run0 : Option (Grid 12) := box12446_5_gram26_run0Rows.map Grid.ofRows
private theorem box12446_5_gram26_run0_eq : (box12446_5_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_5_gram26_run0 := by decide +kernel

private theorem box12446_5_gram26_run : box12446_5_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_5_gram26_run0 :=
  box12446_5_gram26_run0_eq

def box12446_5_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_5_gram26_checked : box12446_5_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_5_gram26_run (by decide +kernel)

def box12446_5_gram0 : Tree 12 := .split 5 0x2130a27663b461a43270 3 4 (104008834392724) box12446_5_gram1 box12446_5_gram26
private theorem box12446_5_gram0_checked : box12446_5_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_5_start = true :=
  Tree.checkToFrom_split_eq box12446_5_gram0_run box12446_5_gram0_left_eq box12446_5_gram0_right_eq box12446_5_gram1_checked box12446_5_gram26_checked

def box12446_5 : CoherenceTree 12 := .box box12446_5_gram0

theorem box12446_5_checked : box12446_5.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12446_5_gram0)
    box12446_5_start_eq box12446_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
