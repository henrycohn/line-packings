module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30251_12_start : Option (Grid 12) := box30251_12_startRows.map Grid.ofRows
private theorem box30251_12_start_eq : (some (angleStart row30251Pattern row30251Cuts (208221114021707, 208590549928640))) = box30251_12_start := by decide +kernel

private def box30251_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_start.bind (run row30251Orientation.signs 3 0x658276b88265))).map Grid.toRows)
private def box30251_12_gram0_run0 : Option (Grid 12) := box30251_12_gram0_run0Rows.map Grid.ofRows
private theorem box30251_12_gram0_run0_eq : (box30251_12_start.bind (run row30251Orientation.signs 3 0x658276b88265)) = box30251_12_gram0_run0 := by decide +kernel

private theorem box30251_12_gram0_run : box30251_12_start.bind (run row30251Orientation.signs 3 0x658276b88265) = box30251_12_gram0_run0 :=
  box30251_12_gram0_run0_eq

private def box30251_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram0_run0 0 0 3 5 (-117589355706549) false).map Grid.toRows)
private def box30251_12_gram0_left : Option (Grid 12) := box30251_12_gram0_leftRows.map Grid.ofRows
private theorem box30251_12_gram0_left_eq : splitChild? row30251Orientation.signs box30251_12_gram0_run0 0 0 3 5 (-117589355706549) false = box30251_12_gram0_left := by decide +kernel

private def box30251_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram0_run0 0 0 3 5 (-117589355706549) true).map Grid.toRows)
private def box30251_12_gram0_right : Option (Grid 12) := box30251_12_gram0_rightRows.map Grid.ofRows
private theorem box30251_12_gram0_right_eq : splitChild? row30251Orientation.signs box30251_12_gram0_run0 0 0 3 5 (-117589355706549) true = box30251_12_gram0_right := by decide +kernel

private def box30251_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram0_left.bind (run row30251Orientation.signs 20 0x53616531a38531655063a852653171306120826531656053a6525361653161203185615321536053))).map Grid.toRows)
private def box30251_12_gram1_run0 : Option (Grid 12) := box30251_12_gram1_run0Rows.map Grid.ofRows
private theorem box30251_12_gram1_run0_eq : (box30251_12_gram0_left.bind (run row30251Orientation.signs 20 0x53616531a38531655063a852653171306120826531656053a6525361653161203185615321536053)) = box30251_12_gram1_run0 := by decide +kernel

private theorem box30251_12_gram1_run : box30251_12_gram0_left.bind (run row30251Orientation.signs 20 0x53616531a38531655063a852653171306120826531656053a6525361653161203185615321536053) = box30251_12_gram1_run0 :=
  box30251_12_gram1_run0_eq

private def box30251_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram1_run0 0 0 3 10 (-121635427637924) false).map Grid.toRows)
private def box30251_12_gram1_left : Option (Grid 12) := box30251_12_gram1_leftRows.map Grid.ofRows
private theorem box30251_12_gram1_left_eq : splitChild? row30251Orientation.signs box30251_12_gram1_run0 0 0 3 10 (-121635427637924) false = box30251_12_gram1_left := by decide +kernel

private def box30251_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram1_run0 0 0 3 10 (-121635427637924) true).map Grid.toRows)
private def box30251_12_gram1_right : Option (Grid 12) := box30251_12_gram1_rightRows.map Grid.ofRows
private theorem box30251_12_gram1_right_eq : splitChild? row30251Orientation.signs box30251_12_gram1_run0 0 0 3 10 (-121635427637924) true = box30251_12_gram1_right := by decide +kernel

private theorem box30251_12_gram2_run : box30251_12_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram1_left

private def box30251_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram1_left 0 0 0 5 (75290013955842) false).map Grid.toRows)
private def box30251_12_gram2_left : Option (Grid 12) := box30251_12_gram2_leftRows.map Grid.ofRows
private theorem box30251_12_gram2_left_eq : splitChild? row30251Orientation.signs box30251_12_gram1_left 0 0 0 5 (75290013955842) false = box30251_12_gram2_left := by decide +kernel

private def box30251_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram1_left 0 0 0 5 (75290013955842) true).map Grid.toRows)
private def box30251_12_gram2_right : Option (Grid 12) := box30251_12_gram2_rightRows.map Grid.ofRows
private theorem box30251_12_gram2_right_eq : splitChild? row30251Orientation.signs box30251_12_gram1_left 0 0 0 5 (75290013955842) true = box30251_12_gram2_right := by decide +kernel

private def box30251_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram2_left.bind (run row30251Orientation.signs 32 0x50a7a087a08687a570a5a8658065a673a06387537681a651a051873165318031502121507530612053a7a18671a581653165a6737163a85387536053a18253616531502176502150753061206053a05250212150))).map Grid.toRows)
private def box30251_12_gram3_run0 : Option (Grid 12) := box30251_12_gram3_run0Rows.map Grid.ofRows
private theorem box30251_12_gram3_run0_eq : (box30251_12_gram2_left.bind (run row30251Orientation.signs 32 0x50a7a087a08687a570a5a8658065a673a06387537681a651a051873165318031502121507530612053a7a18671a581653165a6737163a85387536053a18253616531502176502150753061206053a05250212150)) = box30251_12_gram3_run0 := by decide +kernel

private def box30251_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram3_run0.bind (run row30251Orientation.signs 10 0x50a7a087a08687a570a5a8658065a673a0638753))).map Grid.toRows)
private def box30251_12_gram3_run32 : Option (Grid 12) := box30251_12_gram3_run32Rows.map Grid.ofRows
private theorem box30251_12_gram3_run32_eq : (box30251_12_gram3_run0.bind (run row30251Orientation.signs 10 0x50a7a087a08687a570a5a8658065a673a0638753)) = box30251_12_gram3_run32 := by decide +kernel

private theorem box30251_12_gram3_run : box30251_12_gram2_left.bind (run row30251Orientation.signs 42 0x50a7a087a08687a570a5a8658065a673a06387537681a651a051873165318031502121507530612053a7a18671a581653165a6737163a85387536053a18253616531502176502150753061206053a05250212150) = box30251_12_gram3_run32 :=
  run_from_eq row30251Orientation.signs 32 10 0x50a7a087a08687a570a5a8658065a673a06387537681a651a051873165318031502121507530612053a7a18671a581653165a6737163a85387536053a18253616531502176502150753061206053a05250212150 box30251_12_gram3_run0_eq (box30251_12_gram3_run32_eq)

def box30251_12_gram3 : Tree 12 := .close 42 0x50a7a087a08687a570a5a8658065a673a06387537681a651a051873165318031502121507530612053a7a18671a581653165a6737163a85387536053a18253616531502176502150753061206053a05250212150
private theorem box30251_12_gram3_checked : box30251_12_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram3_run (by decide +kernel)

private def box30251_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_12_gram4_run0 : Option (Grid 12) := box30251_12_gram4_run0Rows.map Grid.ofRows
private theorem box30251_12_gram4_run0_eq : (box30251_12_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_12_gram4_run0 := by decide +kernel

private theorem box30251_12_gram4_run : box30251_12_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_12_gram4_run0 :=
  box30251_12_gram4_run0_eq

def box30251_12_gram4 : Tree 12 := .close 2 0x53a77530
private theorem box30251_12_gram4_checked : box30251_12_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram4_run (by decide +kernel)

def box30251_12_gram2 : Tree 12 := .split 0 0x0 0 5 (75290013955842) box30251_12_gram3 box30251_12_gram4
private theorem box30251_12_gram2_checked : box30251_12_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram2_run box30251_12_gram2_left_eq box30251_12_gram2_right_eq box30251_12_gram3_checked box30251_12_gram4_checked

private def box30251_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram1_right.bind (run row30251Orientation.signs 19 0xa76376a8a865a365a8538753a653a3525361a6516531326061206032a18632a5a285a853a653))).map Grid.toRows)
private def box30251_12_gram5_run0 : Option (Grid 12) := box30251_12_gram5_run0Rows.map Grid.ofRows
private theorem box30251_12_gram5_run0_eq : (box30251_12_gram1_right.bind (run row30251Orientation.signs 19 0xa76376a8a865a365a8538753a653a3525361a6516531326061206032a18632a5a285a853a653)) = box30251_12_gram5_run0 := by decide +kernel

private theorem box30251_12_gram5_run : box30251_12_gram1_right.bind (run row30251Orientation.signs 19 0xa76376a8a865a365a8538753a653a3525361a6516531326061206032a18632a5a285a853a653) = box30251_12_gram5_run0 :=
  box30251_12_gram5_run0_eq

def box30251_12_gram5 : Tree 12 := .close 19 0xa76376a8a865a365a8538753a653a3525361a6516531326061206032a18632a5a285a853a653
private theorem box30251_12_gram5_checked : box30251_12_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram5_run (by decide +kernel)

def box30251_12_gram1 : Tree 12 := .split 20 0x53616531a38531655063a852653171306120826531656053a6525361653161203185615321536053 3 10 (-121635427637924) box30251_12_gram2 box30251_12_gram5
private theorem box30251_12_gram1_checked : box30251_12_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram1_run box30251_12_gram1_left_eq box30251_12_gram1_right_eq box30251_12_gram2_checked box30251_12_gram5_checked

private theorem box30251_12_gram6_run : box30251_12_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram0_right

private def box30251_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram0_right 0 0 3 10 (-117589355706549) false).map Grid.toRows)
private def box30251_12_gram6_left : Option (Grid 12) := box30251_12_gram6_leftRows.map Grid.ofRows
private theorem box30251_12_gram6_left_eq : splitChild? row30251Orientation.signs box30251_12_gram0_right 0 0 3 10 (-117589355706549) false = box30251_12_gram6_left := by decide +kernel

private def box30251_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram0_right 0 0 3 10 (-117589355706549) true).map Grid.toRows)
private def box30251_12_gram6_right : Option (Grid 12) := box30251_12_gram6_rightRows.map Grid.ofRows
private theorem box30251_12_gram6_right_eq : splitChild? row30251Orientation.signs box30251_12_gram0_right 0 0 3 10 (-117589355706549) true = box30251_12_gram6_right := by decide +kernel

private theorem box30251_12_gram7_run : box30251_12_gram6_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram6_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram6_left

private def box30251_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram6_left 0 0 0 5 (113718984572452) false).map Grid.toRows)
private def box30251_12_gram7_left : Option (Grid 12) := box30251_12_gram7_leftRows.map Grid.ofRows
private theorem box30251_12_gram7_left_eq : splitChild? row30251Orientation.signs box30251_12_gram6_left 0 0 0 5 (113718984572452) false = box30251_12_gram7_left := by decide +kernel

private def box30251_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram6_left 0 0 0 5 (113718984572452) true).map Grid.toRows)
private def box30251_12_gram7_right : Option (Grid 12) := box30251_12_gram7_rightRows.map Grid.ofRows
private theorem box30251_12_gram7_right_eq : splitChild? row30251Orientation.signs box30251_12_gram6_left 0 0 0 5 (113718984572452) true = box30251_12_gram7_right := by decide +kernel

private theorem box30251_12_gram8_run : box30251_12_gram7_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram7_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram7_left

private def box30251_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram7_left 0 0 3 5 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram8_left : Option (Grid 12) := box30251_12_gram8_leftRows.map Grid.ofRows
private theorem box30251_12_gram8_left_eq : splitChild? row30251Orientation.signs box30251_12_gram7_left 0 0 3 5 (-72088758595504) false = box30251_12_gram8_left := by decide +kernel

private def box30251_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram7_left 0 0 3 5 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram8_right : Option (Grid 12) := box30251_12_gram8_rightRows.map Grid.ofRows
private theorem box30251_12_gram8_right_eq : splitChild? row30251Orientation.signs box30251_12_gram7_left 0 0 3 5 (-72088758595504) true = box30251_12_gram8_right := by decide +kernel

private theorem box30251_12_gram9_run : box30251_12_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram8_left

private def box30251_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram8_left 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box30251_12_gram9_left : Option (Grid 12) := box30251_12_gram9_leftRows.map Grid.ofRows
private theorem box30251_12_gram9_left_eq : splitChild? row30251Orientation.signs box30251_12_gram8_left 0 0 3 10 (-163089952817595) false = box30251_12_gram9_left := by decide +kernel

private def box30251_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram8_left 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box30251_12_gram9_right : Option (Grid 12) := box30251_12_gram9_rightRows.map Grid.ofRows
private theorem box30251_12_gram9_right_eq : splitChild? row30251Orientation.signs box30251_12_gram8_left 0 0 3 10 (-163089952817595) true = box30251_12_gram9_right := by decide +kernel

private def box30251_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram9_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_12_gram10_run0 : Option (Grid 12) := box30251_12_gram10_run0Rows.map Grid.ofRows
private theorem box30251_12_gram10_run0_eq : (box30251_12_gram9_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_12_gram10_run0 := by decide +kernel

private theorem box30251_12_gram10_run : box30251_12_gram9_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_12_gram10_run0 :=
  box30251_12_gram10_run0_eq

private def box30251_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram10_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram10_left : Option (Grid 12) := box30251_12_gram10_leftRows.map Grid.ofRows
private theorem box30251_12_gram10_left_eq : splitChild? row30251Orientation.signs box30251_12_gram10_run0 0 0 0 5 (70153573028455) false = box30251_12_gram10_left := by decide +kernel

private def box30251_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram10_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram10_right : Option (Grid 12) := box30251_12_gram10_rightRows.map Grid.ofRows
private theorem box30251_12_gram10_right_eq : splitChild? row30251Orientation.signs box30251_12_gram10_run0 0 0 0 5 (70153573028455) true = box30251_12_gram10_right := by decide +kernel

private def box30251_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram10_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram11_run0 : Option (Grid 12) := box30251_12_gram11_run0Rows.map Grid.ofRows
private theorem box30251_12_gram11_run0_eq : (box30251_12_gram10_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram11_run0 := by decide +kernel

private theorem box30251_12_gram11_run : box30251_12_gram10_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram11_run0 :=
  box30251_12_gram11_run0_eq

def box30251_12_gram11 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram11_checked : box30251_12_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram11_run (by decide +kernel)

private def box30251_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram10_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_12_gram12_run0 : Option (Grid 12) := box30251_12_gram12_run0Rows.map Grid.ofRows
private theorem box30251_12_gram12_run0_eq : (box30251_12_gram10_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_12_gram12_run0 := by decide +kernel

private theorem box30251_12_gram12_run : box30251_12_gram10_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_12_gram12_run0 :=
  box30251_12_gram12_run0_eq

private def box30251_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram12_run0 0 0 3 5 (-94839057151027) false).map Grid.toRows)
private def box30251_12_gram12_left : Option (Grid 12) := box30251_12_gram12_leftRows.map Grid.ofRows
private theorem box30251_12_gram12_left_eq : splitChild? row30251Orientation.signs box30251_12_gram12_run0 0 0 3 5 (-94839057151027) false = box30251_12_gram12_left := by decide +kernel

private def box30251_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram12_run0 0 0 3 5 (-94839057151027) true).map Grid.toRows)
private def box30251_12_gram12_right : Option (Grid 12) := box30251_12_gram12_rightRows.map Grid.ofRows
private theorem box30251_12_gram12_right_eq : splitChild? row30251Orientation.signs box30251_12_gram12_run0 0 0 3 5 (-94839057151027) true = box30251_12_gram12_right := by decide +kernel

private def box30251_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_12_gram13_run0 : Option (Grid 12) := box30251_12_gram13_run0Rows.map Grid.ofRows
private theorem box30251_12_gram13_run0_eq : (box30251_12_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_12_gram13_run0 := by decide +kernel

private theorem box30251_12_gram13_run : box30251_12_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_12_gram13_run0 :=
  box30251_12_gram13_run0_eq

def box30251_12_gram13 : Tree 12 := .close 2 0x53a77530
private theorem box30251_12_gram13_checked : box30251_12_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram13_run (by decide +kernel)

private def box30251_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram12_right.bind (run row30251Orientation.signs 25 0x53a7753070636053768161206573605360527681713065737681318071307183807387533180612075a38073875380536053))).map Grid.toRows)
private def box30251_12_gram14_run0 : Option (Grid 12) := box30251_12_gram14_run0Rows.map Grid.ofRows
private theorem box30251_12_gram14_run0_eq : (box30251_12_gram12_right.bind (run row30251Orientation.signs 25 0x53a7753070636053768161206573605360527681713065737681318071307183807387533180612075a38073875380536053)) = box30251_12_gram14_run0 := by decide +kernel

private theorem box30251_12_gram14_run : box30251_12_gram12_right.bind (run row30251Orientation.signs 25 0x53a7753070636053768161206573605360527681713065737681318071307183807387533180612075a38073875380536053) = box30251_12_gram14_run0 :=
  box30251_12_gram14_run0_eq

def box30251_12_gram14 : Tree 12 := .close 25 0x53a7753070636053768161206573605360527681713065737681318071307183807387533180612075a38073875380536053
private theorem box30251_12_gram14_checked : box30251_12_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram14_run (by decide +kernel)

def box30251_12_gram12 : Tree 12 := .split 1 0x2150 3 5 (-94839057151027) box30251_12_gram13 box30251_12_gram14
private theorem box30251_12_gram12_checked : box30251_12_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram12_run box30251_12_gram12_left_eq box30251_12_gram12_right_eq box30251_12_gram13_checked box30251_12_gram14_checked

def box30251_12_gram10 : Tree 12 := .split 1 0x75a3 0 5 (70153573028455) box30251_12_gram11 box30251_12_gram12
private theorem box30251_12_gram10_checked : box30251_12_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram10_run box30251_12_gram10_left_eq box30251_12_gram10_right_eq box30251_12_gram11_checked box30251_12_gram12_checked

private theorem box30251_12_gram15_run : box30251_12_gram9_right.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram9_right :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram9_right

private def box30251_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram9_right 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram15_left : Option (Grid 12) := box30251_12_gram15_leftRows.map Grid.ofRows
private theorem box30251_12_gram15_left_eq : splitChild? row30251Orientation.signs box30251_12_gram9_right 0 0 0 5 (70153573028455) false = box30251_12_gram15_left := by decide +kernel

private def box30251_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram9_right 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram15_right : Option (Grid 12) := box30251_12_gram15_rightRows.map Grid.ofRows
private theorem box30251_12_gram15_right_eq : splitChild? row30251Orientation.signs box30251_12_gram9_right 0 0 0 5 (70153573028455) true = box30251_12_gram15_right := by decide +kernel

private def box30251_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram15_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram16_run0 : Option (Grid 12) := box30251_12_gram16_run0Rows.map Grid.ofRows
private theorem box30251_12_gram16_run0_eq : (box30251_12_gram15_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram16_run0 := by decide +kernel

private theorem box30251_12_gram16_run : box30251_12_gram15_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram16_run0 :=
  box30251_12_gram16_run0_eq

def box30251_12_gram16 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram16_checked : box30251_12_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram16_run (by decide +kernel)

private def box30251_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150))).map Grid.toRows)
private def box30251_12_gram17_run0 : Option (Grid 12) := box30251_12_gram17_run0Rows.map Grid.ofRows
private theorem box30251_12_gram17_run0_eq : (box30251_12_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150)) = box30251_12_gram17_run0 := by decide +kernel

private theorem box30251_12_gram17_run : box30251_12_gram15_right.bind (run row30251Orientation.signs 6 0x713031806120805360532150) = box30251_12_gram17_run0 :=
  box30251_12_gram17_run0_eq

private def box30251_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram17_run0 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box30251_12_gram17_left : Option (Grid 12) := box30251_12_gram17_leftRows.map Grid.ofRows
private theorem box30251_12_gram17_left_eq : splitChild? row30251Orientation.signs box30251_12_gram17_run0 0 0 3 10 (-140339654262072) false = box30251_12_gram17_left := by decide +kernel

private def box30251_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram17_run0 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box30251_12_gram17_right : Option (Grid 12) := box30251_12_gram17_rightRows.map Grid.ofRows
private theorem box30251_12_gram17_right_eq : splitChild? row30251Orientation.signs box30251_12_gram17_run0 0 0 3 10 (-140339654262072) true = box30251_12_gram17_right := by decide +kernel

private def box30251_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram17_left.bind (run row30251Orientation.signs 14 0xa680a62080a3a062a051a186a083a6738073768171a587a375a3a853))).map Grid.toRows)
private def box30251_12_gram18_run0 : Option (Grid 12) := box30251_12_gram18_run0Rows.map Grid.ofRows
private theorem box30251_12_gram18_run0_eq : (box30251_12_gram17_left.bind (run row30251Orientation.signs 14 0xa680a62080a3a062a051a186a083a6738073768171a587a375a3a853)) = box30251_12_gram18_run0 := by decide +kernel

private theorem box30251_12_gram18_run : box30251_12_gram17_left.bind (run row30251Orientation.signs 14 0xa680a62080a3a062a051a186a083a6738073768171a587a375a3a853) = box30251_12_gram18_run0 :=
  box30251_12_gram18_run0_eq

def box30251_12_gram18 : Tree 12 := .close 14 0xa680a62080a3a062a051a186a083a6738073768171a587a375a3a853
private theorem box30251_12_gram18_checked : box30251_12_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram18_run (by decide +kernel)

private def box30251_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram17_right.bind (run row30251Orientation.signs 13 0x80a780a3a062a051a186a083a6738073768171a587a375a3a853))).map Grid.toRows)
private def box30251_12_gram19_run0 : Option (Grid 12) := box30251_12_gram19_run0Rows.map Grid.ofRows
private theorem box30251_12_gram19_run0_eq : (box30251_12_gram17_right.bind (run row30251Orientation.signs 13 0x80a780a3a062a051a186a083a6738073768171a587a375a3a853)) = box30251_12_gram19_run0 := by decide +kernel

private theorem box30251_12_gram19_run : box30251_12_gram17_right.bind (run row30251Orientation.signs 13 0x80a780a3a062a051a186a083a6738073768171a587a375a3a853) = box30251_12_gram19_run0 :=
  box30251_12_gram19_run0_eq

def box30251_12_gram19 : Tree 12 := .close 13 0x80a780a3a062a051a186a083a6738073768171a587a375a3a853
private theorem box30251_12_gram19_checked : box30251_12_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram19_run (by decide +kernel)

def box30251_12_gram17 : Tree 12 := .split 6 0x713031806120805360532150 3 10 (-140339654262072) box30251_12_gram18 box30251_12_gram19
private theorem box30251_12_gram17_checked : box30251_12_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram17_run box30251_12_gram17_left_eq box30251_12_gram17_right_eq box30251_12_gram18_checked box30251_12_gram19_checked

def box30251_12_gram15 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box30251_12_gram16 box30251_12_gram17
private theorem box30251_12_gram15_checked : box30251_12_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram15_run box30251_12_gram15_left_eq box30251_12_gram15_right_eq box30251_12_gram16_checked box30251_12_gram17_checked

def box30251_12_gram9 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box30251_12_gram10 box30251_12_gram15
private theorem box30251_12_gram9_checked : box30251_12_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram9_run box30251_12_gram9_left_eq box30251_12_gram9_right_eq box30251_12_gram10_checked box30251_12_gram15_checked

private theorem box30251_12_gram20_run : box30251_12_gram8_right.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram8_right :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram8_right

private def box30251_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram8_right 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box30251_12_gram20_left : Option (Grid 12) := box30251_12_gram20_leftRows.map Grid.ofRows
private theorem box30251_12_gram20_left_eq : splitChild? row30251Orientation.signs box30251_12_gram8_right 0 0 3 10 (-163089952817595) false = box30251_12_gram20_left := by decide +kernel

private def box30251_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram8_right 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box30251_12_gram20_right : Option (Grid 12) := box30251_12_gram20_rightRows.map Grid.ofRows
private theorem box30251_12_gram20_right_eq : splitChild? row30251Orientation.signs box30251_12_gram8_right 0 0 3 10 (-163089952817595) true = box30251_12_gram20_right := by decide +kernel

private def box30251_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram20_left.bind (run row30251Orientation.signs 4 0x8073a18487a3a853))).map Grid.toRows)
private def box30251_12_gram21_run0 : Option (Grid 12) := box30251_12_gram21_run0Rows.map Grid.ofRows
private theorem box30251_12_gram21_run0_eq : (box30251_12_gram20_left.bind (run row30251Orientation.signs 4 0x8073a18487a3a853)) = box30251_12_gram21_run0 := by decide +kernel

private theorem box30251_12_gram21_run : box30251_12_gram20_left.bind (run row30251Orientation.signs 4 0x8073a18487a3a853) = box30251_12_gram21_run0 :=
  box30251_12_gram21_run0_eq

private def box30251_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram21_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram21_left : Option (Grid 12) := box30251_12_gram21_leftRows.map Grid.ofRows
private theorem box30251_12_gram21_left_eq : splitChild? row30251Orientation.signs box30251_12_gram21_run0 0 0 0 5 (70153573028455) false = box30251_12_gram21_left := by decide +kernel

private def box30251_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram21_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram21_right : Option (Grid 12) := box30251_12_gram21_rightRows.map Grid.ofRows
private theorem box30251_12_gram21_right_eq : splitChild? row30251Orientation.signs box30251_12_gram21_run0 0 0 0 5 (70153573028455) true = box30251_12_gram21_right := by decide +kernel

private def box30251_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram21_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram22_run0 : Option (Grid 12) := box30251_12_gram22_run0Rows.map Grid.ofRows
private theorem box30251_12_gram22_run0_eq : (box30251_12_gram21_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram22_run0 := by decide +kernel

private theorem box30251_12_gram22_run : box30251_12_gram21_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram22_run0 :=
  box30251_12_gram22_run0_eq

def box30251_12_gram22 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram22_checked : box30251_12_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram22_run (by decide +kernel)

private def box30251_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30251_12_gram23_run0 : Option (Grid 12) := box30251_12_gram23_run0Rows.map Grid.ofRows
private theorem box30251_12_gram23_run0_eq : (box30251_12_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150)) = box30251_12_gram23_run0 := by decide +kernel

private theorem box30251_12_gram23_run : box30251_12_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150) = box30251_12_gram23_run0 :=
  box30251_12_gram23_run0_eq

private def box30251_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram23_run0 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram23_left : Option (Grid 12) := box30251_12_gram23_leftRows.map Grid.ofRows
private theorem box30251_12_gram23_left_eq : splitChild? row30251Orientation.signs box30251_12_gram23_run0 0 0 3 5 (-49338460039981) false = box30251_12_gram23_left := by decide +kernel

private def box30251_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram23_run0 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram23_right : Option (Grid 12) := box30251_12_gram23_rightRows.map Grid.ofRows
private theorem box30251_12_gram23_right_eq : splitChild? row30251Orientation.signs box30251_12_gram23_run0 0 0 3 5 (-49338460039981) true = box30251_12_gram23_right := by decide +kernel

private def box30251_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram23_left.bind (run row30251Orientation.signs 5 0x76b884a5875361538053))).map Grid.toRows)
private def box30251_12_gram24_run0 : Option (Grid 12) := box30251_12_gram24_run0Rows.map Grid.ofRows
private theorem box30251_12_gram24_run0_eq : (box30251_12_gram23_left.bind (run row30251Orientation.signs 5 0x76b884a5875361538053)) = box30251_12_gram24_run0 := by decide +kernel

private theorem box30251_12_gram24_run : box30251_12_gram23_left.bind (run row30251Orientation.signs 5 0x76b884a5875361538053) = box30251_12_gram24_run0 :=
  box30251_12_gram24_run0_eq

private def box30251_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram24_run0 0 0 3 10 (-185840251373118) false).map Grid.toRows)
private def box30251_12_gram24_left : Option (Grid 12) := box30251_12_gram24_leftRows.map Grid.ofRows
private theorem box30251_12_gram24_left_eq : splitChild? row30251Orientation.signs box30251_12_gram24_run0 0 0 3 10 (-185840251373118) false = box30251_12_gram24_left := by decide +kernel

private def box30251_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram24_run0 0 0 3 10 (-185840251373118) true).map Grid.toRows)
private def box30251_12_gram24_right : Option (Grid 12) := box30251_12_gram24_rightRows.map Grid.ofRows
private theorem box30251_12_gram24_right_eq : splitChild? row30251Orientation.signs box30251_12_gram24_run0 0 0 3 10 (-185840251373118) true = box30251_12_gram24_right := by decide +kernel

private def box30251_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_12_gram25_run0 : Option (Grid 12) := box30251_12_gram25_run0Rows.map Grid.ofRows
private theorem box30251_12_gram25_run0_eq : (box30251_12_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_12_gram25_run0 := by decide +kernel

private theorem box30251_12_gram25_run : box30251_12_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_12_gram25_run0 :=
  box30251_12_gram25_run0_eq

def box30251_12_gram25 : Tree 12 := .close 2 0xa084a853
private theorem box30251_12_gram25_checked : box30251_12_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram25_run (by decide +kernel)

private def box30251_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853))).map Grid.toRows)
private def box30251_12_gram26_run0 : Option (Grid 12) := box30251_12_gram26_run0Rows.map Grid.ofRows
private theorem box30251_12_gram26_run0_eq : (box30251_12_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853)) = box30251_12_gram26_run0 := by decide +kernel

private theorem box30251_12_gram26_run : box30251_12_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853) = box30251_12_gram26_run0 :=
  box30251_12_gram26_run0_eq

def box30251_12_gram26 : Tree 12 := .close 13 0x605360526573768171a06120608771a5a18487a375a3a083a853
private theorem box30251_12_gram26_checked : box30251_12_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram26_run (by decide +kernel)

def box30251_12_gram24 : Tree 12 := .split 5 0x76b884a5875361538053 3 10 (-185840251373118) box30251_12_gram25 box30251_12_gram26
private theorem box30251_12_gram24_checked : box30251_12_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram24_run box30251_12_gram24_left_eq box30251_12_gram24_right_eq box30251_12_gram25_checked box30251_12_gram26_checked

private def box30251_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_12_gram27_run0 : Option (Grid 12) := box30251_12_gram27_run0Rows.map Grid.ofRows
private theorem box30251_12_gram27_run0_eq : (box30251_12_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_12_gram27_run0 := by decide +kernel

private theorem box30251_12_gram27_run : box30251_12_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_12_gram27_run0 :=
  box30251_12_gram27_run0_eq

def box30251_12_gram27 : Tree 12 := .close 2 0xa084a853
private theorem box30251_12_gram27_checked : box30251_12_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram27_run (by decide +kernel)

def box30251_12_gram23 : Tree 12 := .split 2 0xa0512150 3 5 (-49338460039981) box30251_12_gram24 box30251_12_gram27
private theorem box30251_12_gram23_checked : box30251_12_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram23_run box30251_12_gram23_left_eq box30251_12_gram23_right_eq box30251_12_gram24_checked box30251_12_gram27_checked

def box30251_12_gram21 : Tree 12 := .split 4 0x8073a18487a3a853 0 5 (70153573028455) box30251_12_gram22 box30251_12_gram23
private theorem box30251_12_gram21_checked : box30251_12_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram21_run box30251_12_gram21_left_eq box30251_12_gram21_right_eq box30251_12_gram22_checked box30251_12_gram23_checked

private theorem box30251_12_gram28_run : box30251_12_gram20_right.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram20_right :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram20_right

private def box30251_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram20_right 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram28_left : Option (Grid 12) := box30251_12_gram28_leftRows.map Grid.ofRows
private theorem box30251_12_gram28_left_eq : splitChild? row30251Orientation.signs box30251_12_gram20_right 0 0 0 5 (70153573028455) false = box30251_12_gram28_left := by decide +kernel

private def box30251_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram20_right 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram28_right : Option (Grid 12) := box30251_12_gram28_rightRows.map Grid.ofRows
private theorem box30251_12_gram28_right_eq : splitChild? row30251Orientation.signs box30251_12_gram20_right 0 0 0 5 (70153573028455) true = box30251_12_gram28_right := by decide +kernel

private def box30251_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram28_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram29_run0 : Option (Grid 12) := box30251_12_gram29_run0Rows.map Grid.ofRows
private theorem box30251_12_gram29_run0_eq : (box30251_12_gram28_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram29_run0 := by decide +kernel

private theorem box30251_12_gram29_run : box30251_12_gram28_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram29_run0 :=
  box30251_12_gram29_run0_eq

def box30251_12_gram29 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram29_checked : box30251_12_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram29_run (by decide +kernel)

private def box30251_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram28_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_12_gram30_run0 : Option (Grid 12) := box30251_12_gram30_run0Rows.map Grid.ofRows
private theorem box30251_12_gram30_run0_eq : (box30251_12_gram28_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_12_gram30_run0 := by decide +kernel

private theorem box30251_12_gram30_run : box30251_12_gram28_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_12_gram30_run0 :=
  box30251_12_gram30_run0_eq

private def box30251_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram30_run0 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram30_left : Option (Grid 12) := box30251_12_gram30_leftRows.map Grid.ofRows
private theorem box30251_12_gram30_left_eq : splitChild? row30251Orientation.signs box30251_12_gram30_run0 0 0 3 5 (-49338460039981) false = box30251_12_gram30_left := by decide +kernel

private def box30251_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram30_run0 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram30_right : Option (Grid 12) := box30251_12_gram30_rightRows.map Grid.ofRows
private theorem box30251_12_gram30_right_eq : splitChild? row30251Orientation.signs box30251_12_gram30_run0 0 0 3 5 (-49338460039981) true = box30251_12_gram30_right := by decide +kernel

private def box30251_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram30_left.bind (run row30251Orientation.signs 12 0x7130a0513180a18480738753612084a575a3a85380536053))).map Grid.toRows)
private def box30251_12_gram31_run0 : Option (Grid 12) := box30251_12_gram31_run0Rows.map Grid.ofRows
private theorem box30251_12_gram31_run0_eq : (box30251_12_gram30_left.bind (run row30251Orientation.signs 12 0x7130a0513180a18480738753612084a575a3a85380536053)) = box30251_12_gram31_run0 := by decide +kernel

private theorem box30251_12_gram31_run : box30251_12_gram30_left.bind (run row30251Orientation.signs 12 0x7130a0513180a18480738753612084a575a3a85380536053) = box30251_12_gram31_run0 :=
  box30251_12_gram31_run0_eq

private def box30251_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram31_run0 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box30251_12_gram31_left : Option (Grid 12) := box30251_12_gram31_leftRows.map Grid.ofRows
private theorem box30251_12_gram31_left_eq : splitChild? row30251Orientation.signs box30251_12_gram31_run0 0 0 3 10 (-140339654262072) false = box30251_12_gram31_left := by decide +kernel

private def box30251_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram31_run0 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box30251_12_gram31_right : Option (Grid 12) := box30251_12_gram31_rightRows.map Grid.ofRows
private theorem box30251_12_gram31_right_eq : splitChild? row30251Orientation.signs box30251_12_gram31_run0 0 0 3 10 (-140339654262072) true = box30251_12_gram31_right := by decide +kernel

private def box30251_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram31_left.bind (run row30251Orientation.signs 25 0x605360a265a0a650a083a67380635063605360a2a062605276816185a083a673657380738753a051765071a5a18475a3a853))).map Grid.toRows)
private def box30251_12_gram32_run0 : Option (Grid 12) := box30251_12_gram32_run0Rows.map Grid.ofRows
private theorem box30251_12_gram32_run0_eq : (box30251_12_gram31_left.bind (run row30251Orientation.signs 25 0x605360a265a0a650a083a67380635063605360a2a062605276816185a083a673657380738753a051765071a5a18475a3a853)) = box30251_12_gram32_run0 := by decide +kernel

private theorem box30251_12_gram32_run : box30251_12_gram31_left.bind (run row30251Orientation.signs 25 0x605360a265a0a650a083a67380635063605360a2a062605276816185a083a673657380738753a051765071a5a18475a3a853) = box30251_12_gram32_run0 :=
  box30251_12_gram32_run0_eq

def box30251_12_gram32 : Tree 12 := .close 25 0x605360a265a0a650a083a67380635063605360a2a062605276816185a083a673657380738753a051765071a5a18475a3a853
private theorem box30251_12_gram32_checked : box30251_12_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram32_run (by decide +kernel)

private def box30251_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram31_right.bind (run row30251Orientation.signs 14 0xa06260526032321031a5a083a6736573807387537650a12075a3a083))).map Grid.toRows)
private def box30251_12_gram33_run0 : Option (Grid 12) := box30251_12_gram33_run0Rows.map Grid.ofRows
private theorem box30251_12_gram33_run0_eq : (box30251_12_gram31_right.bind (run row30251Orientation.signs 14 0xa06260526032321031a5a083a6736573807387537650a12075a3a083)) = box30251_12_gram33_run0 := by decide +kernel

private theorem box30251_12_gram33_run : box30251_12_gram31_right.bind (run row30251Orientation.signs 14 0xa06260526032321031a5a083a6736573807387537650a12075a3a083) = box30251_12_gram33_run0 :=
  box30251_12_gram33_run0_eq

def box30251_12_gram33 : Tree 12 := .close 14 0xa06260526032321031a5a083a6736573807387537650a12075a3a083
private theorem box30251_12_gram33_checked : box30251_12_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram33_run (by decide +kernel)

def box30251_12_gram31 : Tree 12 := .split 12 0x7130a0513180a18480738753612084a575a3a85380536053 3 10 (-140339654262072) box30251_12_gram32 box30251_12_gram33
private theorem box30251_12_gram31_checked : box30251_12_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram31_run box30251_12_gram31_left_eq box30251_12_gram31_right_eq box30251_12_gram32_checked box30251_12_gram33_checked

private def box30251_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram30_right.bind (run row30251Orientation.signs 32 0x8651863165a081306130312080a6a0866185a673605360a2a06232607650a620a083a6736573806360a26582a06276508265a083806360536052a6736573a05176b8a698a18475a3a85387538053))).map Grid.toRows)
private def box30251_12_gram34_run0 : Option (Grid 12) := box30251_12_gram34_run0Rows.map Grid.ofRows
private theorem box30251_12_gram34_run0_eq : (box30251_12_gram30_right.bind (run row30251Orientation.signs 32 0x8651863165a081306130312080a6a0866185a673605360a2a06232607650a620a083a6736573806360a26582a06276508265a083806360536052a6736573a05176b8a698a18475a3a85387538053)) = box30251_12_gram34_run0 := by decide +kernel

private def box30251_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram34_run0.bind (run row30251Orientation.signs 7 0x8651863165a081306130312080a6))).map Grid.toRows)
private def box30251_12_gram34_run32 : Option (Grid 12) := box30251_12_gram34_run32Rows.map Grid.ofRows
private theorem box30251_12_gram34_run32_eq : (box30251_12_gram34_run0.bind (run row30251Orientation.signs 7 0x8651863165a081306130312080a6)) = box30251_12_gram34_run32 := by decide +kernel

private theorem box30251_12_gram34_run : box30251_12_gram30_right.bind (run row30251Orientation.signs 39 0x8651863165a081306130312080a6a0866185a673605360a2a06232607650a620a083a6736573806360a26582a06276508265a083806360536052a6736573a05176b8a698a18475a3a85387538053) = box30251_12_gram34_run32 :=
  run_from_eq row30251Orientation.signs 32 7 0x8651863165a081306130312080a6a0866185a673605360a2a06232607650a620a083a6736573806360a26582a06276508265a083806360536052a6736573a05176b8a698a18475a3a85387538053 box30251_12_gram34_run0_eq (box30251_12_gram34_run32_eq)

def box30251_12_gram34 : Tree 12 := .close 39 0x8651863165a081306130312080a6a0866185a673605360a2a06232607650a620a083a6736573806360a26582a06276508265a083806360536052a6736573a05176b8a698a18475a3a85387538053
private theorem box30251_12_gram34_checked : box30251_12_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram34_run (by decide +kernel)

def box30251_12_gram30 : Tree 12 := .split 2 0x32102150 3 5 (-49338460039981) box30251_12_gram31 box30251_12_gram34
private theorem box30251_12_gram30_checked : box30251_12_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram30_run box30251_12_gram30_left_eq box30251_12_gram30_right_eq box30251_12_gram31_checked box30251_12_gram34_checked

def box30251_12_gram28 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box30251_12_gram29 box30251_12_gram30
private theorem box30251_12_gram28_checked : box30251_12_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram28_run box30251_12_gram28_left_eq box30251_12_gram28_right_eq box30251_12_gram29_checked box30251_12_gram30_checked

def box30251_12_gram20 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box30251_12_gram21 box30251_12_gram28
private theorem box30251_12_gram20_checked : box30251_12_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram20_run box30251_12_gram20_left_eq box30251_12_gram20_right_eq box30251_12_gram21_checked box30251_12_gram28_checked

def box30251_12_gram8 : Tree 12 := .split 0 0x0 3 5 (-72088758595504) box30251_12_gram9 box30251_12_gram20
private theorem box30251_12_gram8_checked : box30251_12_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram8_run box30251_12_gram8_left_eq box30251_12_gram8_right_eq box30251_12_gram9_checked box30251_12_gram20_checked

private def box30251_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram7_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_12_gram35_run0 : Option (Grid 12) := box30251_12_gram35_run0Rows.map Grid.ofRows
private theorem box30251_12_gram35_run0_eq : (box30251_12_gram7_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_12_gram35_run0 := by decide +kernel

private theorem box30251_12_gram35_run : box30251_12_gram7_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_12_gram35_run0 :=
  box30251_12_gram35_run0_eq

private def box30251_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram35_run0 0 0 3 5 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram35_left : Option (Grid 12) := box30251_12_gram35_leftRows.map Grid.ofRows
private theorem box30251_12_gram35_left_eq : splitChild? row30251Orientation.signs box30251_12_gram35_run0 0 0 3 5 (-72088758595504) false = box30251_12_gram35_left := by decide +kernel

private def box30251_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram35_run0 0 0 3 5 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram35_right : Option (Grid 12) := box30251_12_gram35_rightRows.map Grid.ofRows
private theorem box30251_12_gram35_right_eq : splitChild? row30251Orientation.signs box30251_12_gram35_run0 0 0 3 5 (-72088758595504) true = box30251_12_gram35_right := by decide +kernel

private def box30251_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530))).map Grid.toRows)
private def box30251_12_gram36_run0 : Option (Grid 12) := box30251_12_gram36_run0Rows.map Grid.ofRows
private theorem box30251_12_gram36_run0_eq : (box30251_12_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530)) = box30251_12_gram36_run0 := by decide +kernel

private theorem box30251_12_gram36_run : box30251_12_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530) = box30251_12_gram36_run0 :=
  box30251_12_gram36_run0_eq

def box30251_12_gram36 : Tree 12 := .close 3 0x513053a77530
private theorem box30251_12_gram36_checked : box30251_12_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram36_run (by decide +kernel)

private def box30251_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram35_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_12_gram37_run0 : Option (Grid 12) := box30251_12_gram37_run0Rows.map Grid.ofRows
private theorem box30251_12_gram37_run0_eq : (box30251_12_gram35_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_12_gram37_run0 := by decide +kernel

private theorem box30251_12_gram37_run : box30251_12_gram35_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_12_gram37_run0 :=
  box30251_12_gram37_run0_eq

private def box30251_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram37_run0 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box30251_12_gram37_left : Option (Grid 12) := box30251_12_gram37_leftRows.map Grid.ofRows
private theorem box30251_12_gram37_left_eq : splitChild? row30251Orientation.signs box30251_12_gram37_run0 0 0 3 10 (-163089952817595) false = box30251_12_gram37_left := by decide +kernel

private def box30251_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram37_run0 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box30251_12_gram37_right : Option (Grid 12) := box30251_12_gram37_rightRows.map Grid.ofRows
private theorem box30251_12_gram37_right_eq : splitChild? row30251Orientation.signs box30251_12_gram37_run0 0 0 3 10 (-163089952817595) true = box30251_12_gram37_right := by decide +kernel

private def box30251_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853))).map Grid.toRows)
private def box30251_12_gram38_run0 : Option (Grid 12) := box30251_12_gram38_run0Rows.map Grid.ofRows
private theorem box30251_12_gram38_run0_eq : (box30251_12_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853)) = box30251_12_gram38_run0 := by decide +kernel

private theorem box30251_12_gram38_run : box30251_12_gram37_left.bind (run row30251Orientation.signs 3 0x807387a3a853) = box30251_12_gram38_run0 :=
  box30251_12_gram38_run0_eq

private def box30251_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram38_run0 0 0 0 5 (147778044198634) false).map Grid.toRows)
private def box30251_12_gram38_left : Option (Grid 12) := box30251_12_gram38_leftRows.map Grid.ofRows
private theorem box30251_12_gram38_left_eq : splitChild? row30251Orientation.signs box30251_12_gram38_run0 0 0 0 5 (147778044198634) false = box30251_12_gram38_left := by decide +kernel

private def box30251_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram38_run0 0 0 0 5 (147778044198634) true).map Grid.toRows)
private def box30251_12_gram38_right : Option (Grid 12) := box30251_12_gram38_rightRows.map Grid.ofRows
private theorem box30251_12_gram38_right_eq : splitChild? row30251Orientation.signs box30251_12_gram38_run0 0 0 0 5 (147778044198634) true = box30251_12_gram38_right := by decide +kernel

private theorem box30251_12_gram39_run : box30251_12_gram38_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram38_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram38_left

private def box30251_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram38_left 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram39_left : Option (Grid 12) := box30251_12_gram39_leftRows.map Grid.ofRows
private theorem box30251_12_gram39_left_eq : splitChild? row30251Orientation.signs box30251_12_gram38_left 0 0 3 5 (-49338460039981) false = box30251_12_gram39_left := by decide +kernel

private def box30251_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram38_left 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram39_right : Option (Grid 12) := box30251_12_gram39_rightRows.map Grid.ofRows
private theorem box30251_12_gram39_right_eq : splitChild? row30251Orientation.signs box30251_12_gram38_left 0 0 3 5 (-49338460039981) true = box30251_12_gram39_right := by decide +kernel

private def box30251_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_12_gram40_run0 : Option (Grid 12) := box30251_12_gram40_run0Rows.map Grid.ofRows
private theorem box30251_12_gram40_run0_eq : (box30251_12_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_12_gram40_run0 := by decide +kernel

private theorem box30251_12_gram40_run : box30251_12_gram39_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_12_gram40_run0 :=
  box30251_12_gram40_run0_eq

def box30251_12_gram40 : Tree 12 := .close 2 0x53a77530
private theorem box30251_12_gram40_checked : box30251_12_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram40_run (by decide +kernel)

private def box30251_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_12_gram41_run0 : Option (Grid 12) := box30251_12_gram41_run0Rows.map Grid.ofRows
private theorem box30251_12_gram41_run0_eq : (box30251_12_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_12_gram41_run0 := by decide +kernel

private theorem box30251_12_gram41_run : box30251_12_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_12_gram41_run0 :=
  box30251_12_gram41_run0_eq

def box30251_12_gram41 : Tree 12 := .close 2 0xa084a853
private theorem box30251_12_gram41_checked : box30251_12_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram41_run (by decide +kernel)

def box30251_12_gram39 : Tree 12 := .split 0 0x0 3 5 (-49338460039981) box30251_12_gram40 box30251_12_gram41
private theorem box30251_12_gram39_checked : box30251_12_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram39_run box30251_12_gram39_left_eq box30251_12_gram39_right_eq box30251_12_gram40_checked box30251_12_gram41_checked

private def box30251_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram38_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_12_gram42_run0 : Option (Grid 12) := box30251_12_gram42_run0Rows.map Grid.ofRows
private theorem box30251_12_gram42_run0_eq : (box30251_12_gram38_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_12_gram42_run0 := by decide +kernel

private theorem box30251_12_gram42_run : box30251_12_gram38_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_12_gram42_run0 :=
  box30251_12_gram42_run0_eq

def box30251_12_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_12_gram42_checked : box30251_12_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram42_run (by decide +kernel)

def box30251_12_gram38 : Tree 12 := .split 3 0x807387a3a853 0 5 (147778044198634) box30251_12_gram39 box30251_12_gram42
private theorem box30251_12_gram38_checked : box30251_12_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram38_run box30251_12_gram38_left_eq box30251_12_gram38_right_eq box30251_12_gram39_checked box30251_12_gram42_checked

private def box30251_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853))).map Grid.toRows)
private def box30251_12_gram43_run0 : Option (Grid 12) := box30251_12_gram43_run0Rows.map Grid.ofRows
private theorem box30251_12_gram43_run0_eq : (box30251_12_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853)) = box30251_12_gram43_run0 := by decide +kernel

private theorem box30251_12_gram43_run : box30251_12_gram37_right.bind (run row30251Orientation.signs 6 0xa673768084a587a375a3a853) = box30251_12_gram43_run0 :=
  box30251_12_gram43_run0_eq

private def box30251_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram43_run0 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box30251_12_gram43_left : Option (Grid 12) := box30251_12_gram43_leftRows.map Grid.ofRows
private theorem box30251_12_gram43_left_eq : splitChild? row30251Orientation.signs box30251_12_gram43_run0 0 0 0 5 (157284396116449) false = box30251_12_gram43_left := by decide +kernel

private def box30251_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram43_run0 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box30251_12_gram43_right : Option (Grid 12) := box30251_12_gram43_rightRows.map Grid.ofRows
private theorem box30251_12_gram43_right_eq : splitChild? row30251Orientation.signs box30251_12_gram43_run0 0 0 0 5 (157284396116449) true = box30251_12_gram43_right := by decide +kernel

private theorem box30251_12_gram44_run : box30251_12_gram43_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram43_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram43_left

private def box30251_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram43_left 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram44_left : Option (Grid 12) := box30251_12_gram44_leftRows.map Grid.ofRows
private theorem box30251_12_gram44_left_eq : splitChild? row30251Orientation.signs box30251_12_gram43_left 0 0 3 5 (-49338460039981) false = box30251_12_gram44_left := by decide +kernel

private def box30251_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram43_left 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram44_right : Option (Grid 12) := box30251_12_gram44_rightRows.map Grid.ofRows
private theorem box30251_12_gram44_right_eq : splitChild? row30251Orientation.signs box30251_12_gram43_left 0 0 3 5 (-49338460039981) true = box30251_12_gram44_right := by decide +kernel

private def box30251_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram44_left.bind (run row30251Orientation.signs 14 0x815080a77063a0626052a0517680a18465738753a053805360537530))).map Grid.toRows)
private def box30251_12_gram45_run0 : Option (Grid 12) := box30251_12_gram45_run0Rows.map Grid.ofRows
private theorem box30251_12_gram45_run0_eq : (box30251_12_gram44_left.bind (run row30251Orientation.signs 14 0x815080a77063a0626052a0517680a18465738753a053805360537530)) = box30251_12_gram45_run0 := by decide +kernel

private theorem box30251_12_gram45_run : box30251_12_gram44_left.bind (run row30251Orientation.signs 14 0x815080a77063a0626052a0517680a18465738753a053805360537530) = box30251_12_gram45_run0 :=
  box30251_12_gram45_run0_eq

def box30251_12_gram45 : Tree 12 := .close 14 0x815080a77063a0626052a0517680a18465738753a053805360537530
private theorem box30251_12_gram45_checked : box30251_12_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram45_run (by decide +kernel)

private def box30251_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram44_right.bind (run row30251Orientation.signs 15 0xa68080a6a086a6738063a0626052a0517680a698a1846573a85380536053))).map Grid.toRows)
private def box30251_12_gram46_run0 : Option (Grid 12) := box30251_12_gram46_run0Rows.map Grid.ofRows
private theorem box30251_12_gram46_run0_eq : (box30251_12_gram44_right.bind (run row30251Orientation.signs 15 0xa68080a6a086a6738063a0626052a0517680a698a1846573a85380536053)) = box30251_12_gram46_run0 := by decide +kernel

private theorem box30251_12_gram46_run : box30251_12_gram44_right.bind (run row30251Orientation.signs 15 0xa68080a6a086a6738063a0626052a0517680a698a1846573a85380536053) = box30251_12_gram46_run0 :=
  box30251_12_gram46_run0_eq

def box30251_12_gram46 : Tree 12 := .close 15 0xa68080a6a086a6738063a0626052a0517680a698a1846573a85380536053
private theorem box30251_12_gram46_checked : box30251_12_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram46_run (by decide +kernel)

def box30251_12_gram44 : Tree 12 := .split 0 0x0 3 5 (-49338460039981) box30251_12_gram45 box30251_12_gram46
private theorem box30251_12_gram44_checked : box30251_12_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram44_run box30251_12_gram44_left_eq box30251_12_gram44_right_eq box30251_12_gram45_checked box30251_12_gram46_checked

private def box30251_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_12_gram47_run0 : Option (Grid 12) := box30251_12_gram47_run0Rows.map Grid.ofRows
private theorem box30251_12_gram47_run0_eq : (box30251_12_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_12_gram47_run0 := by decide +kernel

private theorem box30251_12_gram47_run : box30251_12_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_12_gram47_run0 :=
  box30251_12_gram47_run0_eq

def box30251_12_gram47 : Tree 12 := .close 3 0x108580636052
private theorem box30251_12_gram47_checked : box30251_12_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram47_run (by decide +kernel)

def box30251_12_gram43 : Tree 12 := .split 6 0xa673768084a587a375a3a853 0 5 (157284396116449) box30251_12_gram44 box30251_12_gram47
private theorem box30251_12_gram43_checked : box30251_12_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram43_run box30251_12_gram43_left_eq box30251_12_gram43_right_eq box30251_12_gram44_checked box30251_12_gram47_checked

def box30251_12_gram37 : Tree 12 := .split 2 0x80536053 3 10 (-163089952817595) box30251_12_gram38 box30251_12_gram43
private theorem box30251_12_gram37_checked : box30251_12_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram37_run box30251_12_gram37_left_eq box30251_12_gram37_right_eq box30251_12_gram38_checked box30251_12_gram43_checked

def box30251_12_gram35 : Tree 12 := .split 1 0x6052 3 5 (-72088758595504) box30251_12_gram36 box30251_12_gram37
private theorem box30251_12_gram35_checked : box30251_12_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram35_run box30251_12_gram35_left_eq box30251_12_gram35_right_eq box30251_12_gram36_checked box30251_12_gram37_checked

def box30251_12_gram7 : Tree 12 := .split 0 0x0 0 5 (113718984572452) box30251_12_gram8 box30251_12_gram35
private theorem box30251_12_gram7_checked : box30251_12_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram7_run box30251_12_gram7_left_eq box30251_12_gram7_right_eq box30251_12_gram8_checked box30251_12_gram35_checked

private theorem box30251_12_gram48_run : box30251_12_gram6_right.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram6_right :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram6_right

private def box30251_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram6_right 0 0 0 5 (113718984572452) false).map Grid.toRows)
private def box30251_12_gram48_left : Option (Grid 12) := box30251_12_gram48_leftRows.map Grid.ofRows
private theorem box30251_12_gram48_left_eq : splitChild? row30251Orientation.signs box30251_12_gram6_right 0 0 0 5 (113718984572452) false = box30251_12_gram48_left := by decide +kernel

private def box30251_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram6_right 0 0 0 5 (113718984572452) true).map Grid.toRows)
private def box30251_12_gram48_right : Option (Grid 12) := box30251_12_gram48_rightRows.map Grid.ofRows
private theorem box30251_12_gram48_right_eq : splitChild? row30251Orientation.signs box30251_12_gram6_right 0 0 0 5 (113718984572452) true = box30251_12_gram48_right := by decide +kernel

private def box30251_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_12_gram49_run0 : Option (Grid 12) := box30251_12_gram49_run0Rows.map Grid.ofRows
private theorem box30251_12_gram49_run0_eq : (box30251_12_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_12_gram49_run0 := by decide +kernel

private theorem box30251_12_gram49_run : box30251_12_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_12_gram49_run0 :=
  box30251_12_gram49_run0_eq

private def box30251_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram49_run0 0 0 3 5 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram49_left : Option (Grid 12) := box30251_12_gram49_leftRows.map Grid.ofRows
private theorem box30251_12_gram49_left_eq : splitChild? row30251Orientation.signs box30251_12_gram49_run0 0 0 3 5 (-72088758595504) false = box30251_12_gram49_left := by decide +kernel

private def box30251_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram49_run0 0 0 3 5 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram49_right : Option (Grid 12) := box30251_12_gram49_rightRows.map Grid.ofRows
private theorem box30251_12_gram49_right_eq : splitChild? row30251Orientation.signs box30251_12_gram49_run0 0 0 3 5 (-72088758595504) true = box30251_12_gram49_right := by decide +kernel

private theorem box30251_12_gram50_run : box30251_12_gram49_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram49_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram49_left

private def box30251_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram49_left 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram50_left : Option (Grid 12) := box30251_12_gram50_leftRows.map Grid.ofRows
private theorem box30251_12_gram50_left_eq : splitChild? row30251Orientation.signs box30251_12_gram49_left 0 0 3 10 (-72088758595504) false = box30251_12_gram50_left := by decide +kernel

private def box30251_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram49_left 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram50_right : Option (Grid 12) := box30251_12_gram50_rightRows.map Grid.ofRows
private theorem box30251_12_gram50_right_eq : splitChild? row30251Orientation.signs box30251_12_gram49_left 0 0 3 10 (-72088758595504) true = box30251_12_gram50_right := by decide +kernel

private def box30251_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram50_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853))).map Grid.toRows)
private def box30251_12_gram51_run0 : Option (Grid 12) := box30251_12_gram51_run0Rows.map Grid.ofRows
private theorem box30251_12_gram51_run0_eq : (box30251_12_gram50_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853)) = box30251_12_gram51_run0 := by decide +kernel

private theorem box30251_12_gram51_run : box30251_12_gram50_left.bind (run row30251Orientation.signs 6 0xa652658282a575a3a673a853) = box30251_12_gram51_run0 :=
  box30251_12_gram51_run0_eq

private def box30251_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram51_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram51_left : Option (Grid 12) := box30251_12_gram51_leftRows.map Grid.ofRows
private theorem box30251_12_gram51_left_eq : splitChild? row30251Orientation.signs box30251_12_gram51_run0 0 0 0 5 (70153573028455) false = box30251_12_gram51_left := by decide +kernel

private def box30251_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram51_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram51_right : Option (Grid 12) := box30251_12_gram51_rightRows.map Grid.ofRows
private theorem box30251_12_gram51_right_eq : splitChild? row30251Orientation.signs box30251_12_gram51_run0 0 0 0 5 (70153573028455) true = box30251_12_gram51_right := by decide +kernel

private def box30251_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram51_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram52_run0 : Option (Grid 12) := box30251_12_gram52_run0Rows.map Grid.ofRows
private theorem box30251_12_gram52_run0_eq : (box30251_12_gram51_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram52_run0 := by decide +kernel

private theorem box30251_12_gram52_run : box30251_12_gram51_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram52_run0 :=
  box30251_12_gram52_run0_eq

def box30251_12_gram52 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram52_checked : box30251_12_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram52_run (by decide +kernel)

private def box30251_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram51_right.bind (run row30251Orientation.signs 6 0xa0513180612080a56053a182))).map Grid.toRows)
private def box30251_12_gram53_run0 : Option (Grid 12) := box30251_12_gram53_run0Rows.map Grid.ofRows
private theorem box30251_12_gram53_run0_eq : (box30251_12_gram51_right.bind (run row30251Orientation.signs 6 0xa0513180612080a56053a182)) = box30251_12_gram53_run0 := by decide +kernel

private theorem box30251_12_gram53_run : box30251_12_gram51_right.bind (run row30251Orientation.signs 6 0xa0513180612080a56053a182) = box30251_12_gram53_run0 :=
  box30251_12_gram53_run0_eq

private def box30251_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram53_run0 0 0 3 5 (-94839057151027) false).map Grid.toRows)
private def box30251_12_gram53_left : Option (Grid 12) := box30251_12_gram53_leftRows.map Grid.ofRows
private theorem box30251_12_gram53_left_eq : splitChild? row30251Orientation.signs box30251_12_gram53_run0 0 0 3 5 (-94839057151027) false = box30251_12_gram53_left := by decide +kernel

private def box30251_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram53_run0 0 0 3 5 (-94839057151027) true).map Grid.toRows)
private def box30251_12_gram53_right : Option (Grid 12) := box30251_12_gram53_rightRows.map Grid.ofRows
private theorem box30251_12_gram53_right_eq : splitChild? row30251Orientation.signs box30251_12_gram53_run0 0 0 3 5 (-94839057151027) true = box30251_12_gram53_right := by decide +kernel

private def box30251_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram53_left.bind (run row30251Orientation.signs 23 0x60a3a673a6817681a05171a0a620a1206120a08771a5a285826575a3a0838073a853875380536053a65265317530))).map Grid.toRows)
private def box30251_12_gram54_run0 : Option (Grid 12) := box30251_12_gram54_run0Rows.map Grid.ofRows
private theorem box30251_12_gram54_run0_eq : (box30251_12_gram53_left.bind (run row30251Orientation.signs 23 0x60a3a673a6817681a05171a0a620a1206120a08771a5a285826575a3a0838073a853875380536053a65265317530)) = box30251_12_gram54_run0 := by decide +kernel

private theorem box30251_12_gram54_run : box30251_12_gram53_left.bind (run row30251Orientation.signs 23 0x60a3a673a6817681a05171a0a620a1206120a08771a5a285826575a3a0838073a853875380536053a65265317530) = box30251_12_gram54_run0 :=
  box30251_12_gram54_run0_eq

def box30251_12_gram54 : Tree 12 := .close 23 0x60a3a673a6817681a05171a0a620a1206120a08771a5a285826575a3a0838073a853875380536053a65265317530
private theorem box30251_12_gram54_checked : box30251_12_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram54_run (by decide +kernel)

private def box30251_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram53_right.bind (run row30251Orientation.signs 14 0x807387a0a8708730a08780a3a08380738753a051a18680a575a3a853))).map Grid.toRows)
private def box30251_12_gram55_run0 : Option (Grid 12) := box30251_12_gram55_run0Rows.map Grid.ofRows
private theorem box30251_12_gram55_run0_eq : (box30251_12_gram53_right.bind (run row30251Orientation.signs 14 0x807387a0a8708730a08780a3a08380738753a051a18680a575a3a853)) = box30251_12_gram55_run0 := by decide +kernel

private theorem box30251_12_gram55_run : box30251_12_gram53_right.bind (run row30251Orientation.signs 14 0x807387a0a8708730a08780a3a08380738753a051a18680a575a3a853) = box30251_12_gram55_run0 :=
  box30251_12_gram55_run0_eq

def box30251_12_gram55 : Tree 12 := .close 14 0x807387a0a8708730a08780a3a08380738753a051a18680a575a3a853
private theorem box30251_12_gram55_checked : box30251_12_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram55_run (by decide +kernel)

def box30251_12_gram53 : Tree 12 := .split 6 0xa0513180612080a56053a182 3 5 (-94839057151027) box30251_12_gram54 box30251_12_gram55
private theorem box30251_12_gram53_checked : box30251_12_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram53_run box30251_12_gram53_left_eq box30251_12_gram53_right_eq box30251_12_gram54_checked box30251_12_gram55_checked

def box30251_12_gram51 : Tree 12 := .split 6 0xa652658282a575a3a673a853 0 5 (70153573028455) box30251_12_gram52 box30251_12_gram53
private theorem box30251_12_gram51_checked : box30251_12_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram51_run box30251_12_gram51_left_eq box30251_12_gram51_right_eq box30251_12_gram52_checked box30251_12_gram53_checked

private def box30251_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram50_right.bind (run row30251Orientation.signs 16 0xa186a65265826120a28582656582603232a5a285826582a575a3a073a853a653))).map Grid.toRows)
private def box30251_12_gram56_run0 : Option (Grid 12) := box30251_12_gram56_run0Rows.map Grid.ofRows
private theorem box30251_12_gram56_run0_eq : (box30251_12_gram50_right.bind (run row30251Orientation.signs 16 0xa186a65265826120a28582656582603232a5a285826582a575a3a073a853a653)) = box30251_12_gram56_run0 := by decide +kernel

private theorem box30251_12_gram56_run : box30251_12_gram50_right.bind (run row30251Orientation.signs 16 0xa186a65265826120a28582656582603232a5a285826582a575a3a073a853a653) = box30251_12_gram56_run0 :=
  box30251_12_gram56_run0_eq

private def box30251_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram56_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram56_left : Option (Grid 12) := box30251_12_gram56_leftRows.map Grid.ofRows
private theorem box30251_12_gram56_left_eq : splitChild? row30251Orientation.signs box30251_12_gram56_run0 0 0 0 5 (70153573028455) false = box30251_12_gram56_left := by decide +kernel

private def box30251_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram56_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram56_right : Option (Grid 12) := box30251_12_gram56_rightRows.map Grid.ofRows
private theorem box30251_12_gram56_right_eq : splitChild? row30251Orientation.signs box30251_12_gram56_run0 0 0 0 5 (70153573028455) true = box30251_12_gram56_right := by decide +kernel

private def box30251_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150))).map Grid.toRows)
private def box30251_12_gram57_run0 : Option (Grid 12) := box30251_12_gram57_run0Rows.map Grid.ofRows
private theorem box30251_12_gram57_run0_eq : (box30251_12_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150)) = box30251_12_gram57_run0 := by decide +kernel

private theorem box30251_12_gram57_run : box30251_12_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150) = box30251_12_gram57_run0 :=
  box30251_12_gram57_run0_eq

def box30251_12_gram57 : Tree 12 := .close 4 0x70a5a05250212150
private theorem box30251_12_gram57_checked : box30251_12_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram57_run (by decide +kernel)

private def box30251_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram56_right.bind (run row30251Orientation.signs 10 0x50a770a57583a06387a08730a62080a38053a051))).map Grid.toRows)
private def box30251_12_gram58_run0 : Option (Grid 12) := box30251_12_gram58_run0Rows.map Grid.ofRows
private theorem box30251_12_gram58_run0_eq : (box30251_12_gram56_right.bind (run row30251Orientation.signs 10 0x50a770a57583a06387a08730a62080a38053a051)) = box30251_12_gram58_run0 := by decide +kernel

private theorem box30251_12_gram58_run : box30251_12_gram56_right.bind (run row30251Orientation.signs 10 0x50a770a57583a06387a08730a62080a38053a051) = box30251_12_gram58_run0 :=
  box30251_12_gram58_run0_eq

def box30251_12_gram58 : Tree 12 := .close 10 0x50a770a57583a06387a08730a62080a38053a051
private theorem box30251_12_gram58_checked : box30251_12_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram58_run (by decide +kernel)

def box30251_12_gram56 : Tree 12 := .split 16 0xa186a65265826120a28582656582603232a5a285826582a575a3a073a853a653 0 5 (70153573028455) box30251_12_gram57 box30251_12_gram58
private theorem box30251_12_gram56_checked : box30251_12_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram56_run box30251_12_gram56_left_eq box30251_12_gram56_right_eq box30251_12_gram57_checked box30251_12_gram58_checked

def box30251_12_gram50 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box30251_12_gram51 box30251_12_gram56
private theorem box30251_12_gram50_checked : box30251_12_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram50_run box30251_12_gram50_left_eq box30251_12_gram50_right_eq box30251_12_gram51_checked box30251_12_gram56_checked

private def box30251_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram49_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_12_gram59_run0 : Option (Grid 12) := box30251_12_gram59_run0Rows.map Grid.ofRows
private theorem box30251_12_gram59_run0_eq : (box30251_12_gram49_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_12_gram59_run0 := by decide +kernel

private theorem box30251_12_gram59_run : box30251_12_gram49_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_12_gram59_run0 :=
  box30251_12_gram59_run0_eq

private def box30251_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram59_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram59_left : Option (Grid 12) := box30251_12_gram59_leftRows.map Grid.ofRows
private theorem box30251_12_gram59_left_eq : splitChild? row30251Orientation.signs box30251_12_gram59_run0 0 0 3 10 (-72088758595504) false = box30251_12_gram59_left := by decide +kernel

private def box30251_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram59_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram59_right : Option (Grid 12) := box30251_12_gram59_rightRows.map Grid.ofRows
private theorem box30251_12_gram59_right_eq : splitChild? row30251Orientation.signs box30251_12_gram59_run0 0 0 3 10 (-72088758595504) true = box30251_12_gram59_right := by decide +kernel

private theorem box30251_12_gram60_run : box30251_12_gram59_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram59_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram59_left

private def box30251_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram59_left 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box30251_12_gram60_left : Option (Grid 12) := box30251_12_gram60_leftRows.map Grid.ofRows
private theorem box30251_12_gram60_left_eq : splitChild? row30251Orientation.signs box30251_12_gram59_left 0 0 0 5 (70153573028455) false = box30251_12_gram60_left := by decide +kernel

private def box30251_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram59_left 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box30251_12_gram60_right : Option (Grid 12) := box30251_12_gram60_rightRows.map Grid.ofRows
private theorem box30251_12_gram60_right_eq : splitChild? row30251Orientation.signs box30251_12_gram59_left 0 0 0 5 (70153573028455) true = box30251_12_gram60_right := by decide +kernel

private def box30251_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram60_left.bind (run row30251Orientation.signs 3 0x215050212150))).map Grid.toRows)
private def box30251_12_gram61_run0 : Option (Grid 12) := box30251_12_gram61_run0Rows.map Grid.ofRows
private theorem box30251_12_gram61_run0_eq : (box30251_12_gram60_left.bind (run row30251Orientation.signs 3 0x215050212150)) = box30251_12_gram61_run0 := by decide +kernel

private theorem box30251_12_gram61_run : box30251_12_gram60_left.bind (run row30251Orientation.signs 3 0x215050212150) = box30251_12_gram61_run0 :=
  box30251_12_gram61_run0_eq

def box30251_12_gram61 : Tree 12 := .close 3 0x215050212150
private theorem box30251_12_gram61_checked : box30251_12_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram61_run (by decide +kernel)

private def box30251_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram60_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_12_gram62_run0 : Option (Grid 12) := box30251_12_gram62_run0Rows.map Grid.ofRows
private theorem box30251_12_gram62_run0_eq : (box30251_12_gram60_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_12_gram62_run0 := by decide +kernel

private theorem box30251_12_gram62_run : box30251_12_gram60_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_12_gram62_run0 :=
  box30251_12_gram62_run0_eq

private def box30251_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram62_run0 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram62_left : Option (Grid 12) := box30251_12_gram62_leftRows.map Grid.ofRows
private theorem box30251_12_gram62_left_eq : splitChild? row30251Orientation.signs box30251_12_gram62_run0 0 0 3 5 (-49338460039981) false = box30251_12_gram62_left := by decide +kernel

private def box30251_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram62_run0 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram62_right : Option (Grid 12) := box30251_12_gram62_rightRows.map Grid.ofRows
private theorem box30251_12_gram62_right_eq : splitChild? row30251Orientation.signs box30251_12_gram62_run0 0 0 3 5 (-49338460039981) true = box30251_12_gram62_right := by decide +kernel

private def box30251_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram62_left.bind (run row30251Orientation.signs 13 0xa6526032321031a5a051a120a051a12076b8a083a85387538053))).map Grid.toRows)
private def box30251_12_gram63_run0 : Option (Grid 12) := box30251_12_gram63_run0Rows.map Grid.ofRows
private theorem box30251_12_gram63_run0_eq : (box30251_12_gram62_left.bind (run row30251Orientation.signs 13 0xa6526032321031a5a051a120a051a12076b8a083a85387538053)) = box30251_12_gram63_run0 := by decide +kernel

private theorem box30251_12_gram63_run : box30251_12_gram62_left.bind (run row30251Orientation.signs 13 0xa6526032321031a5a051a120a051a12076b8a083a85387538053) = box30251_12_gram63_run0 :=
  box30251_12_gram63_run0_eq

private def box30251_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram63_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box30251_12_gram63_left : Option (Grid 12) := box30251_12_gram63_leftRows.map Grid.ofRows
private theorem box30251_12_gram63_left_eq : splitChild? row30251Orientation.signs box30251_12_gram63_run0 0 0 3 10 (-94839057151027) false = box30251_12_gram63_left := by decide +kernel

private def box30251_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram63_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box30251_12_gram63_right : Option (Grid 12) := box30251_12_gram63_rightRows.map Grid.ofRows
private theorem box30251_12_gram63_right_eq : splitChild? row30251Orientation.signs box30251_12_gram63_run0 0 0 3 10 (-94839057151027) true = box30251_12_gram63_right := by decide +kernel

private def box30251_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram63_left.bind (run row30251Orientation.signs 6 0xa08380738753a06275a3a673))).map Grid.toRows)
private def box30251_12_gram64_run0 : Option (Grid 12) := box30251_12_gram64_run0Rows.map Grid.ofRows
private theorem box30251_12_gram64_run0_eq : (box30251_12_gram63_left.bind (run row30251Orientation.signs 6 0xa08380738753a06275a3a673)) = box30251_12_gram64_run0 := by decide +kernel

private theorem box30251_12_gram64_run : box30251_12_gram63_left.bind (run row30251Orientation.signs 6 0xa08380738753a06275a3a673) = box30251_12_gram64_run0 :=
  box30251_12_gram64_run0_eq

def box30251_12_gram64 : Tree 12 := .close 6 0xa08380738753a06275a3a673
private theorem box30251_12_gram64_checked : box30251_12_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram64_run (by decide +kernel)

private def box30251_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram63_right.bind (run row30251Orientation.signs 10 0xa630a620a08787a380a3a083a673a853603232a0))).map Grid.toRows)
private def box30251_12_gram65_run0 : Option (Grid 12) := box30251_12_gram65_run0Rows.map Grid.ofRows
private theorem box30251_12_gram65_run0_eq : (box30251_12_gram63_right.bind (run row30251Orientation.signs 10 0xa630a620a08787a380a3a083a673a853603232a0)) = box30251_12_gram65_run0 := by decide +kernel

private theorem box30251_12_gram65_run : box30251_12_gram63_right.bind (run row30251Orientation.signs 10 0xa630a620a08787a380a3a083a673a853603232a0) = box30251_12_gram65_run0 :=
  box30251_12_gram65_run0_eq

def box30251_12_gram65 : Tree 12 := .close 10 0xa630a620a08787a380a3a083a673a853603232a0
private theorem box30251_12_gram65_checked : box30251_12_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram65_run (by decide +kernel)

def box30251_12_gram63 : Tree 12 := .split 13 0xa6526032321031a5a051a120a051a12076b8a083a85387538053 3 10 (-94839057151027) box30251_12_gram64 box30251_12_gram65
private theorem box30251_12_gram63_checked : box30251_12_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram63_run box30251_12_gram63_left_eq box30251_12_gram63_right_eq box30251_12_gram64_checked box30251_12_gram65_checked

private def box30251_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram62_right.bind (run row30251Orientation.signs 28 0xa062a652603232a0a680a63080a3a0536582a062a6526032a051321031a582656052a120a6736573a051a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_12_gram66_run0 : Option (Grid 12) := box30251_12_gram66_run0Rows.map Grid.ofRows
private theorem box30251_12_gram66_run0_eq : (box30251_12_gram62_right.bind (run row30251Orientation.signs 28 0xa062a652603232a0a680a63080a3a0536582a062a6526032a051321031a582656052a120a6736573a051a12076b875a3a083a85387538053)) = box30251_12_gram66_run0 := by decide +kernel

private theorem box30251_12_gram66_run : box30251_12_gram62_right.bind (run row30251Orientation.signs 28 0xa062a652603232a0a680a63080a3a0536582a062a6526032a051321031a582656052a120a6736573a051a12076b875a3a083a85387538053) = box30251_12_gram66_run0 :=
  box30251_12_gram66_run0_eq

def box30251_12_gram66 : Tree 12 := .close 28 0xa062a652603232a0a680a63080a3a0536582a062a6526032a051321031a582656052a120a6736573a051a12076b875a3a083a85387538053
private theorem box30251_12_gram66_checked : box30251_12_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram66_run (by decide +kernel)

def box30251_12_gram62 : Tree 12 := .split 1 0x2150 3 5 (-49338460039981) box30251_12_gram63 box30251_12_gram66
private theorem box30251_12_gram62_checked : box30251_12_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram62_run box30251_12_gram62_left_eq box30251_12_gram62_right_eq box30251_12_gram63_checked box30251_12_gram66_checked

def box30251_12_gram60 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box30251_12_gram61 box30251_12_gram62
private theorem box30251_12_gram60_checked : box30251_12_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram60_run box30251_12_gram60_left_eq box30251_12_gram60_right_eq box30251_12_gram61_checked box30251_12_gram62_checked

private def box30251_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram59_right.bind (run row30251Orientation.signs 9 0x63203210216361306032321031a5a120a073))).map Grid.toRows)
private def box30251_12_gram67_run0 : Option (Grid 12) := box30251_12_gram67_run0Rows.map Grid.ofRows
private theorem box30251_12_gram67_run0_eq : (box30251_12_gram59_right.bind (run row30251Orientation.signs 9 0x63203210216361306032321031a5a120a073)) = box30251_12_gram67_run0 := by decide +kernel

private theorem box30251_12_gram67_run : box30251_12_gram59_right.bind (run row30251Orientation.signs 9 0x63203210216361306032321031a5a120a073) = box30251_12_gram67_run0 :=
  box30251_12_gram67_run0_eq

def box30251_12_gram67 : Tree 12 := .close 9 0x63203210216361306032321031a5a120a073
private theorem box30251_12_gram67_checked : box30251_12_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram67_run (by decide +kernel)

def box30251_12_gram59 : Tree 12 := .split 1 0x3180 3 10 (-72088758595504) box30251_12_gram60 box30251_12_gram67
private theorem box30251_12_gram59_checked : box30251_12_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram59_run box30251_12_gram59_left_eq box30251_12_gram59_right_eq box30251_12_gram60_checked box30251_12_gram67_checked

def box30251_12_gram49 : Tree 12 := .split 2 0xa0522150 3 5 (-72088758595504) box30251_12_gram50 box30251_12_gram59
private theorem box30251_12_gram49_checked : box30251_12_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram49_run box30251_12_gram49_left_eq box30251_12_gram49_right_eq box30251_12_gram50_checked box30251_12_gram59_checked

private def box30251_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram48_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_12_gram68_run0 : Option (Grid 12) := box30251_12_gram68_run0Rows.map Grid.ofRows
private theorem box30251_12_gram68_run0_eq : (box30251_12_gram48_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_12_gram68_run0 := by decide +kernel

private theorem box30251_12_gram68_run : box30251_12_gram48_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_12_gram68_run0 :=
  box30251_12_gram68_run0_eq

private def box30251_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram68_run0 0 0 3 5 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram68_left : Option (Grid 12) := box30251_12_gram68_leftRows.map Grid.ofRows
private theorem box30251_12_gram68_left_eq : splitChild? row30251Orientation.signs box30251_12_gram68_run0 0 0 3 5 (-72088758595504) false = box30251_12_gram68_left := by decide +kernel

private def box30251_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram68_run0 0 0 3 5 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram68_right : Option (Grid 12) := box30251_12_gram68_rightRows.map Grid.ofRows
private theorem box30251_12_gram68_right_eq : splitChild? row30251Orientation.signs box30251_12_gram68_run0 0 0 3 5 (-72088758595504) true = box30251_12_gram68_right := by decide +kernel

private def box30251_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram68_left.bind (run row30251Orientation.signs 32 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130a620a18671a580a53165a063a852a051a62065206120a1825062a051215075306520a18682655062a6528730652061205063a853a65361532153a05380536053))).map Grid.toRows)
private def box30251_12_gram69_run0 : Option (Grid 12) := box30251_12_gram69_run0Rows.map Grid.ofRows
private theorem box30251_12_gram69_run0_eq : (box30251_12_gram68_left.bind (run row30251Orientation.signs 32 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130a620a18671a580a53165a063a852a051a62065206120a1825062a051215075306520a18682655062a6528730652061205063a853a65361532153a05380536053)) = box30251_12_gram69_run0 := by decide +kernel

private def box30251_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram69_run0.bind (run row30251Orientation.signs 19 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130))).map Grid.toRows)
private def box30251_12_gram69_run32 : Option (Grid 12) := box30251_12_gram69_run32Rows.map Grid.ofRows
private theorem box30251_12_gram69_run32_eq : (box30251_12_gram69_run0.bind (run row30251Orientation.signs 19 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130)) = box30251_12_gram69_run32 := by decide +kernel

private theorem box30251_12_gram69_run : box30251_12_gram68_left.bind (run row30251Orientation.signs 51 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130a620a18671a580a53165a063a852a051a62065206120a1825062a051215075306520a18682655062a6528730652061205063a853a65361532153a05380536053) = box30251_12_gram69_run32 :=
  run_from_eq row30251Orientation.signs 32 19 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130a620a18671a580a53165a063a852a051a62065206120a1825062a051215075306520a18682655062a6528730652061205063a853a65361532153a05380536053 box30251_12_gram69_run0_eq (box30251_12_gram69_run32_eq)

def box30251_12_gram69 : Tree 12 := .close 51 0x87a0a870a85080a7a05187a0a8508730a18680a5706376818761a0517163a0637680a8507130a620a18671a580a53165a063a852a051a62065206120a1825062a051215075306520a18682655062a6528730652061205063a853a65361532153a05380536053
private theorem box30251_12_gram69_checked : box30251_12_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram69_run (by decide +kernel)

private def box30251_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram68_right.bind (run row30251Orientation.signs 2 0x31808053))).map Grid.toRows)
private def box30251_12_gram70_run0 : Option (Grid 12) := box30251_12_gram70_run0Rows.map Grid.ofRows
private theorem box30251_12_gram70_run0_eq : (box30251_12_gram68_right.bind (run row30251Orientation.signs 2 0x31808053)) = box30251_12_gram70_run0 := by decide +kernel

private theorem box30251_12_gram70_run : box30251_12_gram68_right.bind (run row30251Orientation.signs 2 0x31808053) = box30251_12_gram70_run0 :=
  box30251_12_gram70_run0_eq

private def box30251_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram70_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box30251_12_gram70_left : Option (Grid 12) := box30251_12_gram70_leftRows.map Grid.ofRows
private theorem box30251_12_gram70_left_eq : splitChild? row30251Orientation.signs box30251_12_gram70_run0 0 0 3 10 (-72088758595504) false = box30251_12_gram70_left := by decide +kernel

private def box30251_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram70_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box30251_12_gram70_right : Option (Grid 12) := box30251_12_gram70_rightRows.map Grid.ofRows
private theorem box30251_12_gram70_right_eq : splitChild? row30251Orientation.signs box30251_12_gram70_run0 0 0 3 10 (-72088758595504) true = box30251_12_gram70_right := by decide +kernel

private def box30251_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram70_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_12_gram71_run0 : Option (Grid 12) := box30251_12_gram71_run0Rows.map Grid.ofRows
private theorem box30251_12_gram71_run0_eq : (box30251_12_gram70_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_12_gram71_run0 := by decide +kernel

private theorem box30251_12_gram71_run : box30251_12_gram70_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_12_gram71_run0 :=
  box30251_12_gram71_run0_eq

private def box30251_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram71_run0 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box30251_12_gram71_left : Option (Grid 12) := box30251_12_gram71_leftRows.map Grid.ofRows
private theorem box30251_12_gram71_left_eq : splitChild? row30251Orientation.signs box30251_12_gram71_run0 0 0 0 5 (157284396116449) false = box30251_12_gram71_left := by decide +kernel

private def box30251_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram71_run0 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box30251_12_gram71_right : Option (Grid 12) := box30251_12_gram71_rightRows.map Grid.ofRows
private theorem box30251_12_gram71_right_eq : splitChild? row30251Orientation.signs box30251_12_gram71_run0 0 0 0 5 (157284396116449) true = box30251_12_gram71_right := by decide +kernel

private theorem box30251_12_gram72_run : box30251_12_gram71_left.bind (run row30251Orientation.signs 0 0x0) = box30251_12_gram71_left :=
  run_from_zero row30251Orientation.signs 0 box30251_12_gram71_left

private def box30251_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram71_left 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box30251_12_gram72_left : Option (Grid 12) := box30251_12_gram72_leftRows.map Grid.ofRows
private theorem box30251_12_gram72_left_eq : splitChild? row30251Orientation.signs box30251_12_gram71_left 0 0 3 5 (-49338460039981) false = box30251_12_gram72_left := by decide +kernel

private def box30251_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram71_left 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box30251_12_gram72_right : Option (Grid 12) := box30251_12_gram72_rightRows.map Grid.ofRows
private theorem box30251_12_gram72_right_eq : splitChild? row30251Orientation.signs box30251_12_gram71_left 0 0 3 5 (-49338460039981) true = box30251_12_gram72_right := by decide +kernel

private def box30251_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram72_left.bind (run row30251Orientation.signs 9 0x605360526573768075a38753805360537530))).map Grid.toRows)
private def box30251_12_gram73_run0 : Option (Grid 12) := box30251_12_gram73_run0Rows.map Grid.ofRows
private theorem box30251_12_gram73_run0_eq : (box30251_12_gram72_left.bind (run row30251Orientation.signs 9 0x605360526573768075a38753805360537530)) = box30251_12_gram73_run0 := by decide +kernel

private theorem box30251_12_gram73_run : box30251_12_gram72_left.bind (run row30251Orientation.signs 9 0x605360526573768075a38753805360537530) = box30251_12_gram73_run0 :=
  box30251_12_gram73_run0_eq

def box30251_12_gram73 : Tree 12 := .close 9 0x605360526573768075a38753805360537530
private theorem box30251_12_gram73_checked : box30251_12_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram73_run (by decide +kernel)

private def box30251_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram72_right.bind (run row30251Orientation.signs 20 0xa083806360a2a062a652a0516520a083806360536052a184a673657376b884a575a3a85387538053))).map Grid.toRows)
private def box30251_12_gram74_run0 : Option (Grid 12) := box30251_12_gram74_run0Rows.map Grid.ofRows
private theorem box30251_12_gram74_run0_eq : (box30251_12_gram72_right.bind (run row30251Orientation.signs 20 0xa083806360a2a062a652a0516520a083806360536052a184a673657376b884a575a3a85387538053)) = box30251_12_gram74_run0 := by decide +kernel

private theorem box30251_12_gram74_run : box30251_12_gram72_right.bind (run row30251Orientation.signs 20 0xa083806360a2a062a652a0516520a083806360536052a184a673657376b884a575a3a85387538053) = box30251_12_gram74_run0 :=
  box30251_12_gram74_run0_eq

def box30251_12_gram74 : Tree 12 := .close 20 0xa083806360a2a062a652a0516520a083806360536052a184a673657376b884a575a3a85387538053
private theorem box30251_12_gram74_checked : box30251_12_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram74_run (by decide +kernel)

def box30251_12_gram72 : Tree 12 := .split 0 0x0 3 5 (-49338460039981) box30251_12_gram73 box30251_12_gram74
private theorem box30251_12_gram72_checked : box30251_12_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram72_run box30251_12_gram72_left_eq box30251_12_gram72_right_eq box30251_12_gram73_checked box30251_12_gram74_checked

private def box30251_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_12_gram75_run0 : Option (Grid 12) := box30251_12_gram75_run0Rows.map Grid.ofRows
private theorem box30251_12_gram75_run0_eq : (box30251_12_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_12_gram75_run0 := by decide +kernel

private theorem box30251_12_gram75_run : box30251_12_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_12_gram75_run0 :=
  box30251_12_gram75_run0_eq

def box30251_12_gram75 : Tree 12 := .close 3 0x108580636052
private theorem box30251_12_gram75_checked : box30251_12_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram75_run (by decide +kernel)

def box30251_12_gram71 : Tree 12 := .split 1 0x75a3 0 5 (157284396116449) box30251_12_gram72 box30251_12_gram75
private theorem box30251_12_gram71_checked : box30251_12_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box30251_12_gram71_run box30251_12_gram71_left_eq box30251_12_gram71_right_eq box30251_12_gram72_checked box30251_12_gram75_checked

private def box30251_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_12_gram76_run0 : Option (Grid 12) := box30251_12_gram76_run0Rows.map Grid.ofRows
private theorem box30251_12_gram76_run0_eq : (box30251_12_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_12_gram76_run0 := by decide +kernel

private theorem box30251_12_gram76_run : box30251_12_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_12_gram76_run0 :=
  box30251_12_gram76_run0_eq

private def box30251_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram76_run0 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box30251_12_gram76_left : Option (Grid 12) := box30251_12_gram76_leftRows.map Grid.ofRows
private theorem box30251_12_gram76_left_eq : splitChild? row30251Orientation.signs box30251_12_gram76_run0 0 0 0 5 (157284396116449) false = box30251_12_gram76_left := by decide +kernel

private def box30251_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_12_gram76_run0 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box30251_12_gram76_right : Option (Grid 12) := box30251_12_gram76_rightRows.map Grid.ofRows
private theorem box30251_12_gram76_right_eq : splitChild? row30251Orientation.signs box30251_12_gram76_run0 0 0 0 5 (157284396116449) true = box30251_12_gram76_right := by decide +kernel

private def box30251_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram76_left.bind (run row30251Orientation.signs 17 0xa360a63060a3a063a652a0516520a132603232a0321031a5a051a120a051a1822150))).map Grid.toRows)
private def box30251_12_gram77_run0 : Option (Grid 12) := box30251_12_gram77_run0Rows.map Grid.ofRows
private theorem box30251_12_gram77_run0_eq : (box30251_12_gram76_left.bind (run row30251Orientation.signs 17 0xa360a63060a3a063a652a0516520a132603232a0321031a5a051a120a051a1822150)) = box30251_12_gram77_run0 := by decide +kernel

private theorem box30251_12_gram77_run : box30251_12_gram76_left.bind (run row30251Orientation.signs 17 0xa360a63060a3a063a652a0516520a132603232a0321031a5a051a120a051a1822150) = box30251_12_gram77_run0 :=
  box30251_12_gram77_run0_eq

def box30251_12_gram77 : Tree 12 := .close 17 0xa360a63060a3a063a652a0516520a132603232a0321031a5a051a120a051a1822150
private theorem box30251_12_gram77_checked : box30251_12_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_12_gram77_run (by decide +kernel)

private def box30251_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_12_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_12_gram78_run0 : Option (Grid 12) := box30251_12_gram78_run0Rows.map Grid.ofRows
private theorem box30251_12_gram78_run0_eq : (box30251_12_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_12_gram78_run0 := by decide +kernel

private theorem box30251_12_gram78_run : box30251_12_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_12_gram78_run0 :=
  box30251_12_gram78_run0_eq

def box30251_12_gram78 : Tree 12 := .close 3 0x108580636052
private theorem box30251_12_gram78_checked : box30251_12_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_12_gram78_run (by decide +kernel)

def box30251_12_gram76 : Tree 12 := .split 3 0xa673a073a853 0 5 (157284396116449) box30251_12_gram77 box30251_12_gram78
private theorem box30251_12_gram76_checked : box30251_12_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram76_run box30251_12_gram76_left_eq box30251_12_gram76_right_eq box30251_12_gram77_checked box30251_12_gram78_checked

def box30251_12_gram70 : Tree 12 := .split 2 0x31808053 3 10 (-72088758595504) box30251_12_gram71 box30251_12_gram76
private theorem box30251_12_gram70_checked : box30251_12_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram70_run box30251_12_gram70_left_eq box30251_12_gram70_right_eq box30251_12_gram71_checked box30251_12_gram76_checked

def box30251_12_gram68 : Tree 12 := .split 1 0x6052 3 5 (-72088758595504) box30251_12_gram69 box30251_12_gram70
private theorem box30251_12_gram68_checked : box30251_12_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram68_run box30251_12_gram68_left_eq box30251_12_gram68_right_eq box30251_12_gram69_checked box30251_12_gram70_checked

def box30251_12_gram48 : Tree 12 := .split 0 0x0 0 5 (113718984572452) box30251_12_gram49 box30251_12_gram68
private theorem box30251_12_gram48_checked : box30251_12_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram48_run box30251_12_gram48_left_eq box30251_12_gram48_right_eq box30251_12_gram49_checked box30251_12_gram68_checked

def box30251_12_gram6 : Tree 12 := .split 0 0x0 3 10 (-117589355706549) box30251_12_gram7 box30251_12_gram48
private theorem box30251_12_gram6_checked : box30251_12_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_12_gram6_run box30251_12_gram6_left_eq box30251_12_gram6_right_eq box30251_12_gram7_checked box30251_12_gram48_checked

def box30251_12_gram0 : Tree 12 := .split 3 0x658276b88265 3 5 (-117589355706549) box30251_12_gram1 box30251_12_gram6
private theorem box30251_12_gram0_checked : box30251_12_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_12_start = true :=
  Tree.checkToFrom_split_eq box30251_12_gram0_run box30251_12_gram0_left_eq box30251_12_gram0_right_eq box30251_12_gram1_checked box30251_12_gram6_checked

def box30251_12 : CoherenceTree 12 := .box box30251_12_gram0

theorem box30251_12_checked : box30251_12.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30251_12_gram0)
    box30251_12_start_eq box30251_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
