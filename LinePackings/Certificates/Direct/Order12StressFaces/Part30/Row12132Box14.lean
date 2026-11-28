module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12132_14_start : Option (Grid 12) := box12132_14_startRows.map Grid.ofRows
private theorem box12132_14_start_eq : (some (angleStart row12132Pattern row12132Cuts (208959985835573, 209329421742506))) = box12132_14_start := by decide +kernel

private def box12132_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_start.bind (run row12132Orientation.signs 11 0xa1942130321091a4a194213091a4a194a89591a451a4))).map Grid.toRows)
private def box12132_14_gram0_run0 : Option (Grid 12) := box12132_14_gram0_run0Rows.map Grid.ofRows
private theorem box12132_14_gram0_run0_eq : (box12132_14_start.bind (run row12132Orientation.signs 11 0xa1942130321091a4a194213091a4a194a89591a451a4)) = box12132_14_gram0_run0 := by decide +kernel

private theorem box12132_14_gram0_run : box12132_14_start.bind (run row12132Orientation.signs 11 0xa1942130321091a4a194213091a4a194a89591a451a4) = box12132_14_gram0_run0 :=
  box12132_14_gram0_run0_eq

private def box12132_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_run0 0 0 1 5 (23481125640364) false).map Grid.toRows)
private def box12132_14_gram0_left : Option (Grid 12) := box12132_14_gram0_leftRows.map Grid.ofRows
private theorem box12132_14_gram0_left_eq : splitChild? row12132Orientation.signs box12132_14_gram0_run0 0 0 1 5 (23481125640364) false = box12132_14_gram0_left := by decide +kernel

private def box12132_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_run0 0 0 1 5 (23481125640364) true).map Grid.toRows)
private def box12132_14_gram0_right : Option (Grid 12) := box12132_14_gram0_rightRows.map Grid.ofRows
private theorem box12132_14_gram0_right_eq : splitChild? row12132Orientation.signs box12132_14_gram0_run0 0 0 1 5 (23481125640364) true = box12132_14_gram0_right := by decide +kernel

private theorem box12132_14_gram1_run : box12132_14_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram0_left

private def box12132_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_left 0 0 1 5 (-69443022410707) false).map Grid.toRows)
private def box12132_14_gram1_left : Option (Grid 12) := box12132_14_gram1_leftRows.map Grid.ofRows
private theorem box12132_14_gram1_left_eq : splitChild? row12132Orientation.signs box12132_14_gram0_left 0 0 1 5 (-69443022410707) false = box12132_14_gram1_left := by decide +kernel

private def box12132_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_left 0 0 1 5 (-69443022410707) true).map Grid.toRows)
private def box12132_14_gram1_right : Option (Grid 12) := box12132_14_gram1_rightRows.map Grid.ofRows
private theorem box12132_14_gram1_right_eq : splitChild? row12132Orientation.signs box12132_14_gram0_left 0 0 1 5 (-69443022410707) true = box12132_14_gram1_right := by decide +kernel

private def box12132_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram1_left.bind (run row12132Orientation.signs 4 0x90414031a2514051))).map Grid.toRows)
private def box12132_14_gram2_run0 : Option (Grid 12) := box12132_14_gram2_run0Rows.map Grid.ofRows
private theorem box12132_14_gram2_run0_eq : (box12132_14_gram1_left.bind (run row12132Orientation.signs 4 0x90414031a2514051)) = box12132_14_gram2_run0 := by decide +kernel

private theorem box12132_14_gram2_run : box12132_14_gram1_left.bind (run row12132Orientation.signs 4 0x90414031a2514051) = box12132_14_gram2_run0 :=
  box12132_14_gram2_run0_eq

private def box12132_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram2_run0 0 0 3 10 (-119053892000608) false).map Grid.toRows)
private def box12132_14_gram2_left : Option (Grid 12) := box12132_14_gram2_leftRows.map Grid.ofRows
private theorem box12132_14_gram2_left_eq : splitChild? row12132Orientation.signs box12132_14_gram2_run0 0 0 3 10 (-119053892000608) false = box12132_14_gram2_left := by decide +kernel

private def box12132_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram2_run0 0 0 3 10 (-119053892000608) true).map Grid.toRows)
private def box12132_14_gram2_right : Option (Grid 12) := box12132_14_gram2_rightRows.map Grid.ofRows
private theorem box12132_14_gram2_right_eq : splitChild? row12132Orientation.signs box12132_14_gram2_run0 0 0 3 10 (-119053892000608) true = box12132_14_gram2_right := by decide +kernel

private def box12132_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box12132_14_gram3_run0 : Option (Grid 12) := box12132_14_gram3_run0Rows.map Grid.ofRows
private theorem box12132_14_gram3_run0_eq : (box12132_14_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310)) = box12132_14_gram3_run0 := by decide +kernel

private theorem box12132_14_gram3_run : box12132_14_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310) = box12132_14_gram3_run0 :=
  box12132_14_gram3_run0_eq

private def box12132_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram3_run0 0 0 1 5 (-115905096436243) false).map Grid.toRows)
private def box12132_14_gram3_left : Option (Grid 12) := box12132_14_gram3_leftRows.map Grid.ofRows
private theorem box12132_14_gram3_left_eq : splitChild? row12132Orientation.signs box12132_14_gram3_run0 0 0 1 5 (-115905096436243) false = box12132_14_gram3_left := by decide +kernel

private def box12132_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram3_run0 0 0 1 5 (-115905096436243) true).map Grid.toRows)
private def box12132_14_gram3_right : Option (Grid 12) := box12132_14_gram3_rightRows.map Grid.ofRows
private theorem box12132_14_gram3_right_eq : splitChild? row12132Orientation.signs box12132_14_gram3_run0 0 0 1 5 (-115905096436243) true = box12132_14_gram3_right := by decide +kernel

private def box12132_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram3_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_14_gram4_run0 : Option (Grid 12) := box12132_14_gram4_run0Rows.map Grid.ofRows
private theorem box12132_14_gram4_run0_eq : (box12132_14_gram3_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_14_gram4_run0 := by decide +kernel

private theorem box12132_14_gram4_run : box12132_14_gram3_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_14_gram4_run0 :=
  box12132_14_gram4_run0_eq

def box12132_14_gram4 : Tree 12 := .close 1 0x5041
private theorem box12132_14_gram4_checked : box12132_14_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram4_run (by decide +kernel)

private def box12132_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram3_right.bind (run row12132Orientation.signs 6 0x4031431040314310a0514051))).map Grid.toRows)
private def box12132_14_gram5_run0 : Option (Grid 12) := box12132_14_gram5_run0Rows.map Grid.ofRows
private theorem box12132_14_gram5_run0_eq : (box12132_14_gram3_right.bind (run row12132Orientation.signs 6 0x4031431040314310a0514051)) = box12132_14_gram5_run0 := by decide +kernel

private theorem box12132_14_gram5_run : box12132_14_gram3_right.bind (run row12132Orientation.signs 6 0x4031431040314310a0514051) = box12132_14_gram5_run0 :=
  box12132_14_gram5_run0_eq

private def box12132_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram5_run0 0 0 3 10 (-162464502431399) false).map Grid.toRows)
private def box12132_14_gram5_left : Option (Grid 12) := box12132_14_gram5_leftRows.map Grid.ofRows
private theorem box12132_14_gram5_left_eq : splitChild? row12132Orientation.signs box12132_14_gram5_run0 0 0 3 10 (-162464502431399) false = box12132_14_gram5_left := by decide +kernel

private def box12132_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram5_run0 0 0 3 10 (-162464502431399) true).map Grid.toRows)
private def box12132_14_gram5_right : Option (Grid 12) := box12132_14_gram5_rightRows.map Grid.ofRows
private theorem box12132_14_gram5_right_eq : splitChild? row12132Orientation.signs box12132_14_gram5_run0 0 0 3 10 (-162464502431399) true = box12132_14_gram5_right := by decide +kernel

private def box12132_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1))).map Grid.toRows)
private def box12132_14_gram6_run0 : Option (Grid 12) := box12132_14_gram6_run0Rows.map Grid.ofRows
private theorem box12132_14_gram6_run0_eq : (box12132_14_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1)) = box12132_14_gram6_run0 := by decide +kernel

private theorem box12132_14_gram6_run : box12132_14_gram5_left.bind (run row12132Orientation.signs 2 0x503253a1) = box12132_14_gram6_run0 :=
  box12132_14_gram6_run0_eq

def box12132_14_gram6 : Tree 12 := .close 2 0x503253a1
private theorem box12132_14_gram6_checked : box12132_14_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram6_run (by decide +kernel)

private def box12132_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram5_right.bind (run row12132Orientation.signs 32 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a15091a4a09393a0a1509054a09393a0541093a775a4905475a3a093975153415041403193a054105310431093a775a491a4a1549054403154104310504140314310))).map Grid.toRows)
private def box12132_14_gram7_run0 : Option (Grid 12) := box12132_14_gram7_run0Rows.map Grid.ofRows
private theorem box12132_14_gram7_run0_eq : (box12132_14_gram5_right.bind (run row12132Orientation.signs 32 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a15091a4a09393a0a1509054a09393a0541093a775a4905475a3a093975153415041403193a054105310431093a775a491a4a1549054403154104310504140314310)) = box12132_14_gram7_run0 := by decide +kernel

private def box12132_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram7_run0.bind (run row12132Orientation.signs 19 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a150))).map Grid.toRows)
private def box12132_14_gram7_run32 : Option (Grid 12) := box12132_14_gram7_run32Rows.map Grid.ofRows
private theorem box12132_14_gram7_run32_eq : (box12132_14_gram7_run0.bind (run row12132Orientation.signs 19 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a150)) = box12132_14_gram7_run32 := by decide +kernel

private theorem box12132_14_gram7_run : box12132_14_gram5_right.bind (run row12132Orientation.signs 51 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a15091a4a09393a0a1509054a09393a0541093a775a4905475a3a093975153415041403193a054105310431093a775a491a4a1549054403154104310504140314310) = box12132_14_gram7_run32 :=
  run_from_eq row12132Orientation.signs 32 19 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a15091a4a09393a0a1509054a09393a0541093a775a4905475a3a093975153415041403193a054105310431093a775a491a4a1549054403154104310504140314310 box12132_14_gram7_run0_eq (box12132_14_gram7_run32_eq)

private def box12132_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram7_run32 0 0 1 10 (59579571805537) false).map Grid.toRows)
private def box12132_14_gram7_left : Option (Grid 12) := box12132_14_gram7_leftRows.map Grid.ofRows
private theorem box12132_14_gram7_left_eq : splitChild? row12132Orientation.signs box12132_14_gram7_run32 0 0 1 10 (59579571805537) false = box12132_14_gram7_left := by decide +kernel

private def box12132_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram7_run32 0 0 1 10 (59579571805537) true).map Grid.toRows)
private def box12132_14_gram7_right : Option (Grid 12) := box12132_14_gram7_rightRows.map Grid.ofRows
private theorem box12132_14_gram7_right_eq : splitChild? row12132Orientation.signs box12132_14_gram7_run32 0 0 1 10 (59579571805537) true = box12132_14_gram7_right := by decide +kernel

private def box12132_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram7_left.bind (run row12132Orientation.signs 8 0x91a791a4a19471a991a791a4975475a1))).map Grid.toRows)
private def box12132_14_gram8_run0 : Option (Grid 12) := box12132_14_gram8_run0Rows.map Grid.ofRows
private theorem box12132_14_gram8_run0_eq : (box12132_14_gram7_left.bind (run row12132Orientation.signs 8 0x91a791a4a19471a991a791a4975475a1)) = box12132_14_gram8_run0 := by decide +kernel

private theorem box12132_14_gram8_run : box12132_14_gram7_left.bind (run row12132Orientation.signs 8 0x91a791a4a19471a991a791a4975475a1) = box12132_14_gram8_run0 :=
  box12132_14_gram8_run0_eq

def box12132_14_gram8 : Tree 12 := .close 8 0x91a791a4a19471a991a791a4975475a1
private theorem box12132_14_gram8_checked : box12132_14_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram8_run (by decide +kernel)

private def box12132_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram7_right.bind (run row12132Orientation.signs 8 0xa09490a3a09340a1a051405151a0a150))).map Grid.toRows)
private def box12132_14_gram9_run0 : Option (Grid 12) := box12132_14_gram9_run0Rows.map Grid.ofRows
private theorem box12132_14_gram9_run0_eq : (box12132_14_gram7_right.bind (run row12132Orientation.signs 8 0xa09490a3a09340a1a051405151a0a150)) = box12132_14_gram9_run0 := by decide +kernel

private theorem box12132_14_gram9_run : box12132_14_gram7_right.bind (run row12132Orientation.signs 8 0xa09490a3a09340a1a051405151a0a150) = box12132_14_gram9_run0 :=
  box12132_14_gram9_run0_eq

def box12132_14_gram9 : Tree 12 := .close 8 0xa09490a3a09340a1a051405151a0a150
private theorem box12132_14_gram9_checked : box12132_14_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram9_run (by decide +kernel)

def box12132_14_gram7 : Tree 12 := .split 51 0x93a7a093975193a791a49751a15091a4a09393a0a15093a790a3a093975193a791a49751a15091a4a09393a0a1509054a09393a0541093a775a4905475a3a093975153415041403193a054105310431093a775a491a4a1549054403154104310504140314310 1 10 (59579571805537) box12132_14_gram8 box12132_14_gram9
private theorem box12132_14_gram7_checked : box12132_14_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram7_run box12132_14_gram7_left_eq box12132_14_gram7_right_eq box12132_14_gram8_checked box12132_14_gram9_checked

def box12132_14_gram5 : Tree 12 := .split 6 0x4031431040314310a0514051 3 10 (-162464502431399) box12132_14_gram6 box12132_14_gram7
private theorem box12132_14_gram5_checked : box12132_14_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram5_run box12132_14_gram5_left_eq box12132_14_gram5_right_eq box12132_14_gram6_checked box12132_14_gram7_checked

def box12132_14_gram3 : Tree 12 := .split 4 0x4031431040314310 1 5 (-115905096436243) box12132_14_gram4 box12132_14_gram5
private theorem box12132_14_gram3_checked : box12132_14_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram3_run box12132_14_gram3_left_eq box12132_14_gram3_right_eq box12132_14_gram4_checked box12132_14_gram5_checked

private def box12132_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram2_right.bind (run row12132Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box12132_14_gram10_run0 : Option (Grid 12) := box12132_14_gram10_run0Rows.map Grid.ofRows
private theorem box12132_14_gram10_run0_eq : (box12132_14_gram2_right.bind (run row12132Orientation.signs 4 0x4031431040314310)) = box12132_14_gram10_run0 := by decide +kernel

private theorem box12132_14_gram10_run : box12132_14_gram2_right.bind (run row12132Orientation.signs 4 0x4031431040314310) = box12132_14_gram10_run0 :=
  box12132_14_gram10_run0_eq

private def box12132_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram10_run0 0 0 1 5 (-115905096436243) false).map Grid.toRows)
private def box12132_14_gram10_left : Option (Grid 12) := box12132_14_gram10_leftRows.map Grid.ofRows
private theorem box12132_14_gram10_left_eq : splitChild? row12132Orientation.signs box12132_14_gram10_run0 0 0 1 5 (-115905096436243) false = box12132_14_gram10_left := by decide +kernel

private def box12132_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram10_run0 0 0 1 5 (-115905096436243) true).map Grid.toRows)
private def box12132_14_gram10_right : Option (Grid 12) := box12132_14_gram10_rightRows.map Grid.ofRows
private theorem box12132_14_gram10_right_eq : splitChild? row12132Orientation.signs box12132_14_gram10_run0 0 0 1 5 (-115905096436243) true = box12132_14_gram10_right := by decide +kernel

private def box12132_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram10_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_14_gram11_run0 : Option (Grid 12) := box12132_14_gram11_run0Rows.map Grid.ofRows
private theorem box12132_14_gram11_run0_eq : (box12132_14_gram10_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_14_gram11_run0 := by decide +kernel

private theorem box12132_14_gram11_run : box12132_14_gram10_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_14_gram11_run0 :=
  box12132_14_gram11_run0_eq

def box12132_14_gram11 : Tree 12 := .close 1 0x5041
private theorem box12132_14_gram11_checked : box12132_14_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram11_run (by decide +kernel)

private def box12132_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram10_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051))).map Grid.toRows)
private def box12132_14_gram12_run0 : Option (Grid 12) := box12132_14_gram12_run0Rows.map Grid.ofRows
private theorem box12132_14_gram12_run0_eq : (box12132_14_gram10_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051)) = box12132_14_gram12_run0 := by decide +kernel

private theorem box12132_14_gram12_run : box12132_14_gram10_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051) = box12132_14_gram12_run0 :=
  box12132_14_gram12_run0_eq

private def box12132_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram12_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram12_left : Option (Grid 12) := box12132_14_gram12_leftRows.map Grid.ofRows
private theorem box12132_14_gram12_left_eq : splitChild? row12132Orientation.signs box12132_14_gram12_run0 0 0 3 10 (-73916127129659) false = box12132_14_gram12_left := by decide +kernel

private def box12132_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram12_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram12_right : Option (Grid 12) := box12132_14_gram12_rightRows.map Grid.ofRows
private theorem box12132_14_gram12_right_eq : splitChild? row12132Orientation.signs box12132_14_gram12_run0 0 0 3 10 (-73916127129659) true = box12132_14_gram12_right := by decide +kernel

private def box12132_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram12_left.bind (run row12132Orientation.signs 12 0xa09393a79751403193a0431075a491a4a1549054a0435410))).map Grid.toRows)
private def box12132_14_gram13_run0 : Option (Grid 12) := box12132_14_gram13_run0Rows.map Grid.ofRows
private theorem box12132_14_gram13_run0_eq : (box12132_14_gram12_left.bind (run row12132Orientation.signs 12 0xa09393a79751403193a0431075a491a4a1549054a0435410)) = box12132_14_gram13_run0 := by decide +kernel

private theorem box12132_14_gram13_run : box12132_14_gram12_left.bind (run row12132Orientation.signs 12 0xa09393a79751403193a0431075a491a4a1549054a0435410) = box12132_14_gram13_run0 :=
  box12132_14_gram13_run0_eq

private def box12132_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram13_run0 0 0 1 10 (70751120024607) false).map Grid.toRows)
private def box12132_14_gram13_left : Option (Grid 12) := box12132_14_gram13_leftRows.map Grid.ofRows
private theorem box12132_14_gram13_left_eq : splitChild? row12132Orientation.signs box12132_14_gram13_run0 0 0 1 10 (70751120024607) false = box12132_14_gram13_left := by decide +kernel

private def box12132_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram13_run0 0 0 1 10 (70751120024607) true).map Grid.toRows)
private def box12132_14_gram13_right : Option (Grid 12) := box12132_14_gram13_rightRows.map Grid.ofRows
private theorem box12132_14_gram13_right_eq : splitChild? row12132Orientation.signs box12132_14_gram13_run0 0 0 1 10 (70751120024607) true = box12132_14_gram13_right := by decide +kernel

private def box12132_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram13_left.bind (run row12132Orientation.signs 15 0xa071703171a991a791a4a194709397a1974193a093a791a7975191a4a031))).map Grid.toRows)
private def box12132_14_gram14_run0 : Option (Grid 12) := box12132_14_gram14_run0Rows.map Grid.ofRows
private theorem box12132_14_gram14_run0_eq : (box12132_14_gram13_left.bind (run row12132Orientation.signs 15 0xa071703171a991a791a4a194709397a1974193a093a791a7975191a4a031)) = box12132_14_gram14_run0 := by decide +kernel

private theorem box12132_14_gram14_run : box12132_14_gram13_left.bind (run row12132Orientation.signs 15 0xa071703171a991a791a4a194709397a1974193a093a791a7975191a4a031) = box12132_14_gram14_run0 :=
  box12132_14_gram14_run0_eq

def box12132_14_gram14 : Tree 12 := .close 15 0xa071703171a991a791a4a194709397a1974193a093a791a7975191a4a031
private theorem box12132_14_gram14_checked : box12132_14_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram14_run (by decide +kernel)

private def box12132_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram13_right.bind (run row12132Orientation.signs 6 0xa930931091a490a490a3a051))).map Grid.toRows)
private def box12132_14_gram15_run0 : Option (Grid 12) := box12132_14_gram15_run0Rows.map Grid.ofRows
private theorem box12132_14_gram15_run0_eq : (box12132_14_gram13_right.bind (run row12132Orientation.signs 6 0xa930931091a490a490a3a051)) = box12132_14_gram15_run0 := by decide +kernel

private theorem box12132_14_gram15_run : box12132_14_gram13_right.bind (run row12132Orientation.signs 6 0xa930931091a490a490a3a051) = box12132_14_gram15_run0 :=
  box12132_14_gram15_run0_eq

def box12132_14_gram15 : Tree 12 := .close 6 0xa930931091a490a490a3a051
private theorem box12132_14_gram15_checked : box12132_14_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram15_run (by decide +kernel)

def box12132_14_gram13 : Tree 12 := .split 12 0xa09393a79751403193a0431075a491a4a1549054a0435410 1 10 (70751120024607) box12132_14_gram14 box12132_14_gram15
private theorem box12132_14_gram13_checked : box12132_14_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram13_run box12132_14_gram13_left_eq box12132_14_gram13_right_eq box12132_14_gram14_checked box12132_14_gram15_checked

private def box12132_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram12_right.bind (run row12132Orientation.signs 32 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a24342714031215032404310421072a3a243427150414031431072a372434031324043104210))).map Grid.toRows)
private def box12132_14_gram16_run0 : Option (Grid 12) := box12132_14_gram16_run0Rows.map Grid.ofRows
private theorem box12132_14_gram16_run0_eq : (box12132_14_gram12_right.bind (run row12132Orientation.signs 32 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a24342714031215032404310421072a3a243427150414031431072a372434031324043104210)) = box12132_14_gram16_run0 := by decide +kernel

private def box12132_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram16_run0.bind (run row12132Orientation.signs 2 0x74212130))).map Grid.toRows)
private def box12132_14_gram16_run32 : Option (Grid 12) := box12132_14_gram16_run32Rows.map Grid.ofRows
private theorem box12132_14_gram16_run32_eq : (box12132_14_gram16_run0.bind (run row12132Orientation.signs 2 0x74212130)) = box12132_14_gram16_run32 := by decide +kernel

private theorem box12132_14_gram16_run : box12132_14_gram12_right.bind (run row12132Orientation.signs 34 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a24342714031215032404310421072a3a243427150414031431072a372434031324043104210) = box12132_14_gram16_run32 :=
  run_from_eq row12132Orientation.signs 32 2 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a24342714031215032404310421072a3a243427150414031431072a372434031324043104210 box12132_14_gram16_run0_eq (box12132_14_gram16_run32_eq)

def box12132_14_gram16 : Tree 12 := .close 34 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a24342714031215032404310421072a3a243427150414031431072a372434031324043104210
private theorem box12132_14_gram16_checked : box12132_14_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram16_run (by decide +kernel)

def box12132_14_gram12 : Tree 12 := .split 11 0x403121504310504140314310403143104251a0514051 3 10 (-73916127129659) box12132_14_gram13 box12132_14_gram16
private theorem box12132_14_gram12_checked : box12132_14_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram12_run box12132_14_gram12_left_eq box12132_14_gram12_right_eq box12132_14_gram13_checked box12132_14_gram16_checked

def box12132_14_gram10 : Tree 12 := .split 4 0x4031431040314310 1 5 (-115905096436243) box12132_14_gram11 box12132_14_gram12
private theorem box12132_14_gram10_checked : box12132_14_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram10_run box12132_14_gram10_left_eq box12132_14_gram10_right_eq box12132_14_gram11_checked box12132_14_gram12_checked

def box12132_14_gram2 : Tree 12 := .split 4 0x90414031a2514051 3 10 (-119053892000608) box12132_14_gram3 box12132_14_gram10
private theorem box12132_14_gram2_checked : box12132_14_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram2_run box12132_14_gram2_left_eq box12132_14_gram2_right_eq box12132_14_gram3_checked box12132_14_gram10_checked

private theorem box12132_14_gram17_run : box12132_14_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram1_right

private def box12132_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram1_right 0 0 3 10 (-119053892000608) false).map Grid.toRows)
private def box12132_14_gram17_left : Option (Grid 12) := box12132_14_gram17_leftRows.map Grid.ofRows
private theorem box12132_14_gram17_left_eq : splitChild? row12132Orientation.signs box12132_14_gram1_right 0 0 3 10 (-119053892000608) false = box12132_14_gram17_left := by decide +kernel

private def box12132_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram1_right 0 0 3 10 (-119053892000608) true).map Grid.toRows)
private def box12132_14_gram17_right : Option (Grid 12) := box12132_14_gram17_rightRows.map Grid.ofRows
private theorem box12132_14_gram17_right_eq : splitChild? row12132Orientation.signs box12132_14_gram1_right 0 0 3 10 (-119053892000608) true = box12132_14_gram17_right := by decide +kernel

private def box12132_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_14_gram18_run0 : Option (Grid 12) := box12132_14_gram18_run0Rows.map Grid.ofRows
private theorem box12132_14_gram18_run0_eq : (box12132_14_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_14_gram18_run0 := by decide +kernel

private theorem box12132_14_gram18_run : box12132_14_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_14_gram18_run0 :=
  box12132_14_gram18_run0_eq

private def box12132_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram18_run0 0 0 1 10 (80521165599633) false).map Grid.toRows)
private def box12132_14_gram18_left : Option (Grid 12) := box12132_14_gram18_leftRows.map Grid.ofRows
private theorem box12132_14_gram18_left_eq : splitChild? row12132Orientation.signs box12132_14_gram18_run0 0 0 1 10 (80521165599633) false = box12132_14_gram18_left := by decide +kernel

private def box12132_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram18_run0 0 0 1 10 (80521165599633) true).map Grid.toRows)
private def box12132_14_gram18_right : Option (Grid 12) := box12132_14_gram18_rightRows.map Grid.ofRows
private theorem box12132_14_gram18_right_eq : splitChild? row12132Orientation.signs box12132_14_gram18_run0 0 0 1 10 (80521165599633) true = box12132_14_gram18_right := by decide +kernel

private def box12132_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram18_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_14_gram19_run0 : Option (Grid 12) := box12132_14_gram19_run0Rows.map Grid.ofRows
private theorem box12132_14_gram19_run0_eq : (box12132_14_gram18_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_14_gram19_run0 := by decide +kernel

private theorem box12132_14_gram19_run : box12132_14_gram18_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_14_gram19_run0 :=
  box12132_14_gram19_run0_eq

private def box12132_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram19_run0 0 0 1 5 (-22980948385172) false).map Grid.toRows)
private def box12132_14_gram19_left : Option (Grid 12) := box12132_14_gram19_leftRows.map Grid.ofRows
private theorem box12132_14_gram19_left_eq : splitChild? row12132Orientation.signs box12132_14_gram19_run0 0 0 1 5 (-22980948385172) false = box12132_14_gram19_left := by decide +kernel

private def box12132_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram19_run0 0 0 1 5 (-22980948385172) true).map Grid.toRows)
private def box12132_14_gram19_right : Option (Grid 12) := box12132_14_gram19_rightRows.map Grid.ofRows
private theorem box12132_14_gram19_right_eq : splitChild? row12132Orientation.signs box12132_14_gram19_run0 0 0 1 5 (-22980948385172) true = box12132_14_gram19_right := by decide +kernel

private def box12132_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram19_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a791a4a19491a7975175a1))).map Grid.toRows)
private def box12132_14_gram20_run0 : Option (Grid 12) := box12132_14_gram20_run0Rows.map Grid.ofRows
private theorem box12132_14_gram20_run0_eq : (box12132_14_gram19_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a791a4a19491a7975175a1)) = box12132_14_gram20_run0 := by decide +kernel

private theorem box12132_14_gram20_run : box12132_14_gram19_left.bind (run row12132Orientation.signs 11 0xa19791a4a19497a171a991a791a4a19491a7975175a1) = box12132_14_gram20_run0 :=
  box12132_14_gram20_run0_eq

def box12132_14_gram20 : Tree 12 := .close 11 0xa19791a4a19497a171a991a791a4a19491a7975175a1
private theorem box12132_14_gram20_checked : box12132_14_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram20_run (by decide +kernel)

private def box12132_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram19_right.bind (run row12132Orientation.signs 10 0xa19791a4a19497a171a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_14_gram21_run0 : Option (Grid 12) := box12132_14_gram21_run0Rows.map Grid.ofRows
private theorem box12132_14_gram21_run0_eq : (box12132_14_gram19_right.bind (run row12132Orientation.signs 10 0xa19791a4a19497a171a991a791a4a19491a79751)) = box12132_14_gram21_run0 := by decide +kernel

private theorem box12132_14_gram21_run : box12132_14_gram19_right.bind (run row12132Orientation.signs 10 0xa19791a4a19497a171a991a791a4a19491a79751) = box12132_14_gram21_run0 :=
  box12132_14_gram21_run0_eq

def box12132_14_gram21 : Tree 12 := .close 10 0xa19791a4a19497a171a991a791a4a19491a79751
private theorem box12132_14_gram21_checked : box12132_14_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram21_run (by decide +kernel)

def box12132_14_gram19 : Tree 12 := .split 1 0x91a4 1 5 (-22980948385172) box12132_14_gram20 box12132_14_gram21
private theorem box12132_14_gram19_checked : box12132_14_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram19_run box12132_14_gram19_left_eq box12132_14_gram19_right_eq box12132_14_gram20_checked box12132_14_gram21_checked

private def box12132_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram18_right.bind (run row12132Orientation.signs 12 0x53a7a39797a393a17591a3919751a1b993a791a4b1a3a371))).map Grid.toRows)
private def box12132_14_gram22_run0 : Option (Grid 12) := box12132_14_gram22_run0Rows.map Grid.ofRows
private theorem box12132_14_gram22_run0_eq : (box12132_14_gram18_right.bind (run row12132Orientation.signs 12 0x53a7a39797a393a17591a3919751a1b993a791a4b1a3a371)) = box12132_14_gram22_run0 := by decide +kernel

private theorem box12132_14_gram22_run : box12132_14_gram18_right.bind (run row12132Orientation.signs 12 0x53a7a39797a393a17591a3919751a1b993a791a4b1a3a371) = box12132_14_gram22_run0 :=
  box12132_14_gram22_run0_eq

def box12132_14_gram22 : Tree 12 := .close 12 0x53a7a39797a393a17591a3919751a1b993a791a4b1a3a371
private theorem box12132_14_gram22_checked : box12132_14_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram22_run (by decide +kernel)

def box12132_14_gram18 : Tree 12 := .split 3 0x975191a4a173 1 10 (80521165599633) box12132_14_gram19 box12132_14_gram22
private theorem box12132_14_gram18_checked : box12132_14_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram18_run box12132_14_gram18_left_eq box12132_14_gram18_right_eq box12132_14_gram19_checked box12132_14_gram22_checked

private theorem box12132_14_gram23_run : box12132_14_gram17_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram17_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram17_right

private def box12132_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram17_right 0 0 1 10 (92149535983259) false).map Grid.toRows)
private def box12132_14_gram23_left : Option (Grid 12) := box12132_14_gram23_leftRows.map Grid.ofRows
private theorem box12132_14_gram23_left_eq : splitChild? row12132Orientation.signs box12132_14_gram17_right 0 0 1 10 (92149535983259) false = box12132_14_gram23_left := by decide +kernel

private def box12132_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram17_right 0 0 1 10 (92149535983259) true).map Grid.toRows)
private def box12132_14_gram23_right : Option (Grid 12) := box12132_14_gram23_rightRows.map Grid.ofRows
private theorem box12132_14_gram23_right_eq : splitChild? row12132Orientation.signs box12132_14_gram17_right 0 0 1 10 (92149535983259) true = box12132_14_gram23_right := by decide +kernel

private def box12132_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram23_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_14_gram24_run0 : Option (Grid 12) := box12132_14_gram24_run0Rows.map Grid.ofRows
private theorem box12132_14_gram24_run0_eq : (box12132_14_gram23_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_14_gram24_run0 := by decide +kernel

private theorem box12132_14_gram24_run : box12132_14_gram23_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_14_gram24_run0 :=
  box12132_14_gram24_run0_eq

private def box12132_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram24_run0 0 0 1 5 (-22980948385172) false).map Grid.toRows)
private def box12132_14_gram24_left : Option (Grid 12) := box12132_14_gram24_leftRows.map Grid.ofRows
private theorem box12132_14_gram24_left_eq : splitChild? row12132Orientation.signs box12132_14_gram24_run0 0 0 1 5 (-22980948385172) false = box12132_14_gram24_left := by decide +kernel

private def box12132_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram24_run0 0 0 1 5 (-22980948385172) true).map Grid.toRows)
private def box12132_14_gram24_right : Option (Grid 12) := box12132_14_gram24_rightRows.map Grid.ofRows
private theorem box12132_14_gram24_right_eq : splitChild? row12132Orientation.signs box12132_14_gram24_run0 0 0 1 5 (-22980948385172) true = box12132_14_gram24_right := by decide +kernel

private def box12132_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram24_left.bind (run row12132Orientation.signs 3 0x975175a1a051))).map Grid.toRows)
private def box12132_14_gram25_run0 : Option (Grid 12) := box12132_14_gram25_run0Rows.map Grid.ofRows
private theorem box12132_14_gram25_run0_eq : (box12132_14_gram24_left.bind (run row12132Orientation.signs 3 0x975175a1a051)) = box12132_14_gram25_run0 := by decide +kernel

private theorem box12132_14_gram25_run : box12132_14_gram24_left.bind (run row12132Orientation.signs 3 0x975175a1a051) = box12132_14_gram25_run0 :=
  box12132_14_gram25_run0_eq

private def box12132_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram25_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram25_left : Option (Grid 12) := box12132_14_gram25_leftRows.map Grid.ofRows
private theorem box12132_14_gram25_left_eq : splitChild? row12132Orientation.signs box12132_14_gram25_run0 0 0 3 10 (-73916127129659) false = box12132_14_gram25_left := by decide +kernel

private def box12132_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram25_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram25_right : Option (Grid 12) := box12132_14_gram25_rightRows.map Grid.ofRows
private theorem box12132_14_gram25_right_eq : splitChild? row12132Orientation.signs box12132_14_gram25_run0 0 0 3 10 (-73916127129659) true = box12132_14_gram25_right := by decide +kernel

private def box12132_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram25_left.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_14_gram26_run0 : Option (Grid 12) := box12132_14_gram26_run0Rows.map Grid.ofRows
private theorem box12132_14_gram26_run0_eq : (box12132_14_gram25_left.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_14_gram26_run0 := by decide +kernel

private theorem box12132_14_gram26_run : box12132_14_gram25_left.bind (run row12132Orientation.signs 1 0x93a7) = box12132_14_gram26_run0 :=
  box12132_14_gram26_run0_eq

private def box12132_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram26_run0 0 0 1 10 (60463949120984) false).map Grid.toRows)
private def box12132_14_gram26_left : Option (Grid 12) := box12132_14_gram26_leftRows.map Grid.ofRows
private theorem box12132_14_gram26_left_eq : splitChild? row12132Orientation.signs box12132_14_gram26_run0 0 0 1 10 (60463949120984) false = box12132_14_gram26_left := by decide +kernel

private def box12132_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram26_run0 0 0 1 10 (60463949120984) true).map Grid.toRows)
private def box12132_14_gram26_right : Option (Grid 12) := box12132_14_gram26_rightRows.map Grid.ofRows
private theorem box12132_14_gram26_right_eq : splitChild? row12132Orientation.signs box12132_14_gram26_run0 0 0 1 10 (60463949120984) true = box12132_14_gram26_right := by decide +kernel

private def box12132_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram26_left.bind (run row12132Orientation.signs 5 0xa194a17371a991a791a4))).map Grid.toRows)
private def box12132_14_gram27_run0 : Option (Grid 12) := box12132_14_gram27_run0Rows.map Grid.ofRows
private theorem box12132_14_gram27_run0_eq : (box12132_14_gram26_left.bind (run row12132Orientation.signs 5 0xa194a17371a991a791a4)) = box12132_14_gram27_run0 := by decide +kernel

private theorem box12132_14_gram27_run : box12132_14_gram26_left.bind (run row12132Orientation.signs 5 0xa194a17371a991a791a4) = box12132_14_gram27_run0 :=
  box12132_14_gram27_run0_eq

def box12132_14_gram27 : Tree 12 := .close 5 0xa194a17371a991a791a4
private theorem box12132_14_gram27_checked : box12132_14_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram27_run (by decide +kernel)

private def box12132_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram26_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1))).map Grid.toRows)
private def box12132_14_gram28_run0 : Option (Grid 12) := box12132_14_gram28_run0Rows.map Grid.ofRows
private theorem box12132_14_gram28_run0_eq : (box12132_14_gram26_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1)) = box12132_14_gram28_run0 := by decide +kernel

private theorem box12132_14_gram28_run : box12132_14_gram26_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1) = box12132_14_gram28_run0 :=
  box12132_14_gram28_run0_eq

def box12132_14_gram28 : Tree 12 := .close 8 0x73527591539195719371975191a475a1
private theorem box12132_14_gram28_checked : box12132_14_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram28_run (by decide +kernel)

def box12132_14_gram26 : Tree 12 := .split 1 0x93a7 1 10 (60463949120984) box12132_14_gram27 box12132_14_gram28
private theorem box12132_14_gram26_checked : box12132_14_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram26_run box12132_14_gram26_left_eq box12132_14_gram26_right_eq box12132_14_gram27_checked box12132_14_gram28_checked

private def box12132_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram25_right.bind (run row12132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12132_14_gram29_run0 : Option (Grid 12) := box12132_14_gram29_run0Rows.map Grid.ofRows
private theorem box12132_14_gram29_run0_eq : (box12132_14_gram25_right.bind (run row12132Orientation.signs 1 0x4031)) = box12132_14_gram29_run0 := by decide +kernel

private theorem box12132_14_gram29_run : box12132_14_gram25_right.bind (run row12132Orientation.signs 1 0x4031) = box12132_14_gram29_run0 :=
  box12132_14_gram29_run0_eq

private def box12132_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram29_run0 0 0 1 10 (60463949120984) false).map Grid.toRows)
private def box12132_14_gram29_left : Option (Grid 12) := box12132_14_gram29_leftRows.map Grid.ofRows
private theorem box12132_14_gram29_left_eq : splitChild? row12132Orientation.signs box12132_14_gram29_run0 0 0 1 10 (60463949120984) false = box12132_14_gram29_left := by decide +kernel

private def box12132_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram29_run0 0 0 1 10 (60463949120984) true).map Grid.toRows)
private def box12132_14_gram29_right : Option (Grid 12) := box12132_14_gram29_rightRows.map Grid.ofRows
private theorem box12132_14_gram29_right_eq : splitChild? row12132Orientation.signs box12132_14_gram29_run0 0 0 1 10 (60463949120984) true = box12132_14_gram29_right := by decide +kernel

private def box12132_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031))).map Grid.toRows)
private def box12132_14_gram30_run0 : Option (Grid 12) := box12132_14_gram30_run0Rows.map Grid.ofRows
private theorem box12132_14_gram30_run0_eq : (box12132_14_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031)) = box12132_14_gram30_run0 := by decide +kernel

private theorem box12132_14_gram30_run : box12132_14_gram29_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031) = box12132_14_gram30_run0 :=
  box12132_14_gram30_run0_eq

def box12132_14_gram30 : Tree 12 := .close 4 0x4031431040a1a031
private theorem box12132_14_gram30_checked : box12132_14_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram30_run (by decide +kernel)

private def box12132_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram29_right.bind (run row12132Orientation.signs 13 0xa197719551a4517497a1759195715471975171a991a475a154a1))).map Grid.toRows)
private def box12132_14_gram31_run0 : Option (Grid 12) := box12132_14_gram31_run0Rows.map Grid.ofRows
private theorem box12132_14_gram31_run0_eq : (box12132_14_gram29_right.bind (run row12132Orientation.signs 13 0xa197719551a4517497a1759195715471975171a991a475a154a1)) = box12132_14_gram31_run0 := by decide +kernel

private theorem box12132_14_gram31_run : box12132_14_gram29_right.bind (run row12132Orientation.signs 13 0xa197719551a4517497a1759195715471975171a991a475a154a1) = box12132_14_gram31_run0 :=
  box12132_14_gram31_run0_eq

def box12132_14_gram31 : Tree 12 := .close 13 0xa197719551a4517497a1759195715471975171a991a475a154a1
private theorem box12132_14_gram31_checked : box12132_14_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram31_run (by decide +kernel)

def box12132_14_gram29 : Tree 12 := .split 1 0x4031 1 10 (60463949120984) box12132_14_gram30 box12132_14_gram31
private theorem box12132_14_gram29_checked : box12132_14_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram29_run box12132_14_gram29_left_eq box12132_14_gram29_right_eq box12132_14_gram30_checked box12132_14_gram31_checked

def box12132_14_gram25 : Tree 12 := .split 3 0x975175a1a051 3 10 (-73916127129659) box12132_14_gram26 box12132_14_gram29
private theorem box12132_14_gram25_checked : box12132_14_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram25_run box12132_14_gram25_left_eq box12132_14_gram25_right_eq box12132_14_gram26_checked box12132_14_gram29_checked

private def box12132_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram24_right.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_14_gram32_run0 : Option (Grid 12) := box12132_14_gram32_run0Rows.map Grid.ofRows
private theorem box12132_14_gram32_run0_eq : (box12132_14_gram24_right.bind (run row12132Orientation.signs 1 0x9751)) = box12132_14_gram32_run0 := by decide +kernel

private theorem box12132_14_gram32_run : box12132_14_gram24_right.bind (run row12132Orientation.signs 1 0x9751) = box12132_14_gram32_run0 :=
  box12132_14_gram32_run0_eq

private def box12132_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram32_left : Option (Grid 12) := box12132_14_gram32_leftRows.map Grid.ofRows
private theorem box12132_14_gram32_left_eq : splitChild? row12132Orientation.signs box12132_14_gram32_run0 0 0 3 10 (-73916127129659) false = box12132_14_gram32_left := by decide +kernel

private def box12132_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram32_right : Option (Grid 12) := box12132_14_gram32_rightRows.map Grid.ofRows
private theorem box12132_14_gram32_right_eq : splitChild? row12132Orientation.signs box12132_14_gram32_run0 0 0 3 10 (-73916127129659) true = box12132_14_gram32_right := by decide +kernel

private theorem box12132_14_gram33_run : box12132_14_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram32_left

private def box12132_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_left 0 0 1 10 (60463949120984) false).map Grid.toRows)
private def box12132_14_gram33_left : Option (Grid 12) := box12132_14_gram33_leftRows.map Grid.ofRows
private theorem box12132_14_gram33_left_eq : splitChild? row12132Orientation.signs box12132_14_gram32_left 0 0 1 10 (60463949120984) false = box12132_14_gram33_left := by decide +kernel

private def box12132_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_left 0 0 1 10 (60463949120984) true).map Grid.toRows)
private def box12132_14_gram33_right : Option (Grid 12) := box12132_14_gram33_rightRows.map Grid.ofRows
private theorem box12132_14_gram33_right_eq : splitChild? row12132Orientation.signs box12132_14_gram32_left 0 0 1 10 (60463949120984) true = box12132_14_gram33_right := by decide +kernel

private def box12132_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram33_left.bind (run row12132Orientation.signs 9 0x93a1a37171a993a791a7719591a497a175a1))).map Grid.toRows)
private def box12132_14_gram34_run0 : Option (Grid 12) := box12132_14_gram34_run0Rows.map Grid.ofRows
private theorem box12132_14_gram34_run0_eq : (box12132_14_gram33_left.bind (run row12132Orientation.signs 9 0x93a1a37171a993a791a7719591a497a175a1)) = box12132_14_gram34_run0 := by decide +kernel

private theorem box12132_14_gram34_run : box12132_14_gram33_left.bind (run row12132Orientation.signs 9 0x93a1a37171a993a791a7719591a497a175a1) = box12132_14_gram34_run0 :=
  box12132_14_gram34_run0_eq

def box12132_14_gram34 : Tree 12 := .close 9 0x93a1a37171a993a791a7719591a497a175a1
private theorem box12132_14_gram34_checked : box12132_14_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram34_run (by decide +kernel)

private def box12132_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram33_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1))).map Grid.toRows)
private def box12132_14_gram35_run0 : Option (Grid 12) := box12132_14_gram35_run0Rows.map Grid.ofRows
private theorem box12132_14_gram35_run0_eq : (box12132_14_gram33_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1)) = box12132_14_gram35_run0 := by decide +kernel

private theorem box12132_14_gram35_run : box12132_14_gram33_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1) = box12132_14_gram35_run0 :=
  box12132_14_gram35_run0_eq

def box12132_14_gram35 : Tree 12 := .close 6 0x917575a491a4517475a154a1
private theorem box12132_14_gram35_checked : box12132_14_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram35_run (by decide +kernel)

def box12132_14_gram33 : Tree 12 := .split 0 0x0 1 10 (60463949120984) box12132_14_gram34 box12132_14_gram35
private theorem box12132_14_gram33_checked : box12132_14_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram33_run box12132_14_gram33_left_eq box12132_14_gram33_right_eq box12132_14_gram34_checked box12132_14_gram35_checked

private theorem box12132_14_gram36_run : box12132_14_gram32_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram32_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram32_right

private def box12132_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_right 0 0 1 10 (60463949120984) false).map Grid.toRows)
private def box12132_14_gram36_left : Option (Grid 12) := box12132_14_gram36_leftRows.map Grid.ofRows
private theorem box12132_14_gram36_left_eq : splitChild? row12132Orientation.signs box12132_14_gram32_right 0 0 1 10 (60463949120984) false = box12132_14_gram36_left := by decide +kernel

private def box12132_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram32_right 0 0 1 10 (60463949120984) true).map Grid.toRows)
private def box12132_14_gram36_right : Option (Grid 12) := box12132_14_gram36_rightRows.map Grid.ofRows
private theorem box12132_14_gram36_right_eq : splitChild? row12132Orientation.signs box12132_14_gram32_right 0 0 1 10 (60463949120984) true = box12132_14_gram36_right := by decide +kernel

private def box12132_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram36_left.bind (run row12132Orientation.signs 3 0x53a775a153a1))).map Grid.toRows)
private def box12132_14_gram37_run0 : Option (Grid 12) := box12132_14_gram37_run0Rows.map Grid.ofRows
private theorem box12132_14_gram37_run0_eq : (box12132_14_gram36_left.bind (run row12132Orientation.signs 3 0x53a775a153a1)) = box12132_14_gram37_run0 := by decide +kernel

private theorem box12132_14_gram37_run : box12132_14_gram36_left.bind (run row12132Orientation.signs 3 0x53a775a153a1) = box12132_14_gram37_run0 :=
  box12132_14_gram37_run0_eq

def box12132_14_gram37 : Tree 12 := .close 3 0x53a775a153a1
private theorem box12132_14_gram37_checked : box12132_14_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram37_run (by decide +kernel)

private def box12132_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram36_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1))).map Grid.toRows)
private def box12132_14_gram38_run0 : Option (Grid 12) := box12132_14_gram38_run0Rows.map Grid.ofRows
private theorem box12132_14_gram38_run0_eq : (box12132_14_gram36_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1)) = box12132_14_gram38_run0 := by decide +kernel

private theorem box12132_14_gram38_run : box12132_14_gram36_right.bind (run row12132Orientation.signs 6 0x917575a491a4517475a154a1) = box12132_14_gram38_run0 :=
  box12132_14_gram38_run0_eq

def box12132_14_gram38 : Tree 12 := .close 6 0x917575a491a4517475a154a1
private theorem box12132_14_gram38_checked : box12132_14_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram38_run (by decide +kernel)

def box12132_14_gram36 : Tree 12 := .split 0 0x0 1 10 (60463949120984) box12132_14_gram37 box12132_14_gram38
private theorem box12132_14_gram36_checked : box12132_14_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram36_run box12132_14_gram36_left_eq box12132_14_gram36_right_eq box12132_14_gram37_checked box12132_14_gram38_checked

def box12132_14_gram32 : Tree 12 := .split 1 0x9751 3 10 (-73916127129659) box12132_14_gram33 box12132_14_gram36
private theorem box12132_14_gram32_checked : box12132_14_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram32_run box12132_14_gram32_left_eq box12132_14_gram32_right_eq box12132_14_gram33_checked box12132_14_gram36_checked

def box12132_14_gram24 : Tree 12 := .split 1 0x91a4 1 5 (-22980948385172) box12132_14_gram25 box12132_14_gram32
private theorem box12132_14_gram24_checked : box12132_14_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram24_run box12132_14_gram24_left_eq box12132_14_gram24_right_eq box12132_14_gram25_checked box12132_14_gram32_checked

private def box12132_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram23_right.bind (run row12132Orientation.signs 8 0x97a1975191a4a194759191a4a19491a4))).map Grid.toRows)
private def box12132_14_gram39_run0 : Option (Grid 12) := box12132_14_gram39_run0Rows.map Grid.ofRows
private theorem box12132_14_gram39_run0_eq : (box12132_14_gram23_right.bind (run row12132Orientation.signs 8 0x97a1975191a4a194759191a4a19491a4)) = box12132_14_gram39_run0 := by decide +kernel

private theorem box12132_14_gram39_run : box12132_14_gram23_right.bind (run row12132Orientation.signs 8 0x97a1975191a4a194759191a4a19491a4) = box12132_14_gram39_run0 :=
  box12132_14_gram39_run0_eq

def box12132_14_gram39 : Tree 12 := .close 8 0x97a1975191a4a194759191a4a19491a4
private theorem box12132_14_gram39_checked : box12132_14_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram39_run (by decide +kernel)

def box12132_14_gram23 : Tree 12 := .split 0 0x0 1 10 (92149535983259) box12132_14_gram24 box12132_14_gram39
private theorem box12132_14_gram23_checked : box12132_14_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram23_run box12132_14_gram23_left_eq box12132_14_gram23_right_eq box12132_14_gram24_checked box12132_14_gram39_checked

def box12132_14_gram17 : Tree 12 := .split 0 0x0 3 10 (-119053892000608) box12132_14_gram18 box12132_14_gram23
private theorem box12132_14_gram17_checked : box12132_14_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram17_run box12132_14_gram17_left_eq box12132_14_gram17_right_eq box12132_14_gram18_checked box12132_14_gram23_checked

def box12132_14_gram1 : Tree 12 := .split 0 0x0 1 5 (-69443022410707) box12132_14_gram2 box12132_14_gram17
private theorem box12132_14_gram1_checked : box12132_14_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram1_run box12132_14_gram1_left_eq box12132_14_gram1_right_eq box12132_14_gram2_checked box12132_14_gram17_checked

private theorem box12132_14_gram40_run : box12132_14_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram0_right

private def box12132_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_right 0 0 1 5 (116405273691435) false).map Grid.toRows)
private def box12132_14_gram40_left : Option (Grid 12) := box12132_14_gram40_leftRows.map Grid.ofRows
private theorem box12132_14_gram40_left_eq : splitChild? row12132Orientation.signs box12132_14_gram0_right 0 0 1 5 (116405273691435) false = box12132_14_gram40_left := by decide +kernel

private def box12132_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram0_right 0 0 1 5 (116405273691435) true).map Grid.toRows)
private def box12132_14_gram40_right : Option (Grid 12) := box12132_14_gram40_rightRows.map Grid.ofRows
private theorem box12132_14_gram40_right_eq : splitChild? row12132Orientation.signs box12132_14_gram0_right 0 0 1 5 (116405273691435) true = box12132_14_gram40_right := by decide +kernel

private theorem box12132_14_gram41_run : box12132_14_gram40_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram40_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram40_left

private def box12132_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram40_left 0 0 3 10 (-119053892000608) false).map Grid.toRows)
private def box12132_14_gram41_left : Option (Grid 12) := box12132_14_gram41_leftRows.map Grid.ofRows
private theorem box12132_14_gram41_left_eq : splitChild? row12132Orientation.signs box12132_14_gram40_left 0 0 3 10 (-119053892000608) false = box12132_14_gram41_left := by decide +kernel

private def box12132_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram40_left 0 0 3 10 (-119053892000608) true).map Grid.toRows)
private def box12132_14_gram41_right : Option (Grid 12) := box12132_14_gram41_rightRows.map Grid.ofRows
private theorem box12132_14_gram41_right_eq : splitChild? row12132Orientation.signs box12132_14_gram40_left 0 0 3 10 (-119053892000608) true = box12132_14_gram41_right := by decide +kernel

private theorem box12132_14_gram42_run : box12132_14_gram41_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram41_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram41_left

private def box12132_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram41_left 0 0 1 10 (80521165599633) false).map Grid.toRows)
private def box12132_14_gram42_left : Option (Grid 12) := box12132_14_gram42_leftRows.map Grid.ofRows
private theorem box12132_14_gram42_left_eq : splitChild? row12132Orientation.signs box12132_14_gram41_left 0 0 1 10 (80521165599633) false = box12132_14_gram42_left := by decide +kernel

private def box12132_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram41_left 0 0 1 10 (80521165599633) true).map Grid.toRows)
private def box12132_14_gram42_right : Option (Grid 12) := box12132_14_gram42_rightRows.map Grid.ofRows
private theorem box12132_14_gram42_right_eq : splitChild? row12132Orientation.signs box12132_14_gram41_left 0 0 1 10 (80521165599633) true = box12132_14_gram42_right := by decide +kernel

private theorem box12132_14_gram43_run : box12132_14_gram42_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram42_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram42_left

private def box12132_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram42_left 0 0 1 5 (69943199665899) false).map Grid.toRows)
private def box12132_14_gram43_left : Option (Grid 12) := box12132_14_gram43_leftRows.map Grid.ofRows
private theorem box12132_14_gram43_left_eq : splitChild? row12132Orientation.signs box12132_14_gram42_left 0 0 1 5 (69943199665899) false = box12132_14_gram43_left := by decide +kernel

private def box12132_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram42_left 0 0 1 5 (69943199665899) true).map Grid.toRows)
private def box12132_14_gram43_right : Option (Grid 12) := box12132_14_gram43_rightRows.map Grid.ofRows
private theorem box12132_14_gram43_right_eq : splitChild? row12132Orientation.signs box12132_14_gram42_left 0 0 1 5 (69943199665899) true = box12132_14_gram43_right := by decide +kernel

private theorem box12132_14_gram44_run : box12132_14_gram43_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram43_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram43_left

private def box12132_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram43_left 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12132_14_gram44_left : Option (Grid 12) := box12132_14_gram44_leftRows.map Grid.ofRows
private theorem box12132_14_gram44_left_eq : splitChild? row12132Orientation.signs box12132_14_gram43_left 0 0 3 10 (-164191656871557) false = box12132_14_gram44_left := by decide +kernel

private def box12132_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram43_left 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12132_14_gram44_right : Option (Grid 12) := box12132_14_gram44_rightRows.map Grid.ofRows
private theorem box12132_14_gram44_right_eq : splitChild? row12132Orientation.signs box12132_14_gram43_left 0 0 3 10 (-164191656871557) true = box12132_14_gram44_right := by decide +kernel

private def box12132_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a19791a4a19497a171a991a797a591a4a14375a143a1a173))).map Grid.toRows)
private def box12132_14_gram45_run0 : Option (Grid 12) := box12132_14_gram45_run0Rows.map Grid.ofRows
private theorem box12132_14_gram45_run0_eq : (box12132_14_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a19791a4a19497a171a991a797a591a4a14375a143a1a173)) = box12132_14_gram45_run0 := by decide +kernel

private theorem box12132_14_gram45_run : box12132_14_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a19791a4a19497a171a991a797a591a4a14375a143a1a173) = box12132_14_gram45_run0 :=
  box12132_14_gram45_run0_eq

def box12132_14_gram45 : Tree 12 := .close 13 0x91a7a19791a4a19497a171a991a797a591a4a14375a143a1a173
private theorem box12132_14_gram45_checked : box12132_14_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram45_run (by decide +kernel)

private theorem box12132_14_gram46_run : box12132_14_gram44_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram44_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram44_right

private def box12132_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram44_right 0 0 1 10 (54649763929171) false).map Grid.toRows)
private def box12132_14_gram46_left : Option (Grid 12) := box12132_14_gram46_leftRows.map Grid.ofRows
private theorem box12132_14_gram46_left_eq : splitChild? row12132Orientation.signs box12132_14_gram44_right 0 0 1 10 (54649763929171) false = box12132_14_gram46_left := by decide +kernel

private def box12132_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram44_right 0 0 1 10 (54649763929171) true).map Grid.toRows)
private def box12132_14_gram46_right : Option (Grid 12) := box12132_14_gram46_rightRows.map Grid.ofRows
private theorem box12132_14_gram46_right_eq : splitChild? row12132Orientation.signs box12132_14_gram44_right 0 0 1 10 (54649763929171) true = box12132_14_gram46_right := by decide +kernel

private def box12132_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1))).map Grid.toRows)
private def box12132_14_gram47_run0 : Option (Grid 12) := box12132_14_gram47_run0Rows.map Grid.ofRows
private theorem box12132_14_gram47_run0_eq : (box12132_14_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1)) = box12132_14_gram47_run0 := by decide +kernel

private theorem box12132_14_gram47_run : box12132_14_gram46_left.bind (run row12132Orientation.signs 7 0xa971975171a991a797a591a475a1) = box12132_14_gram47_run0 :=
  box12132_14_gram47_run0_eq

def box12132_14_gram47 : Tree 12 := .close 7 0xa971975171a991a797a591a475a1
private theorem box12132_14_gram47_checked : box12132_14_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram47_run (by decide +kernel)

private def box12132_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram46_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_14_gram48_run0 : Option (Grid 12) := box12132_14_gram48_run0Rows.map Grid.ofRows
private theorem box12132_14_gram48_run0_eq : (box12132_14_gram46_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_14_gram48_run0 := by decide +kernel

private theorem box12132_14_gram48_run : box12132_14_gram46_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_14_gram48_run0 :=
  box12132_14_gram48_run0_eq

def box12132_14_gram48 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_14_gram48_checked : box12132_14_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram48_run (by decide +kernel)

def box12132_14_gram46 : Tree 12 := .split 0 0x0 1 10 (54649763929171) box12132_14_gram47 box12132_14_gram48
private theorem box12132_14_gram46_checked : box12132_14_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram46_run box12132_14_gram46_left_eq box12132_14_gram46_right_eq box12132_14_gram47_checked box12132_14_gram48_checked

def box12132_14_gram44 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12132_14_gram45 box12132_14_gram46
private theorem box12132_14_gram44_checked : box12132_14_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram44_run box12132_14_gram44_left_eq box12132_14_gram44_right_eq box12132_14_gram45_checked box12132_14_gram46_checked

private def box12132_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram43_right.bind (run row12132Orientation.signs 1 0x5310))).map Grid.toRows)
private def box12132_14_gram49_run0 : Option (Grid 12) := box12132_14_gram49_run0Rows.map Grid.ofRows
private theorem box12132_14_gram49_run0_eq : (box12132_14_gram43_right.bind (run row12132Orientation.signs 1 0x5310)) = box12132_14_gram49_run0 := by decide +kernel

private theorem box12132_14_gram49_run : box12132_14_gram43_right.bind (run row12132Orientation.signs 1 0x5310) = box12132_14_gram49_run0 :=
  box12132_14_gram49_run0_eq

private def box12132_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram49_run0 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12132_14_gram49_left : Option (Grid 12) := box12132_14_gram49_leftRows.map Grid.ofRows
private theorem box12132_14_gram49_left_eq : splitChild? row12132Orientation.signs box12132_14_gram49_run0 0 0 3 10 (-164191656871557) false = box12132_14_gram49_left := by decide +kernel

private def box12132_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram49_run0 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12132_14_gram49_right : Option (Grid 12) := box12132_14_gram49_rightRows.map Grid.ofRows
private theorem box12132_14_gram49_right_eq : splitChild? row12132Orientation.signs box12132_14_gram49_run0 0 0 3 10 (-164191656871557) true = box12132_14_gram49_right := by decide +kernel

private def box12132_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram49_left.bind (run row12132Orientation.signs 20 0x71407430713043104073704343a170414073a14343a1708140318173a14343a181a587a3a873a173))).map Grid.toRows)
private def box12132_14_gram50_run0 : Option (Grid 12) := box12132_14_gram50_run0Rows.map Grid.ofRows
private theorem box12132_14_gram50_run0_eq : (box12132_14_gram49_left.bind (run row12132Orientation.signs 20 0x71407430713043104073704343a170414073a14343a1708140318173a14343a181a587a3a873a173)) = box12132_14_gram50_run0 := by decide +kernel

private theorem box12132_14_gram50_run : box12132_14_gram49_left.bind (run row12132Orientation.signs 20 0x71407430713043104073704343a170414073a14343a1708140318173a14343a181a587a3a873a173) = box12132_14_gram50_run0 :=
  box12132_14_gram50_run0_eq

def box12132_14_gram50 : Tree 12 := .close 20 0x71407430713043104073704343a170414073a14343a1708140318173a14343a181a587a3a873a173
private theorem box12132_14_gram50_checked : box12132_14_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram50_run (by decide +kernel)

private def box12132_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram49_right.bind (run row12132Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box12132_14_gram51_run0 : Option (Grid 12) := box12132_14_gram51_run0Rows.map Grid.ofRows
private theorem box12132_14_gram51_run0_eq : (box12132_14_gram49_right.bind (run row12132Orientation.signs 1 0x75a3)) = box12132_14_gram51_run0 := by decide +kernel

private theorem box12132_14_gram51_run : box12132_14_gram49_right.bind (run row12132Orientation.signs 1 0x75a3) = box12132_14_gram51_run0 :=
  box12132_14_gram51_run0_eq

private def box12132_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram51_run0 0 0 1 10 (54649763929171) false).map Grid.toRows)
private def box12132_14_gram51_left : Option (Grid 12) := box12132_14_gram51_leftRows.map Grid.ofRows
private theorem box12132_14_gram51_left_eq : splitChild? row12132Orientation.signs box12132_14_gram51_run0 0 0 1 10 (54649763929171) false = box12132_14_gram51_left := by decide +kernel

private def box12132_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram51_run0 0 0 1 10 (54649763929171) true).map Grid.toRows)
private def box12132_14_gram51_right : Option (Grid 12) := box12132_14_gram51_rightRows.map Grid.ofRows
private theorem box12132_14_gram51_right_eq : splitChild? row12132Orientation.signs box12132_14_gram51_run0 0 0 1 10 (54649763929171) true = box12132_14_gram51_right := by decide +kernel

private def box12132_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram51_left.bind (run row12132Orientation.signs 16 0xa9719751754171a991a797a5517475a175a353212130321021a591a454a1a251))).map Grid.toRows)
private def box12132_14_gram52_run0 : Option (Grid 12) := box12132_14_gram52_run0Rows.map Grid.ofRows
private theorem box12132_14_gram52_run0_eq : (box12132_14_gram51_left.bind (run row12132Orientation.signs 16 0xa9719751754171a991a797a5517475a175a353212130321021a591a454a1a251)) = box12132_14_gram52_run0 := by decide +kernel

private theorem box12132_14_gram52_run : box12132_14_gram51_left.bind (run row12132Orientation.signs 16 0xa9719751754171a991a797a5517475a175a353212130321021a591a454a1a251) = box12132_14_gram52_run0 :=
  box12132_14_gram52_run0_eq

def box12132_14_gram52 : Tree 12 := .close 16 0xa9719751754171a991a797a5517475a175a353212130321021a591a454a1a251
private theorem box12132_14_gram52_checked : box12132_14_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram52_run (by decide +kernel)

private def box12132_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram51_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4))).map Grid.toRows)
private def box12132_14_gram53_run0 : Option (Grid 12) := box12132_14_gram53_run0Rows.map Grid.ofRows
private theorem box12132_14_gram53_run0_eq : (box12132_14_gram51_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4)) = box12132_14_gram53_run0 := by decide +kernel

private theorem box12132_14_gram53_run : box12132_14_gram51_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4) = box12132_14_gram53_run0 :=
  box12132_14_gram53_run0_eq

def box12132_14_gram53 : Tree 12 := .close 5 0x705275a17591975191a4
private theorem box12132_14_gram53_checked : box12132_14_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram53_run (by decide +kernel)

def box12132_14_gram51 : Tree 12 := .split 1 0x75a3 1 10 (54649763929171) box12132_14_gram52 box12132_14_gram53
private theorem box12132_14_gram51_checked : box12132_14_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram51_run box12132_14_gram51_left_eq box12132_14_gram51_right_eq box12132_14_gram52_checked box12132_14_gram53_checked

def box12132_14_gram49 : Tree 12 := .split 1 0x5310 3 10 (-164191656871557) box12132_14_gram50 box12132_14_gram51
private theorem box12132_14_gram49_checked : box12132_14_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram49_run box12132_14_gram49_left_eq box12132_14_gram49_right_eq box12132_14_gram50_checked box12132_14_gram51_checked

def box12132_14_gram43 : Tree 12 := .split 0 0x0 1 5 (69943199665899) box12132_14_gram44 box12132_14_gram49
private theorem box12132_14_gram43_checked : box12132_14_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram43_run box12132_14_gram43_left_eq box12132_14_gram43_right_eq box12132_14_gram44_checked box12132_14_gram49_checked

private def box12132_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram42_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3))).map Grid.toRows)
private def box12132_14_gram54_run0 : Option (Grid 12) := box12132_14_gram54_run0Rows.map Grid.ofRows
private theorem box12132_14_gram54_run0_eq : (box12132_14_gram42_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3)) = box12132_14_gram54_run0 := by decide +kernel

private theorem box12132_14_gram54_run : box12132_14_gram42_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3) = box12132_14_gram54_run0 :=
  box12132_14_gram54_run0_eq

def box12132_14_gram54 : Tree 12 := .close 6 0xa1b9ba94b49393a191a4b1a3
private theorem box12132_14_gram54_checked : box12132_14_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram54_run (by decide +kernel)

def box12132_14_gram42 : Tree 12 := .split 0 0x0 1 10 (80521165599633) box12132_14_gram43 box12132_14_gram54
private theorem box12132_14_gram42_checked : box12132_14_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram42_run box12132_14_gram42_left_eq box12132_14_gram42_right_eq box12132_14_gram43_checked box12132_14_gram54_checked

private theorem box12132_14_gram55_run : box12132_14_gram41_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram41_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram41_right

private def box12132_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram41_right 0 0 1 10 (92434833152021) false).map Grid.toRows)
private def box12132_14_gram55_left : Option (Grid 12) := box12132_14_gram55_leftRows.map Grid.ofRows
private theorem box12132_14_gram55_left_eq : splitChild? row12132Orientation.signs box12132_14_gram41_right 0 0 1 10 (92434833152021) false = box12132_14_gram55_left := by decide +kernel

private def box12132_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram41_right 0 0 1 10 (92434833152021) true).map Grid.toRows)
private def box12132_14_gram55_right : Option (Grid 12) := box12132_14_gram55_rightRows.map Grid.ofRows
private theorem box12132_14_gram55_right_eq : splitChild? row12132Orientation.signs box12132_14_gram41_right 0 0 1 10 (92434833152021) true = box12132_14_gram55_right := by decide +kernel

private theorem box12132_14_gram56_run : box12132_14_gram55_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram55_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram55_left

private def box12132_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram55_left 0 0 1 5 (69943199665899) false).map Grid.toRows)
private def box12132_14_gram56_left : Option (Grid 12) := box12132_14_gram56_leftRows.map Grid.ofRows
private theorem box12132_14_gram56_left_eq : splitChild? row12132Orientation.signs box12132_14_gram55_left 0 0 1 5 (69943199665899) false = box12132_14_gram56_left := by decide +kernel

private def box12132_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram55_left 0 0 1 5 (69943199665899) true).map Grid.toRows)
private def box12132_14_gram56_right : Option (Grid 12) := box12132_14_gram56_rightRows.map Grid.ofRows
private theorem box12132_14_gram56_right_eq : splitChild? row12132Orientation.signs box12132_14_gram55_left 0 0 1 5 (69943199665899) true = box12132_14_gram56_right := by decide +kernel

private theorem box12132_14_gram57_run : box12132_14_gram56_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram56_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram56_left

private def box12132_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram56_left 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram57_left : Option (Grid 12) := box12132_14_gram57_leftRows.map Grid.ofRows
private theorem box12132_14_gram57_left_eq : splitChild? row12132Orientation.signs box12132_14_gram56_left 0 0 3 10 (-73916127129659) false = box12132_14_gram57_left := by decide +kernel

private def box12132_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram56_left 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram57_right : Option (Grid 12) := box12132_14_gram57_rightRows.map Grid.ofRows
private theorem box12132_14_gram57_right_eq : splitChild? row12132Orientation.signs box12132_14_gram56_left 0 0 3 10 (-73916127129659) true = box12132_14_gram57_right := by decide +kernel

private theorem box12132_14_gram58_run : box12132_14_gram57_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram57_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram57_left

private def box12132_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram57_left 0 0 1 10 (60606597705365) false).map Grid.toRows)
private def box12132_14_gram58_left : Option (Grid 12) := box12132_14_gram58_leftRows.map Grid.ofRows
private theorem box12132_14_gram58_left_eq : splitChild? row12132Orientation.signs box12132_14_gram57_left 0 0 1 10 (60606597705365) false = box12132_14_gram58_left := by decide +kernel

private def box12132_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram57_left 0 0 1 10 (60606597705365) true).map Grid.toRows)
private def box12132_14_gram58_right : Option (Grid 12) := box12132_14_gram58_rightRows.map Grid.ofRows
private theorem box12132_14_gram58_right_eq : splitChild? row12132Orientation.signs box12132_14_gram57_left 0 0 1 10 (60606597705365) true = box12132_14_gram58_right := by decide +kernel

private def box12132_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram58_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1))).map Grid.toRows)
private def box12132_14_gram59_run0 : Option (Grid 12) := box12132_14_gram59_run0Rows.map Grid.ofRows
private theorem box12132_14_gram59_run0_eq : (box12132_14_gram58_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1)) = box12132_14_gram59_run0 := by decide +kernel

private theorem box12132_14_gram59_run : box12132_14_gram58_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1) = box12132_14_gram59_run0 :=
  box12132_14_gram59_run0_eq

def box12132_14_gram59 : Tree 12 := .close 7 0xa194a17371a991a797a591a475a1
private theorem box12132_14_gram59_checked : box12132_14_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram59_run (by decide +kernel)

private def box12132_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram58_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4))).map Grid.toRows)
private def box12132_14_gram60_run0 : Option (Grid 12) := box12132_14_gram60_run0Rows.map Grid.ofRows
private theorem box12132_14_gram60_run0_eq : (box12132_14_gram58_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4)) = box12132_14_gram60_run0 := by decide +kernel

private theorem box12132_14_gram60_run : box12132_14_gram58_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4) = box12132_14_gram60_run0 :=
  box12132_14_gram60_run0_eq

def box12132_14_gram60 : Tree 12 := .close 5 0x705275a17591975191a4
private theorem box12132_14_gram60_checked : box12132_14_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram60_run (by decide +kernel)

def box12132_14_gram58 : Tree 12 := .split 0 0x0 1 10 (60606597705365) box12132_14_gram59 box12132_14_gram60
private theorem box12132_14_gram58_checked : box12132_14_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram58_run box12132_14_gram58_left_eq box12132_14_gram58_right_eq box12132_14_gram59_checked box12132_14_gram60_checked

private theorem box12132_14_gram61_run : box12132_14_gram57_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram57_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram57_right

private def box12132_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram57_right 0 0 1 10 (60606597705365) false).map Grid.toRows)
private def box12132_14_gram61_left : Option (Grid 12) := box12132_14_gram61_leftRows.map Grid.ofRows
private theorem box12132_14_gram61_left_eq : splitChild? row12132Orientation.signs box12132_14_gram57_right 0 0 1 10 (60606597705365) false = box12132_14_gram61_left := by decide +kernel

private def box12132_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram57_right 0 0 1 10 (60606597705365) true).map Grid.toRows)
private def box12132_14_gram61_right : Option (Grid 12) := box12132_14_gram61_rightRows.map Grid.ofRows
private theorem box12132_14_gram61_right_eq : splitChild? row12132Orientation.signs box12132_14_gram57_right 0 0 1 10 (60606597705365) true = box12132_14_gram61_right := by decide +kernel

private def box12132_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram61_left.bind (run row12132Orientation.signs 3 0x53a775a153a1))).map Grid.toRows)
private def box12132_14_gram62_run0 : Option (Grid 12) := box12132_14_gram62_run0Rows.map Grid.ofRows
private theorem box12132_14_gram62_run0_eq : (box12132_14_gram61_left.bind (run row12132Orientation.signs 3 0x53a775a153a1)) = box12132_14_gram62_run0 := by decide +kernel

private theorem box12132_14_gram62_run : box12132_14_gram61_left.bind (run row12132Orientation.signs 3 0x53a775a153a1) = box12132_14_gram62_run0 :=
  box12132_14_gram62_run0_eq

def box12132_14_gram62 : Tree 12 := .close 3 0x53a775a153a1
private theorem box12132_14_gram62_checked : box12132_14_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram62_run (by decide +kernel)

private def box12132_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram61_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4))).map Grid.toRows)
private def box12132_14_gram63_run0 : Option (Grid 12) := box12132_14_gram63_run0Rows.map Grid.ofRows
private theorem box12132_14_gram63_run0_eq : (box12132_14_gram61_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4)) = box12132_14_gram63_run0 := by decide +kernel

private theorem box12132_14_gram63_run : box12132_14_gram61_right.bind (run row12132Orientation.signs 5 0x705275a17591975191a4) = box12132_14_gram63_run0 :=
  box12132_14_gram63_run0_eq

def box12132_14_gram63 : Tree 12 := .close 5 0x705275a17591975191a4
private theorem box12132_14_gram63_checked : box12132_14_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram63_run (by decide +kernel)

def box12132_14_gram61 : Tree 12 := .split 0 0x0 1 10 (60606597705365) box12132_14_gram62 box12132_14_gram63
private theorem box12132_14_gram61_checked : box12132_14_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram61_run box12132_14_gram61_left_eq box12132_14_gram61_right_eq box12132_14_gram62_checked box12132_14_gram63_checked

def box12132_14_gram57 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12132_14_gram58 box12132_14_gram61
private theorem box12132_14_gram57_checked : box12132_14_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram57_run box12132_14_gram57_left_eq box12132_14_gram57_right_eq box12132_14_gram58_checked box12132_14_gram61_checked

private theorem box12132_14_gram64_run : box12132_14_gram56_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram56_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram56_right

private def box12132_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram56_right 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram64_left : Option (Grid 12) := box12132_14_gram64_leftRows.map Grid.ofRows
private theorem box12132_14_gram64_left_eq : splitChild? row12132Orientation.signs box12132_14_gram56_right 0 0 3 10 (-73916127129659) false = box12132_14_gram64_left := by decide +kernel

private def box12132_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram56_right 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram64_right : Option (Grid 12) := box12132_14_gram64_rightRows.map Grid.ofRows
private theorem box12132_14_gram64_right_eq : splitChild? row12132Orientation.signs box12132_14_gram56_right 0 0 3 10 (-73916127129659) true = box12132_14_gram64_right := by decide +kernel

private theorem box12132_14_gram65_run : box12132_14_gram64_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram64_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram64_left

private def box12132_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram64_left 0 0 1 10 (60606597705365) false).map Grid.toRows)
private def box12132_14_gram65_left : Option (Grid 12) := box12132_14_gram65_leftRows.map Grid.ofRows
private theorem box12132_14_gram65_left_eq : splitChild? row12132Orientation.signs box12132_14_gram64_left 0 0 1 10 (60606597705365) false = box12132_14_gram65_left := by decide +kernel

private def box12132_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram64_left 0 0 1 10 (60606597705365) true).map Grid.toRows)
private def box12132_14_gram65_right : Option (Grid 12) := box12132_14_gram65_rightRows.map Grid.ofRows
private theorem box12132_14_gram65_right_eq : splitChild? row12132Orientation.signs box12132_14_gram64_left 0 0 1 10 (60606597705365) true = box12132_14_gram65_right := by decide +kernel

private def box12132_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram65_left.bind (run row12132Orientation.signs 9 0x21303210213032102130321021a554a1a251))).map Grid.toRows)
private def box12132_14_gram66_run0 : Option (Grid 12) := box12132_14_gram66_run0Rows.map Grid.ofRows
private theorem box12132_14_gram66_run0_eq : (box12132_14_gram65_left.bind (run row12132Orientation.signs 9 0x21303210213032102130321021a554a1a251)) = box12132_14_gram66_run0 := by decide +kernel

private theorem box12132_14_gram66_run : box12132_14_gram65_left.bind (run row12132Orientation.signs 9 0x21303210213032102130321021a554a1a251) = box12132_14_gram66_run0 :=
  box12132_14_gram66_run0_eq

private def box12132_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram66_run0 0 0 1 5 (93174236678667) false).map Grid.toRows)
private def box12132_14_gram66_left : Option (Grid 12) := box12132_14_gram66_leftRows.map Grid.ofRows
private theorem box12132_14_gram66_left_eq : splitChild? row12132Orientation.signs box12132_14_gram66_run0 0 0 1 5 (93174236678667) false = box12132_14_gram66_left := by decide +kernel

private def box12132_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram66_run0 0 0 1 5 (93174236678667) true).map Grid.toRows)
private def box12132_14_gram66_right : Option (Grid 12) := box12132_14_gram66_rightRows.map Grid.ofRows
private theorem box12132_14_gram66_right_eq : splitChild? row12132Orientation.signs box12132_14_gram66_run0 0 0 1 5 (93174236678667) true = box12132_14_gram66_right := by decide +kernel

private def box12132_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram66_left.bind (run row12132Orientation.signs 3 0x312032a1a251))).map Grid.toRows)
private def box12132_14_gram67_run0 : Option (Grid 12) := box12132_14_gram67_run0Rows.map Grid.ofRows
private theorem box12132_14_gram67_run0_eq : (box12132_14_gram66_left.bind (run row12132Orientation.signs 3 0x312032a1a251)) = box12132_14_gram67_run0 := by decide +kernel

private theorem box12132_14_gram67_run : box12132_14_gram66_left.bind (run row12132Orientation.signs 3 0x312032a1a251) = box12132_14_gram67_run0 :=
  box12132_14_gram67_run0_eq

def box12132_14_gram67 : Tree 12 := .close 3 0x312032a1a251
private theorem box12132_14_gram67_checked : box12132_14_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram67_run (by decide +kernel)

private def box12132_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram66_right.bind (run row12132Orientation.signs 3 0x705275a17541))).map Grid.toRows)
private def box12132_14_gram68_run0 : Option (Grid 12) := box12132_14_gram68_run0Rows.map Grid.ofRows
private theorem box12132_14_gram68_run0_eq : (box12132_14_gram66_right.bind (run row12132Orientation.signs 3 0x705275a17541)) = box12132_14_gram68_run0 := by decide +kernel

private theorem box12132_14_gram68_run : box12132_14_gram66_right.bind (run row12132Orientation.signs 3 0x705275a17541) = box12132_14_gram68_run0 :=
  box12132_14_gram68_run0_eq

def box12132_14_gram68 : Tree 12 := .close 3 0x705275a17541
private theorem box12132_14_gram68_checked : box12132_14_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram68_run (by decide +kernel)

def box12132_14_gram66 : Tree 12 := .split 9 0x21303210213032102130321021a554a1a251 1 5 (93174236678667) box12132_14_gram67 box12132_14_gram68
private theorem box12132_14_gram66_checked : box12132_14_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram66_run box12132_14_gram66_left_eq box12132_14_gram66_right_eq box12132_14_gram67_checked box12132_14_gram68_checked

private def box12132_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram65_right.bind (run row12132Orientation.signs 2 0x93a791a4))).map Grid.toRows)
private def box12132_14_gram69_run0 : Option (Grid 12) := box12132_14_gram69_run0Rows.map Grid.ofRows
private theorem box12132_14_gram69_run0_eq : (box12132_14_gram65_right.bind (run row12132Orientation.signs 2 0x93a791a4)) = box12132_14_gram69_run0 := by decide +kernel

private theorem box12132_14_gram69_run : box12132_14_gram65_right.bind (run row12132Orientation.signs 2 0x93a791a4) = box12132_14_gram69_run0 :=
  box12132_14_gram69_run0_eq

private def box12132_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram69_run0 0 0 1 5 (93174236678667) false).map Grid.toRows)
private def box12132_14_gram69_left : Option (Grid 12) := box12132_14_gram69_leftRows.map Grid.ofRows
private theorem box12132_14_gram69_left_eq : splitChild? row12132Orientation.signs box12132_14_gram69_run0 0 0 1 5 (93174236678667) false = box12132_14_gram69_left := by decide +kernel

private def box12132_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram69_run0 0 0 1 5 (93174236678667) true).map Grid.toRows)
private def box12132_14_gram69_right : Option (Grid 12) := box12132_14_gram69_rightRows.map Grid.ofRows
private theorem box12132_14_gram69_right_eq : splitChild? row12132Orientation.signs box12132_14_gram69_run0 0 0 1 5 (93174236678667) true = box12132_14_gram69_right := by decide +kernel

private def box12132_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram69_left.bind (run row12132Orientation.signs 3 0x705275a17591))).map Grid.toRows)
private def box12132_14_gram70_run0 : Option (Grid 12) := box12132_14_gram70_run0Rows.map Grid.ofRows
private theorem box12132_14_gram70_run0_eq : (box12132_14_gram69_left.bind (run row12132Orientation.signs 3 0x705275a17591)) = box12132_14_gram70_run0 := by decide +kernel

private theorem box12132_14_gram70_run : box12132_14_gram69_left.bind (run row12132Orientation.signs 3 0x705275a17591) = box12132_14_gram70_run0 :=
  box12132_14_gram70_run0_eq

def box12132_14_gram70 : Tree 12 := .close 3 0x705275a17591
private theorem box12132_14_gram70_checked : box12132_14_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram70_run (by decide +kernel)

private def box12132_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram69_right.bind (run row12132Orientation.signs 8 0x705275a1754171a575a354a175915391))).map Grid.toRows)
private def box12132_14_gram71_run0 : Option (Grid 12) := box12132_14_gram71_run0Rows.map Grid.ofRows
private theorem box12132_14_gram71_run0_eq : (box12132_14_gram69_right.bind (run row12132Orientation.signs 8 0x705275a1754171a575a354a175915391)) = box12132_14_gram71_run0 := by decide +kernel

private theorem box12132_14_gram71_run : box12132_14_gram69_right.bind (run row12132Orientation.signs 8 0x705275a1754171a575a354a175915391) = box12132_14_gram71_run0 :=
  box12132_14_gram71_run0_eq

def box12132_14_gram71 : Tree 12 := .close 8 0x705275a1754171a575a354a175915391
private theorem box12132_14_gram71_checked : box12132_14_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram71_run (by decide +kernel)

def box12132_14_gram69 : Tree 12 := .split 2 0x93a791a4 1 5 (93174236678667) box12132_14_gram70 box12132_14_gram71
private theorem box12132_14_gram69_checked : box12132_14_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram69_run box12132_14_gram69_left_eq box12132_14_gram69_right_eq box12132_14_gram70_checked box12132_14_gram71_checked

def box12132_14_gram65 : Tree 12 := .split 0 0x0 1 10 (60606597705365) box12132_14_gram66 box12132_14_gram69
private theorem box12132_14_gram65_checked : box12132_14_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram65_run box12132_14_gram65_left_eq box12132_14_gram65_right_eq box12132_14_gram66_checked box12132_14_gram69_checked

private theorem box12132_14_gram72_run : box12132_14_gram64_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram64_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram64_right

private def box12132_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram64_right 0 0 1 10 (60606597705365) false).map Grid.toRows)
private def box12132_14_gram72_left : Option (Grid 12) := box12132_14_gram72_leftRows.map Grid.ofRows
private theorem box12132_14_gram72_left_eq : splitChild? row12132Orientation.signs box12132_14_gram64_right 0 0 1 10 (60606597705365) false = box12132_14_gram72_left := by decide +kernel

private def box12132_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram64_right 0 0 1 10 (60606597705365) true).map Grid.toRows)
private def box12132_14_gram72_right : Option (Grid 12) := box12132_14_gram72_rightRows.map Grid.ofRows
private theorem box12132_14_gram72_right_eq : splitChild? row12132Orientation.signs box12132_14_gram64_right 0 0 1 10 (60606597705365) true = box12132_14_gram72_right := by decide +kernel

private def box12132_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251))).map Grid.toRows)
private def box12132_14_gram73_run0 : Option (Grid 12) := box12132_14_gram73_run0Rows.map Grid.ofRows
private theorem box12132_14_gram73_run0_eq : (box12132_14_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251)) = box12132_14_gram73_run0 := by decide +kernel

private theorem box12132_14_gram73_run : box12132_14_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251) = box12132_14_gram73_run0 :=
  box12132_14_gram73_run0_eq

def box12132_14_gram73 : Tree 12 := .close 4 0x312021a532a1a251
private theorem box12132_14_gram73_checked : box12132_14_gram73.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram73_run (by decide +kernel)

private def box12132_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram72_right.bind (run row12132Orientation.signs 2 0x95a191a4))).map Grid.toRows)
private def box12132_14_gram74_run0 : Option (Grid 12) := box12132_14_gram74_run0Rows.map Grid.ofRows
private theorem box12132_14_gram74_run0_eq : (box12132_14_gram72_right.bind (run row12132Orientation.signs 2 0x95a191a4)) = box12132_14_gram74_run0 := by decide +kernel

private theorem box12132_14_gram74_run : box12132_14_gram72_right.bind (run row12132Orientation.signs 2 0x95a191a4) = box12132_14_gram74_run0 :=
  box12132_14_gram74_run0_eq

private def box12132_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram74_run0 0 0 1 5 (93174236678667) false).map Grid.toRows)
private def box12132_14_gram74_left : Option (Grid 12) := box12132_14_gram74_leftRows.map Grid.ofRows
private theorem box12132_14_gram74_left_eq : splitChild? row12132Orientation.signs box12132_14_gram74_run0 0 0 1 5 (93174236678667) false = box12132_14_gram74_left := by decide +kernel

private def box12132_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram74_run0 0 0 1 5 (93174236678667) true).map Grid.toRows)
private def box12132_14_gram74_right : Option (Grid 12) := box12132_14_gram74_rightRows.map Grid.ofRows
private theorem box12132_14_gram74_right_eq : splitChild? row12132Orientation.signs box12132_14_gram74_run0 0 0 1 5 (93174236678667) true = box12132_14_gram74_right := by decide +kernel

private def box12132_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram74_left.bind (run row12132Orientation.signs 3 0x705275a17591))).map Grid.toRows)
private def box12132_14_gram75_run0 : Option (Grid 12) := box12132_14_gram75_run0Rows.map Grid.ofRows
private theorem box12132_14_gram75_run0_eq : (box12132_14_gram74_left.bind (run row12132Orientation.signs 3 0x705275a17591)) = box12132_14_gram75_run0 := by decide +kernel

private theorem box12132_14_gram75_run : box12132_14_gram74_left.bind (run row12132Orientation.signs 3 0x705275a17591) = box12132_14_gram75_run0 :=
  box12132_14_gram75_run0_eq

def box12132_14_gram75 : Tree 12 := .close 3 0x705275a17591
private theorem box12132_14_gram75_checked : box12132_14_gram75.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram75_run (by decide +kernel)

private def box12132_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram74_right.bind (run row12132Orientation.signs 6 0x705275a1754171a554a17591))).map Grid.toRows)
private def box12132_14_gram76_run0 : Option (Grid 12) := box12132_14_gram76_run0Rows.map Grid.ofRows
private theorem box12132_14_gram76_run0_eq : (box12132_14_gram74_right.bind (run row12132Orientation.signs 6 0x705275a1754171a554a17591)) = box12132_14_gram76_run0 := by decide +kernel

private theorem box12132_14_gram76_run : box12132_14_gram74_right.bind (run row12132Orientation.signs 6 0x705275a1754171a554a17591) = box12132_14_gram76_run0 :=
  box12132_14_gram76_run0_eq

def box12132_14_gram76 : Tree 12 := .close 6 0x705275a1754171a554a17591
private theorem box12132_14_gram76_checked : box12132_14_gram76.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram76_run (by decide +kernel)

def box12132_14_gram74 : Tree 12 := .split 2 0x95a191a4 1 5 (93174236678667) box12132_14_gram75 box12132_14_gram76
private theorem box12132_14_gram74_checked : box12132_14_gram74.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram74_run box12132_14_gram74_left_eq box12132_14_gram74_right_eq box12132_14_gram75_checked box12132_14_gram76_checked

def box12132_14_gram72 : Tree 12 := .split 0 0x0 1 10 (60606597705365) box12132_14_gram73 box12132_14_gram74
private theorem box12132_14_gram72_checked : box12132_14_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram72_run box12132_14_gram72_left_eq box12132_14_gram72_right_eq box12132_14_gram73_checked box12132_14_gram74_checked

def box12132_14_gram64 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12132_14_gram65 box12132_14_gram72
private theorem box12132_14_gram64_checked : box12132_14_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram64_run box12132_14_gram64_left_eq box12132_14_gram64_right_eq box12132_14_gram65_checked box12132_14_gram72_checked

def box12132_14_gram56 : Tree 12 := .split 0 0x0 1 5 (69943199665899) box12132_14_gram57 box12132_14_gram64
private theorem box12132_14_gram56_checked : box12132_14_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram56_run box12132_14_gram56_left_eq box12132_14_gram56_right_eq box12132_14_gram57_checked box12132_14_gram64_checked

private def box12132_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram55_right.bind (run row12132Orientation.signs 9 0x7052759197a195a191a4a19491a4a19491a4))).map Grid.toRows)
private def box12132_14_gram77_run0 : Option (Grid 12) := box12132_14_gram77_run0Rows.map Grid.ofRows
private theorem box12132_14_gram77_run0_eq : (box12132_14_gram55_right.bind (run row12132Orientation.signs 9 0x7052759197a195a191a4a19491a4a19491a4)) = box12132_14_gram77_run0 := by decide +kernel

private theorem box12132_14_gram77_run : box12132_14_gram55_right.bind (run row12132Orientation.signs 9 0x7052759197a195a191a4a19491a4a19491a4) = box12132_14_gram77_run0 :=
  box12132_14_gram77_run0_eq

def box12132_14_gram77 : Tree 12 := .close 9 0x7052759197a195a191a4a19491a4a19491a4
private theorem box12132_14_gram77_checked : box12132_14_gram77.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram77_run (by decide +kernel)

def box12132_14_gram55 : Tree 12 := .split 0 0x0 1 10 (92434833152021) box12132_14_gram56 box12132_14_gram77
private theorem box12132_14_gram55_checked : box12132_14_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram55_run box12132_14_gram55_left_eq box12132_14_gram55_right_eq box12132_14_gram56_checked box12132_14_gram77_checked

def box12132_14_gram41 : Tree 12 := .split 0 0x0 3 10 (-119053892000608) box12132_14_gram42 box12132_14_gram55
private theorem box12132_14_gram41_checked : box12132_14_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram41_run box12132_14_gram41_left_eq box12132_14_gram41_right_eq box12132_14_gram42_checked box12132_14_gram55_checked

private def box12132_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram40_right.bind (run row12132Orientation.signs 10 0x5132213032102130321021303210213032102153))).map Grid.toRows)
private def box12132_14_gram78_run0 : Option (Grid 12) := box12132_14_gram78_run0Rows.map Grid.ofRows
private theorem box12132_14_gram78_run0_eq : (box12132_14_gram40_right.bind (run row12132Orientation.signs 10 0x5132213032102130321021303210213032102153)) = box12132_14_gram78_run0 := by decide +kernel

private theorem box12132_14_gram78_run : box12132_14_gram40_right.bind (run row12132Orientation.signs 10 0x5132213032102130321021303210213032102153) = box12132_14_gram78_run0 :=
  box12132_14_gram78_run0_eq

private def box12132_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_run0 0 0 3 10 (-119053892000608) false).map Grid.toRows)
private def box12132_14_gram78_left : Option (Grid 12) := box12132_14_gram78_leftRows.map Grid.ofRows
private theorem box12132_14_gram78_left_eq : splitChild? row12132Orientation.signs box12132_14_gram78_run0 0 0 3 10 (-119053892000608) false = box12132_14_gram78_left := by decide +kernel

private def box12132_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_run0 0 0 3 10 (-119053892000608) true).map Grid.toRows)
private def box12132_14_gram78_right : Option (Grid 12) := box12132_14_gram78_rightRows.map Grid.ofRows
private theorem box12132_14_gram78_right_eq : splitChild? row12132Orientation.signs box12132_14_gram78_run0 0 0 3 10 (-119053892000608) true = box12132_14_gram78_right := by decide +kernel

private theorem box12132_14_gram79_run : box12132_14_gram78_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram78_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram78_left

private def box12132_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_left 0 0 1 10 (80521165599633) false).map Grid.toRows)
private def box12132_14_gram79_left : Option (Grid 12) := box12132_14_gram79_leftRows.map Grid.ofRows
private theorem box12132_14_gram79_left_eq : splitChild? row12132Orientation.signs box12132_14_gram78_left 0 0 1 10 (80521165599633) false = box12132_14_gram79_left := by decide +kernel

private def box12132_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_left 0 0 1 10 (80521165599633) true).map Grid.toRows)
private def box12132_14_gram79_right : Option (Grid 12) := box12132_14_gram79_rightRows.map Grid.ofRows
private theorem box12132_14_gram79_right_eq : splitChild? row12132Orientation.signs box12132_14_gram78_left 0 0 1 10 (80521165599633) true = box12132_14_gram79_right := by decide +kernel

private theorem box12132_14_gram80_run : box12132_14_gram79_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram79_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram79_left

private def box12132_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram79_left 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12132_14_gram80_left : Option (Grid 12) := box12132_14_gram80_leftRows.map Grid.ofRows
private theorem box12132_14_gram80_left_eq : splitChild? row12132Orientation.signs box12132_14_gram79_left 0 0 3 10 (-164191656871557) false = box12132_14_gram80_left := by decide +kernel

private def box12132_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram79_left 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12132_14_gram80_right : Option (Grid 12) := box12132_14_gram80_rightRows.map Grid.ofRows
private theorem box12132_14_gram80_right_eq : splitChild? row12132Orientation.signs box12132_14_gram79_left 0 0 3 10 (-164191656871557) true = box12132_14_gram80_right := by decide +kernel

private def box12132_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram80_left.bind (run row12132Orientation.signs 7 0xa53153a775a353a1753153a7a173))).map Grid.toRows)
private def box12132_14_gram81_run0 : Option (Grid 12) := box12132_14_gram81_run0Rows.map Grid.ofRows
private theorem box12132_14_gram81_run0_eq : (box12132_14_gram80_left.bind (run row12132Orientation.signs 7 0xa53153a775a353a1753153a7a173)) = box12132_14_gram81_run0 := by decide +kernel

private theorem box12132_14_gram81_run : box12132_14_gram80_left.bind (run row12132Orientation.signs 7 0xa53153a775a353a1753153a7a173) = box12132_14_gram81_run0 :=
  box12132_14_gram81_run0_eq

def box12132_14_gram81 : Tree 12 := .close 7 0xa53153a775a353a1753153a7a173
private theorem box12132_14_gram81_checked : box12132_14_gram81.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram81_run (by decide +kernel)

private theorem box12132_14_gram82_run : box12132_14_gram80_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram80_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram80_right

private def box12132_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram80_right 0 0 1 5 (157619995067694) false).map Grid.toRows)
private def box12132_14_gram82_left : Option (Grid 12) := box12132_14_gram82_leftRows.map Grid.ofRows
private theorem box12132_14_gram82_left_eq : splitChild? row12132Orientation.signs box12132_14_gram80_right 0 0 1 5 (157619995067694) false = box12132_14_gram82_left := by decide +kernel

private def box12132_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram80_right 0 0 1 5 (157619995067694) true).map Grid.toRows)
private def box12132_14_gram82_right : Option (Grid 12) := box12132_14_gram82_rightRows.map Grid.ofRows
private theorem box12132_14_gram82_right_eq : splitChild? row12132Orientation.signs box12132_14_gram80_right 0 0 1 5 (157619995067694) true = box12132_14_gram82_right := by decide +kernel

private def box12132_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram82_left.bind (run row12132Orientation.signs 32 0x21979276916591a496537253a1526532613297a175a192a1657197516321532121306120321093a521a5938591a475a3a1526032a251723153212130321092a521a5a251))).map Grid.toRows)
private def box12132_14_gram83_run0 : Option (Grid 12) := box12132_14_gram83_run0Rows.map Grid.ofRows
private theorem box12132_14_gram83_run0_eq : (box12132_14_gram82_left.bind (run row12132Orientation.signs 32 0x21979276916591a496537253a1526532613297a175a192a1657197516321532121306120321093a521a5938591a475a3a1526032a251723153212130321092a521a5a251)) = box12132_14_gram83_run0 := by decide +kernel

private def box12132_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram83_run0.bind (run row12132Orientation.signs 2 0x21979276))).map Grid.toRows)
private def box12132_14_gram83_run32 : Option (Grid 12) := box12132_14_gram83_run32Rows.map Grid.ofRows
private theorem box12132_14_gram83_run32_eq : (box12132_14_gram83_run0.bind (run row12132Orientation.signs 2 0x21979276)) = box12132_14_gram83_run32 := by decide +kernel

private theorem box12132_14_gram83_run : box12132_14_gram82_left.bind (run row12132Orientation.signs 34 0x21979276916591a496537253a1526532613297a175a192a1657197516321532121306120321093a521a5938591a475a3a1526032a251723153212130321092a521a5a251) = box12132_14_gram83_run32 :=
  run_from_eq row12132Orientation.signs 32 2 0x21979276916591a496537253a1526532613297a175a192a1657197516321532121306120321093a521a5938591a475a3a1526032a251723153212130321092a521a5a251 box12132_14_gram83_run0_eq (box12132_14_gram83_run32_eq)

def box12132_14_gram83 : Tree 12 := .close 34 0x21979276916591a496537253a1526532613297a175a192a1657197516321532121306120321093a521a5938591a475a3a1526032a251723153212130321092a521a5a251
private theorem box12132_14_gram83_checked : box12132_14_gram83.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram83_run (by decide +kernel)

private def box12132_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321))).map Grid.toRows)
private def box12132_14_gram84_run0 : Option (Grid 12) := box12132_14_gram84_run0Rows.map Grid.ofRows
private theorem box12132_14_gram84_run0_eq : (box12132_14_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321)) = box12132_14_gram84_run0 := by decide +kernel

private theorem box12132_14_gram84_run : box12132_14_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321) = box12132_14_gram84_run0 :=
  box12132_14_gram84_run0_eq

def box12132_14_gram84 : Tree 12 := .close 3 0x53a775315321
private theorem box12132_14_gram84_checked : box12132_14_gram84.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram84_run (by decide +kernel)

def box12132_14_gram82 : Tree 12 := .split 0 0x0 1 5 (157619995067694) box12132_14_gram83 box12132_14_gram84
private theorem box12132_14_gram82_checked : box12132_14_gram82.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram82_run box12132_14_gram82_left_eq box12132_14_gram82_right_eq box12132_14_gram83_checked box12132_14_gram84_checked

def box12132_14_gram80 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12132_14_gram81 box12132_14_gram82
private theorem box12132_14_gram80_checked : box12132_14_gram80.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram80_run box12132_14_gram80_left_eq box12132_14_gram80_right_eq box12132_14_gram81_checked box12132_14_gram82_checked

private def box12132_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3))).map Grid.toRows)
private def box12132_14_gram85_run0 : Option (Grid 12) := box12132_14_gram85_run0Rows.map Grid.ofRows
private theorem box12132_14_gram85_run0_eq : (box12132_14_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3)) = box12132_14_gram85_run0 := by decide +kernel

private theorem box12132_14_gram85_run : box12132_14_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3) = box12132_14_gram85_run0 :=
  box12132_14_gram85_run0_eq

def box12132_14_gram85 : Tree 12 := .close 6 0xa1b9ba94b49393a191a4b1a3
private theorem box12132_14_gram85_checked : box12132_14_gram85.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram85_run (by decide +kernel)

def box12132_14_gram79 : Tree 12 := .split 0 0x0 1 10 (80521165599633) box12132_14_gram80 box12132_14_gram85
private theorem box12132_14_gram79_checked : box12132_14_gram79.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram79_run box12132_14_gram79_left_eq box12132_14_gram79_right_eq box12132_14_gram80_checked box12132_14_gram85_checked

private theorem box12132_14_gram86_run : box12132_14_gram78_right.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram78_right :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram78_right

private def box12132_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_right 0 0 1 10 (92434833152021) false).map Grid.toRows)
private def box12132_14_gram86_left : Option (Grid 12) := box12132_14_gram86_leftRows.map Grid.ofRows
private theorem box12132_14_gram86_left_eq : splitChild? row12132Orientation.signs box12132_14_gram78_right 0 0 1 10 (92434833152021) false = box12132_14_gram86_left := by decide +kernel

private def box12132_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram78_right 0 0 1 10 (92434833152021) true).map Grid.toRows)
private def box12132_14_gram86_right : Option (Grid 12) := box12132_14_gram86_rightRows.map Grid.ofRows
private theorem box12132_14_gram86_right_eq : splitChild? row12132Orientation.signs box12132_14_gram78_right 0 0 1 10 (92434833152021) true = box12132_14_gram86_right := by decide +kernel

private theorem box12132_14_gram87_run : box12132_14_gram86_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram86_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram86_left

private def box12132_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram86_left 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12132_14_gram87_left : Option (Grid 12) := box12132_14_gram87_leftRows.map Grid.ofRows
private theorem box12132_14_gram87_left_eq : splitChild? row12132Orientation.signs box12132_14_gram86_left 0 0 3 10 (-73916127129659) false = box12132_14_gram87_left := by decide +kernel

private def box12132_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram86_left 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12132_14_gram87_right : Option (Grid 12) := box12132_14_gram87_rightRows.map Grid.ofRows
private theorem box12132_14_gram87_right_eq : splitChild? row12132Orientation.signs box12132_14_gram86_left 0 0 3 10 (-73916127129659) true = box12132_14_gram87_right := by decide +kernel

private theorem box12132_14_gram88_run : box12132_14_gram87_left.bind (run row12132Orientation.signs 0 0x0) = box12132_14_gram87_left :=
  run_from_zero row12132Orientation.signs 0 box12132_14_gram87_left

private def box12132_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram87_left 0 0 1 5 (157619995067694) false).map Grid.toRows)
private def box12132_14_gram88_left : Option (Grid 12) := box12132_14_gram88_leftRows.map Grid.ofRows
private theorem box12132_14_gram88_left_eq : splitChild? row12132Orientation.signs box12132_14_gram87_left 0 0 1 5 (157619995067694) false = box12132_14_gram88_left := by decide +kernel

private def box12132_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_14_gram87_left 0 0 1 5 (157619995067694) true).map Grid.toRows)
private def box12132_14_gram88_right : Option (Grid 12) := box12132_14_gram88_rightRows.map Grid.ofRows
private theorem box12132_14_gram88_right_eq : splitChild? row12132Orientation.signs box12132_14_gram87_left 0 0 1 5 (157619995067694) true = box12132_14_gram88_right := by decide +kernel

private def box12132_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram88_left.bind (run row12132Orientation.signs 32 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032a8917591a321932153212130321093a781a591a4a253a15293a192a197512130321091a475a3a253a152a321532121303210a25353212130321092a521a5a251))).map Grid.toRows)
private def box12132_14_gram89_run0 : Option (Grid 12) := box12132_14_gram89_run0Rows.map Grid.ofRows
private theorem box12132_14_gram89_run0_eq : (box12132_14_gram88_left.bind (run row12132Orientation.signs 32 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032a8917591a321932153212130321093a781a591a4a253a15293a192a197512130321091a475a3a253a152a321532121303210a25353212130321092a521a5a251)) = box12132_14_gram89_run0 := by decide +kernel

private def box12132_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram89_run0.bind (run row12132Orientation.signs 26 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032))).map Grid.toRows)
private def box12132_14_gram89_run32 : Option (Grid 12) := box12132_14_gram89_run32Rows.map Grid.ofRows
private theorem box12132_14_gram89_run32_eq : (box12132_14_gram89_run0.bind (run row12132Orientation.signs 26 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032)) = box12132_14_gram89_run32 := by decide +kernel

private theorem box12132_14_gram89_run : box12132_14_gram88_left.bind (run row12132Orientation.signs 58 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032a8917591a321932153212130321093a781a591a4a253a15293a192a197512130321091a475a3a253a152a321532121303210a25353212130321092a521a5a251) = box12132_14_gram89_run32 :=
  run_from_eq row12132Orientation.signs 32 26 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032a8917591a321932153212130321093a781a591a4a253a15293a192a197512130321091a475a3a253a152a321532121303210a25353212130321092a521a5a251 box12132_14_gram89_run0_eq (box12132_14_gram89_run32_eq)

def box12132_14_gram89 : Tree 12 := .close 58 0x32969276638597a29632653272a186919681867165718731923193216321612093a781a591a492a398539753a253a15261326032a8917591a321932153212130321093a781a591a4a253a15293a192a197512130321091a475a3a253a152a321532121303210a25353212130321092a521a5a251
private theorem box12132_14_gram89_checked : box12132_14_gram89.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box12132_14_gram89_run (by decide +kernel)

private def box12132_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram88_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_14_gram90_run0 : Option (Grid 12) := box12132_14_gram90_run0Rows.map Grid.ofRows
private theorem box12132_14_gram90_run0_eq : (box12132_14_gram88_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_14_gram90_run0 := by decide +kernel

private theorem box12132_14_gram90_run : box12132_14_gram88_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_14_gram90_run0 :=
  box12132_14_gram90_run0_eq

def box12132_14_gram90 : Tree 12 := .close 2 0x31202153
private theorem box12132_14_gram90_checked : box12132_14_gram90.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram90_run (by decide +kernel)

def box12132_14_gram88 : Tree 12 := .split 0 0x0 1 5 (157619995067694) box12132_14_gram89 box12132_14_gram90
private theorem box12132_14_gram88_checked : box12132_14_gram88.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram88_run box12132_14_gram88_left_eq box12132_14_gram88_right_eq box12132_14_gram89_checked box12132_14_gram90_checked

private def box12132_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231))).map Grid.toRows)
private def box12132_14_gram91_run0 : Option (Grid 12) := box12132_14_gram91_run0Rows.map Grid.ofRows
private theorem box12132_14_gram91_run0_eq : (box12132_14_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231)) = box12132_14_gram91_run0 := by decide +kernel

private theorem box12132_14_gram91_run : box12132_14_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231) = box12132_14_gram91_run0 :=
  box12132_14_gram91_run0_eq

def box12132_14_gram91 : Tree 12 := .close 4 0x21a5a273a152a231
private theorem box12132_14_gram91_checked : box12132_14_gram91.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram91_run (by decide +kernel)

def box12132_14_gram87 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12132_14_gram88 box12132_14_gram91
private theorem box12132_14_gram87_checked : box12132_14_gram87.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box12132_14_gram87_run box12132_14_gram87_left_eq box12132_14_gram87_right_eq box12132_14_gram88_checked box12132_14_gram91_checked

private def box12132_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram86_right.bind (run row12132Orientation.signs 32 0x9176618397a296a2639297a192a18691a29198319231932121306120321093a781a521a591a4a19496b36132603297a192a1932121309210321021a591a4a194513293a192a1908190312130321081a521a591a4a19493a191a4))).map Grid.toRows)
private def box12132_14_gram92_run0 : Option (Grid 12) := box12132_14_gram92_run0Rows.map Grid.ofRows
private theorem box12132_14_gram92_run0_eq : (box12132_14_gram86_right.bind (run row12132Orientation.signs 32 0x9176618397a296a2639297a192a18691a29198319231932121306120321093a781a521a591a4a19496b36132603297a192a1932121309210321021a591a4a194513293a192a1908190312130321081a521a591a4a19493a191a4)) = box12132_14_gram92_run0 := by decide +kernel

private def box12132_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_14_gram92_run0.bind (run row12132Orientation.signs 13 0x9176618397a296a2639297a192a18691a2919831923193212130))).map Grid.toRows)
private def box12132_14_gram92_run32 : Option (Grid 12) := box12132_14_gram92_run32Rows.map Grid.ofRows
private theorem box12132_14_gram92_run32_eq : (box12132_14_gram92_run0.bind (run row12132Orientation.signs 13 0x9176618397a296a2639297a192a18691a2919831923193212130)) = box12132_14_gram92_run32 := by decide +kernel

private theorem box12132_14_gram92_run : box12132_14_gram86_right.bind (run row12132Orientation.signs 45 0x9176618397a296a2639297a192a18691a29198319231932121306120321093a781a521a591a4a19496b36132603297a192a1932121309210321021a591a4a194513293a192a1908190312130321081a521a591a4a19493a191a4) = box12132_14_gram92_run32 :=
  run_from_eq row12132Orientation.signs 32 13 0x9176618397a296a2639297a192a18691a29198319231932121306120321093a781a521a591a4a19496b36132603297a192a1932121309210321021a591a4a194513293a192a1908190312130321081a521a591a4a19493a191a4 box12132_14_gram92_run0_eq (box12132_14_gram92_run32_eq)

def box12132_14_gram92 : Tree 12 := .close 45 0x9176618397a296a2639297a192a18691a29198319231932121306120321093a781a521a591a4a19496b36132603297a192a1932121309210321021a591a4a194513293a192a1908190312130321081a521a591a4a19493a191a4
private theorem box12132_14_gram92_checked : box12132_14_gram92.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box12132_14_gram92_run (by decide +kernel)

def box12132_14_gram86 : Tree 12 := .split 0 0x0 1 10 (92434833152021) box12132_14_gram87 box12132_14_gram92
private theorem box12132_14_gram86_checked : box12132_14_gram86.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram86_run box12132_14_gram86_left_eq box12132_14_gram86_right_eq box12132_14_gram87_checked box12132_14_gram92_checked

def box12132_14_gram78 : Tree 12 := .split 10 0x5132213032102130321021303210213032102153 3 10 (-119053892000608) box12132_14_gram79 box12132_14_gram86
private theorem box12132_14_gram78_checked : box12132_14_gram78.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram78_run box12132_14_gram78_left_eq box12132_14_gram78_right_eq box12132_14_gram79_checked box12132_14_gram86_checked

def box12132_14_gram40 : Tree 12 := .split 0 0x0 1 5 (116405273691435) box12132_14_gram41 box12132_14_gram78
private theorem box12132_14_gram40_checked : box12132_14_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_14_gram40_run box12132_14_gram40_left_eq box12132_14_gram40_right_eq box12132_14_gram41_checked box12132_14_gram78_checked

def box12132_14_gram0 : Tree 12 := .split 11 0xa1942130321091a4a194213091a4a194a89591a451a4 1 5 (23481125640364) box12132_14_gram1 box12132_14_gram40
private theorem box12132_14_gram0_checked : box12132_14_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_14_start = true :=
  Tree.checkToFrom_split_eq box12132_14_gram0_run box12132_14_gram0_left_eq box12132_14_gram0_right_eq box12132_14_gram1_checked box12132_14_gram40_checked

def box12132_14 : CoherenceTree 12 := .box box12132_14_gram0

theorem box12132_14_checked : box12132_14.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12132_14_gram0)
    box12132_14_start_eq box12132_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
