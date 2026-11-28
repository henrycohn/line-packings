module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12132_15_start : Option (Grid 12) := box12132_15_startRows.map Grid.ofRows
private theorem box12132_15_start_eq : (some (angleStart row12132Pattern row12132Cuts (209329421742506, 209698857649439))) = box12132_15_start := by decide +kernel

private def box12132_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_start.bind (run row12132Orientation.signs 7 0x2130321021303210a89551a4a194))).map Grid.toRows)
private def box12132_15_gram0_run0 : Option (Grid 12) := box12132_15_gram0_run0Rows.map Grid.ofRows
private theorem box12132_15_gram0_run0_eq : (box12132_15_start.bind (run row12132Orientation.signs 7 0x2130321021303210a89551a4a194)) = box12132_15_gram0_run0 := by decide +kernel

private theorem box12132_15_gram0_run : box12132_15_start.bind (run row12132Orientation.signs 7 0x2130321021303210a89551a4a194) = box12132_15_gram0_run0 :=
  box12132_15_gram0_run0_eq

private def box12132_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_run0 0 0 1 5 (24291770887601) false).map Grid.toRows)
private def box12132_15_gram0_left : Option (Grid 12) := box12132_15_gram0_leftRows.map Grid.ofRows
private theorem box12132_15_gram0_left_eq : splitChild? row12132Orientation.signs box12132_15_gram0_run0 0 0 1 5 (24291770887601) false = box12132_15_gram0_left := by decide +kernel

private def box12132_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_run0 0 0 1 5 (24291770887601) true).map Grid.toRows)
private def box12132_15_gram0_right : Option (Grid 12) := box12132_15_gram0_rightRows.map Grid.ofRows
private theorem box12132_15_gram0_right_eq : splitChild? row12132Orientation.signs box12132_15_gram0_run0 0 0 1 5 (24291770887601) true = box12132_15_gram0_right := by decide +kernel

private theorem box12132_15_gram1_run : box12132_15_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram0_left

private def box12132_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_left 0 0 1 5 (-68411772493318) false).map Grid.toRows)
private def box12132_15_gram1_left : Option (Grid 12) := box12132_15_gram1_leftRows.map Grid.ofRows
private theorem box12132_15_gram1_left_eq : splitChild? row12132Orientation.signs box12132_15_gram0_left 0 0 1 5 (-68411772493318) false = box12132_15_gram1_left := by decide +kernel

private def box12132_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_left 0 0 1 5 (-68411772493318) true).map Grid.toRows)
private def box12132_15_gram1_right : Option (Grid 12) := box12132_15_gram1_rightRows.map Grid.ofRows
private theorem box12132_15_gram1_right_eq : splitChild? row12132Orientation.signs box12132_15_gram0_left 0 0 1 5 (-68411772493318) true = box12132_15_gram1_right := by decide +kernel

private def box12132_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram1_left.bind (run row12132Orientation.signs 4 0x4031a251a0514051))).map Grid.toRows)
private def box12132_15_gram2_run0 : Option (Grid 12) := box12132_15_gram2_run0Rows.map Grid.ofRows
private theorem box12132_15_gram2_run0_eq : (box12132_15_gram1_left.bind (run row12132Orientation.signs 4 0x4031a251a0514051)) = box12132_15_gram2_run0 := by decide +kernel

private theorem box12132_15_gram2_run : box12132_15_gram1_left.bind (run row12132Orientation.signs 4 0x4031a251a0514051) = box12132_15_gram2_run0 :=
  box12132_15_gram2_run0_eq

private def box12132_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram2_run0 0 0 3 10 (-119787614801521) false).map Grid.toRows)
private def box12132_15_gram2_left : Option (Grid 12) := box12132_15_gram2_leftRows.map Grid.ofRows
private theorem box12132_15_gram2_left_eq : splitChild? row12132Orientation.signs box12132_15_gram2_run0 0 0 3 10 (-119787614801521) false = box12132_15_gram2_left := by decide +kernel

private def box12132_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram2_run0 0 0 3 10 (-119787614801521) true).map Grid.toRows)
private def box12132_15_gram2_right : Option (Grid 12) := box12132_15_gram2_rightRows.map Grid.ofRows
private theorem box12132_15_gram2_right_eq : splitChild? row12132Orientation.signs box12132_15_gram2_run0 0 0 3 10 (-119787614801521) true = box12132_15_gram2_right := by decide +kernel

private def box12132_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box12132_15_gram3_run0 : Option (Grid 12) := box12132_15_gram3_run0Rows.map Grid.ofRows
private theorem box12132_15_gram3_run0_eq : (box12132_15_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310)) = box12132_15_gram3_run0 := by decide +kernel

private theorem box12132_15_gram3_run : box12132_15_gram2_left.bind (run row12132Orientation.signs 4 0x4031431040314310) = box12132_15_gram3_run0 :=
  box12132_15_gram3_run0_eq

private def box12132_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram3_run0 0 0 1 5 (-114763544183777) false).map Grid.toRows)
private def box12132_15_gram3_left : Option (Grid 12) := box12132_15_gram3_leftRows.map Grid.ofRows
private theorem box12132_15_gram3_left_eq : splitChild? row12132Orientation.signs box12132_15_gram3_run0 0 0 1 5 (-114763544183777) false = box12132_15_gram3_left := by decide +kernel

private def box12132_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram3_run0 0 0 1 5 (-114763544183777) true).map Grid.toRows)
private def box12132_15_gram3_right : Option (Grid 12) := box12132_15_gram3_rightRows.map Grid.ofRows
private theorem box12132_15_gram3_right_eq : splitChild? row12132Orientation.signs box12132_15_gram3_run0 0 0 1 5 (-114763544183777) true = box12132_15_gram3_right := by decide +kernel

private def box12132_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram3_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_15_gram4_run0 : Option (Grid 12) := box12132_15_gram4_run0Rows.map Grid.ofRows
private theorem box12132_15_gram4_run0_eq : (box12132_15_gram3_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_15_gram4_run0 := by decide +kernel

private theorem box12132_15_gram4_run : box12132_15_gram3_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_15_gram4_run0 :=
  box12132_15_gram4_run0_eq

def box12132_15_gram4 : Tree 12 := .close 1 0x5041
private theorem box12132_15_gram4_checked : box12132_15_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram4_run (by decide +kernel)

private def box12132_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram3_right.bind (run row12132Orientation.signs 6 0x504140314310403143104051))).map Grid.toRows)
private def box12132_15_gram5_run0 : Option (Grid 12) := box12132_15_gram5_run0Rows.map Grid.ofRows
private theorem box12132_15_gram5_run0_eq : (box12132_15_gram3_right.bind (run row12132Orientation.signs 6 0x504140314310403143104051)) = box12132_15_gram5_run0 := by decide +kernel

private theorem box12132_15_gram5_run : box12132_15_gram3_right.bind (run row12132Orientation.signs 6 0x504140314310403143104051) = box12132_15_gram5_run0 :=
  box12132_15_gram5_run0_eq

private def box12132_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram5_run0 0 0 1 10 (71423117613881) false).map Grid.toRows)
private def box12132_15_gram5_left : Option (Grid 12) := box12132_15_gram5_leftRows.map Grid.ofRows
private theorem box12132_15_gram5_left_eq : splitChild? row12132Orientation.signs box12132_15_gram5_run0 0 0 1 10 (71423117613881) false = box12132_15_gram5_left := by decide +kernel

private def box12132_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram5_run0 0 0 1 10 (71423117613881) true).map Grid.toRows)
private def box12132_15_gram5_right : Option (Grid 12) := box12132_15_gram5_rightRows.map Grid.ofRows
private theorem box12132_15_gram5_right_eq : splitChild? row12132Orientation.signs box12132_15_gram5_run0 0 0 1 10 (71423117613881) true = box12132_15_gram5_right := by decide +kernel

private def box12132_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram5_left.bind (run row12132Orientation.signs 13 0x91a791a4a19471a991a791a4a194974191a7975175a491a45410))).map Grid.toRows)
private def box12132_15_gram6_run0 : Option (Grid 12) := box12132_15_gram6_run0Rows.map Grid.ofRows
private theorem box12132_15_gram6_run0_eq : (box12132_15_gram5_left.bind (run row12132Orientation.signs 13 0x91a791a4a19471a991a791a4a194974191a7975175a491a45410)) = box12132_15_gram6_run0 := by decide +kernel

private theorem box12132_15_gram6_run : box12132_15_gram5_left.bind (run row12132Orientation.signs 13 0x91a791a4a19471a991a791a4a194974191a7975175a491a45410) = box12132_15_gram6_run0 :=
  box12132_15_gram6_run0_eq

def box12132_15_gram6 : Tree 12 := .close 13 0x91a791a4a19471a991a791a4a194974191a7975175a491a45410
private theorem box12132_15_gram6_checked : box12132_15_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram6_run (by decide +kernel)

private def box12132_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram5_right.bind (run row12132Orientation.signs 2 0x503253a1))).map Grid.toRows)
private def box12132_15_gram7_run0 : Option (Grid 12) := box12132_15_gram7_run0Rows.map Grid.ofRows
private theorem box12132_15_gram7_run0_eq : (box12132_15_gram5_right.bind (run row12132Orientation.signs 2 0x503253a1)) = box12132_15_gram7_run0 := by decide +kernel

private theorem box12132_15_gram7_run : box12132_15_gram5_right.bind (run row12132Orientation.signs 2 0x503253a1) = box12132_15_gram7_run0 :=
  box12132_15_gram7_run0_eq

def box12132_15_gram7 : Tree 12 := .close 2 0x503253a1
private theorem box12132_15_gram7_checked : box12132_15_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram7_run (by decide +kernel)

def box12132_15_gram5 : Tree 12 := .split 6 0x504140314310403143104051 1 10 (71423117613881) box12132_15_gram6 box12132_15_gram7
private theorem box12132_15_gram5_checked : box12132_15_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram5_run box12132_15_gram5_left_eq box12132_15_gram5_right_eq box12132_15_gram6_checked box12132_15_gram7_checked

def box12132_15_gram3 : Tree 12 := .split 4 0x4031431040314310 1 5 (-114763544183777) box12132_15_gram4 box12132_15_gram5
private theorem box12132_15_gram3_checked : box12132_15_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram3_run box12132_15_gram3_left_eq box12132_15_gram3_right_eq box12132_15_gram4_checked box12132_15_gram5_checked

private def box12132_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram2_right.bind (run row12132Orientation.signs 11 0x90a4a04140314310a154403154104310504140314310))).map Grid.toRows)
private def box12132_15_gram8_run0 : Option (Grid 12) := box12132_15_gram8_run0Rows.map Grid.ofRows
private theorem box12132_15_gram8_run0_eq : (box12132_15_gram2_right.bind (run row12132Orientation.signs 11 0x90a4a04140314310a154403154104310504140314310)) = box12132_15_gram8_run0 := by decide +kernel

private theorem box12132_15_gram8_run : box12132_15_gram2_right.bind (run row12132Orientation.signs 11 0x90a4a04140314310a154403154104310504140314310) = box12132_15_gram8_run0 :=
  box12132_15_gram8_run0_eq

private def box12132_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram8_run0 0 0 1 5 (-114763544183777) false).map Grid.toRows)
private def box12132_15_gram8_left : Option (Grid 12) := box12132_15_gram8_leftRows.map Grid.ofRows
private theorem box12132_15_gram8_left_eq : splitChild? row12132Orientation.signs box12132_15_gram8_run0 0 0 1 5 (-114763544183777) false = box12132_15_gram8_left := by decide +kernel

private def box12132_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram8_run0 0 0 1 5 (-114763544183777) true).map Grid.toRows)
private def box12132_15_gram8_right : Option (Grid 12) := box12132_15_gram8_rightRows.map Grid.ofRows
private theorem box12132_15_gram8_right_eq : splitChild? row12132Orientation.signs box12132_15_gram8_run0 0 0 1 5 (-114763544183777) true = box12132_15_gram8_right := by decide +kernel

private def box12132_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram8_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_15_gram9_run0 : Option (Grid 12) := box12132_15_gram9_run0Rows.map Grid.ofRows
private theorem box12132_15_gram9_run0_eq : (box12132_15_gram8_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_15_gram9_run0 := by decide +kernel

private theorem box12132_15_gram9_run : box12132_15_gram8_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_15_gram9_run0 :=
  box12132_15_gram9_run0_eq

def box12132_15_gram9 : Tree 12 := .close 1 0x5041
private theorem box12132_15_gram9_checked : box12132_15_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram9_run (by decide +kernel)

private def box12132_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram8_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051))).map Grid.toRows)
private def box12132_15_gram10_run0 : Option (Grid 12) := box12132_15_gram10_run0Rows.map Grid.ofRows
private theorem box12132_15_gram10_run0_eq : (box12132_15_gram8_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051)) = box12132_15_gram10_run0 := by decide +kernel

private theorem box12132_15_gram10_run : box12132_15_gram8_right.bind (run row12132Orientation.signs 11 0x403121504310504140314310403143104251a0514051) = box12132_15_gram10_run0 :=
  box12132_15_gram10_run0_eq

private def box12132_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram10_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram10_left : Option (Grid 12) := box12132_15_gram10_leftRows.map Grid.ofRows
private theorem box12132_15_gram10_left_eq : splitChild? row12132Orientation.signs box12132_15_gram10_run0 0 0 3 10 (-74831993377562) false = box12132_15_gram10_left := by decide +kernel

private def box12132_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram10_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram10_right : Option (Grid 12) := box12132_15_gram10_rightRows.map Grid.ofRows
private theorem box12132_15_gram10_right_eq : splitChild? row12132Orientation.signs box12132_15_gram10_run0 0 0 3 10 (-74831993377562) true = box12132_15_gram10_right := by decide +kernel

private def box12132_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram10_left.bind (run row12132Orientation.signs 25 0xa09393a0a09393a093a797549054a09393a0541093a775a49754a154a0935041403193a054104310905440315410431093a7))).map Grid.toRows)
private def box12132_15_gram11_run0 : Option (Grid 12) := box12132_15_gram11_run0Rows.map Grid.ofRows
private theorem box12132_15_gram11_run0_eq : (box12132_15_gram10_left.bind (run row12132Orientation.signs 25 0xa09393a0a09393a093a797549054a09393a0541093a775a49754a154a0935041403193a054104310905440315410431093a7)) = box12132_15_gram11_run0 := by decide +kernel

private theorem box12132_15_gram11_run : box12132_15_gram10_left.bind (run row12132Orientation.signs 25 0xa09393a0a09393a093a797549054a09393a0541093a775a49754a154a0935041403193a054104310905440315410431093a7) = box12132_15_gram11_run0 :=
  box12132_15_gram11_run0_eq

private def box12132_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram11_run0 0 0 1 10 (71423085591336) false).map Grid.toRows)
private def box12132_15_gram11_left : Option (Grid 12) := box12132_15_gram11_leftRows.map Grid.ofRows
private theorem box12132_15_gram11_left_eq : splitChild? row12132Orientation.signs box12132_15_gram11_run0 0 0 1 10 (71423085591336) false = box12132_15_gram11_left := by decide +kernel

private def box12132_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram11_run0 0 0 1 10 (71423085591336) true).map Grid.toRows)
private def box12132_15_gram11_right : Option (Grid 12) := box12132_15_gram11_rightRows.map Grid.ofRows
private theorem box12132_15_gram11_right_eq : splitChild? row12132Orientation.signs box12132_15_gram11_run0 0 0 1 10 (71423085591336) true = box12132_15_gram11_right := by decide +kernel

private def box12132_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram11_left.bind (run row12132Orientation.signs 11 0x30a1a371a04171a991a791a4a194974191a7975191a4))).map Grid.toRows)
private def box12132_15_gram12_run0 : Option (Grid 12) := box12132_15_gram12_run0Rows.map Grid.ofRows
private theorem box12132_15_gram12_run0_eq : (box12132_15_gram11_left.bind (run row12132Orientation.signs 11 0x30a1a371a04171a991a791a4a194974191a7975191a4)) = box12132_15_gram12_run0 := by decide +kernel

private theorem box12132_15_gram12_run : box12132_15_gram11_left.bind (run row12132Orientation.signs 11 0x30a1a371a04171a991a791a4a194974191a7975191a4) = box12132_15_gram12_run0 :=
  box12132_15_gram12_run0_eq

def box12132_15_gram12 : Tree 12 := .close 11 0x30a1a371a04171a991a791a4a194974191a7975191a4
private theorem box12132_15_gram12_checked : box12132_15_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram12_run (by decide +kernel)

private def box12132_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram11_right.bind (run row12132Orientation.signs 6 0x9130931091a490a490a3a051))).map Grid.toRows)
private def box12132_15_gram13_run0 : Option (Grid 12) := box12132_15_gram13_run0Rows.map Grid.ofRows
private theorem box12132_15_gram13_run0_eq : (box12132_15_gram11_right.bind (run row12132Orientation.signs 6 0x9130931091a490a490a3a051)) = box12132_15_gram13_run0 := by decide +kernel

private theorem box12132_15_gram13_run : box12132_15_gram11_right.bind (run row12132Orientation.signs 6 0x9130931091a490a490a3a051) = box12132_15_gram13_run0 :=
  box12132_15_gram13_run0_eq

def box12132_15_gram13 : Tree 12 := .close 6 0x9130931091a490a490a3a051
private theorem box12132_15_gram13_checked : box12132_15_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram13_run (by decide +kernel)

def box12132_15_gram11 : Tree 12 := .split 25 0xa09393a0a09393a093a797549054a09393a0541093a775a49754a154a0935041403193a054104310905440315410431093a7 1 10 (71423085591336) box12132_15_gram12 box12132_15_gram13
private theorem box12132_15_gram11_checked : box12132_15_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram11_run box12132_15_gram11_left_eq box12132_15_gram11_right_eq box12132_15_gram12_checked box12132_15_gram13_checked

private def box12132_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram10_right.bind (run row12132Orientation.signs 32 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a2434271403121503240431072a3a243427150414031431072a372434031324043104210))).map Grid.toRows)
private def box12132_15_gram14_run0 : Option (Grid 12) := box12132_15_gram14_run0Rows.map Grid.ofRows
private theorem box12132_15_gram14_run0_eq : (box12132_15_gram10_right.bind (run row12132Orientation.signs 32 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a2434271403121503240431072a3a243427150414031431072a372434031324043104210)) = box12132_15_gram14_run0 := by decide +kernel

private def box12132_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram14_run0.bind (run row12132Orientation.signs 1 0x7421))).map Grid.toRows)
private def box12132_15_gram14_run32 : Option (Grid 12) := box12132_15_gram14_run32Rows.map Grid.ofRows
private theorem box12132_15_gram14_run32_eq : (box12132_15_gram14_run0.bind (run row12132Orientation.signs 1 0x7421)) = box12132_15_gram14_run32 := by decide +kernel

private theorem box12132_15_gram14_run : box12132_15_gram10_right.bind (run row12132Orientation.signs 33 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a2434271403121503240431072a3a243427150414031431072a372434031324043104210) = box12132_15_gram14_run32 :=
  run_from_eq row12132Orientation.signs 32 1 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a2434271403121503240431072a3a243427150414031431072a372434031324043104210 box12132_15_gram14_run0_eq (box12132_15_gram14_run32_eq)

def box12132_15_gram14 : Tree 12 := .close 33 0x7421213042103274217472a342a3a273a2437243427132404310421072a3a2434271403121503240431072a3a243427150414031431072a372434031324043104210
private theorem box12132_15_gram14_checked : box12132_15_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram14_run (by decide +kernel)

def box12132_15_gram10 : Tree 12 := .split 11 0x403121504310504140314310403143104251a0514051 3 10 (-74831993377562) box12132_15_gram11 box12132_15_gram14
private theorem box12132_15_gram10_checked : box12132_15_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram10_run box12132_15_gram10_left_eq box12132_15_gram10_right_eq box12132_15_gram11_checked box12132_15_gram14_checked

def box12132_15_gram8 : Tree 12 := .split 11 0x90a4a04140314310a154403154104310504140314310 1 5 (-114763544183777) box12132_15_gram9 box12132_15_gram10
private theorem box12132_15_gram8_checked : box12132_15_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram8_run box12132_15_gram8_left_eq box12132_15_gram8_right_eq box12132_15_gram9_checked box12132_15_gram10_checked

def box12132_15_gram2 : Tree 12 := .split 4 0x4031a251a0514051 3 10 (-119787614801521) box12132_15_gram3 box12132_15_gram8
private theorem box12132_15_gram2_checked : box12132_15_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram2_run box12132_15_gram2_left_eq box12132_15_gram2_right_eq box12132_15_gram3_checked box12132_15_gram8_checked

private theorem box12132_15_gram15_run : box12132_15_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram1_right

private def box12132_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram1_right 0 0 3 10 (-119787614801521) false).map Grid.toRows)
private def box12132_15_gram15_left : Option (Grid 12) := box12132_15_gram15_leftRows.map Grid.ofRows
private theorem box12132_15_gram15_left_eq : splitChild? row12132Orientation.signs box12132_15_gram1_right 0 0 3 10 (-119787614801521) false = box12132_15_gram15_left := by decide +kernel

private def box12132_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram1_right 0 0 3 10 (-119787614801521) true).map Grid.toRows)
private def box12132_15_gram15_right : Option (Grid 12) := box12132_15_gram15_rightRows.map Grid.ofRows
private theorem box12132_15_gram15_right_eq : splitChild? row12132Orientation.signs box12132_15_gram1_right 0 0 3 10 (-119787614801521) true = box12132_15_gram15_right := by decide +kernel

private def box12132_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram15_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_15_gram16_run0 : Option (Grid 12) := box12132_15_gram16_run0Rows.map Grid.ofRows
private theorem box12132_15_gram16_run0_eq : (box12132_15_gram15_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_15_gram16_run0 := by decide +kernel

private theorem box12132_15_gram16_run : box12132_15_gram15_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_15_gram16_run0 :=
  box12132_15_gram16_run0_eq

private def box12132_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram16_run0 0 0 1 10 (80381435670207) false).map Grid.toRows)
private def box12132_15_gram16_left : Option (Grid 12) := box12132_15_gram16_leftRows.map Grid.ofRows
private theorem box12132_15_gram16_left_eq : splitChild? row12132Orientation.signs box12132_15_gram16_run0 0 0 1 10 (80381435670207) false = box12132_15_gram16_left := by decide +kernel

private def box12132_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram16_run0 0 0 1 10 (80381435670207) true).map Grid.toRows)
private def box12132_15_gram16_right : Option (Grid 12) := box12132_15_gram16_rightRows.map Grid.ofRows
private theorem box12132_15_gram16_right_eq : splitChild? row12132Orientation.signs box12132_15_gram16_run0 0 0 1 10 (80381435670207) true = box12132_15_gram16_right := by decide +kernel

private def box12132_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram16_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_15_gram17_run0 : Option (Grid 12) := box12132_15_gram17_run0Rows.map Grid.ofRows
private theorem box12132_15_gram17_run0_eq : (box12132_15_gram16_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_15_gram17_run0 := by decide +kernel

private theorem box12132_15_gram17_run : box12132_15_gram16_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_15_gram17_run0 :=
  box12132_15_gram17_run0_eq

private def box12132_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram17_run0 0 0 1 5 (-22060000802859) false).map Grid.toRows)
private def box12132_15_gram17_left : Option (Grid 12) := box12132_15_gram17_leftRows.map Grid.ofRows
private theorem box12132_15_gram17_left_eq : splitChild? row12132Orientation.signs box12132_15_gram17_run0 0 0 1 5 (-22060000802859) false = box12132_15_gram17_left := by decide +kernel

private def box12132_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram17_run0 0 0 1 5 (-22060000802859) true).map Grid.toRows)
private def box12132_15_gram17_right : Option (Grid 12) := box12132_15_gram17_rightRows.map Grid.ofRows
private theorem box12132_15_gram17_right_eq : splitChild? row12132Orientation.signs box12132_15_gram17_run0 0 0 1 5 (-22060000802859) true = box12132_15_gram17_right := by decide +kernel

private def box12132_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram17_left.bind (run row12132Orientation.signs 10 0x71a991a791a4a19491a791a4a19491a7975175a1))).map Grid.toRows)
private def box12132_15_gram18_run0 : Option (Grid 12) := box12132_15_gram18_run0Rows.map Grid.ofRows
private theorem box12132_15_gram18_run0_eq : (box12132_15_gram17_left.bind (run row12132Orientation.signs 10 0x71a991a791a4a19491a791a4a19491a7975175a1)) = box12132_15_gram18_run0 := by decide +kernel

private theorem box12132_15_gram18_run : box12132_15_gram17_left.bind (run row12132Orientation.signs 10 0x71a991a791a4a19491a791a4a19491a7975175a1) = box12132_15_gram18_run0 :=
  box12132_15_gram18_run0_eq

def box12132_15_gram18 : Tree 12 := .close 10 0x71a991a791a4a19491a791a4a19491a7975175a1
private theorem box12132_15_gram18_checked : box12132_15_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram18_run (by decide +kernel)

private def box12132_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram17_right.bind (run row12132Orientation.signs 9 0x71a991a791a4a19491a791a4a19491a79751))).map Grid.toRows)
private def box12132_15_gram19_run0 : Option (Grid 12) := box12132_15_gram19_run0Rows.map Grid.ofRows
private theorem box12132_15_gram19_run0_eq : (box12132_15_gram17_right.bind (run row12132Orientation.signs 9 0x71a991a791a4a19491a791a4a19491a79751)) = box12132_15_gram19_run0 := by decide +kernel

private theorem box12132_15_gram19_run : box12132_15_gram17_right.bind (run row12132Orientation.signs 9 0x71a991a791a4a19491a791a4a19491a79751) = box12132_15_gram19_run0 :=
  box12132_15_gram19_run0_eq

def box12132_15_gram19 : Tree 12 := .close 9 0x71a991a791a4a19491a791a4a19491a79751
private theorem box12132_15_gram19_checked : box12132_15_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram19_run (by decide +kernel)

def box12132_15_gram17 : Tree 12 := .split 1 0x91a4 1 5 (-22060000802859) box12132_15_gram18 box12132_15_gram19
private theorem box12132_15_gram17_checked : box12132_15_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram17_run box12132_15_gram17_left_eq box12132_15_gram17_right_eq box12132_15_gram18_checked box12132_15_gram19_checked

private def box12132_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram16_right.bind (run row12132Orientation.signs 11 0x53a7a39797a393a17591a391975193a791a451a4a371))).map Grid.toRows)
private def box12132_15_gram20_run0 : Option (Grid 12) := box12132_15_gram20_run0Rows.map Grid.ofRows
private theorem box12132_15_gram20_run0_eq : (box12132_15_gram16_right.bind (run row12132Orientation.signs 11 0x53a7a39797a393a17591a391975193a791a451a4a371)) = box12132_15_gram20_run0 := by decide +kernel

private theorem box12132_15_gram20_run : box12132_15_gram16_right.bind (run row12132Orientation.signs 11 0x53a7a39797a393a17591a391975193a791a451a4a371) = box12132_15_gram20_run0 :=
  box12132_15_gram20_run0_eq

def box12132_15_gram20 : Tree 12 := .close 11 0x53a7a39797a393a17591a391975193a791a451a4a371
private theorem box12132_15_gram20_checked : box12132_15_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram20_run (by decide +kernel)

def box12132_15_gram16 : Tree 12 := .split 3 0x975191a4a173 1 10 (80381435670207) box12132_15_gram17 box12132_15_gram20
private theorem box12132_15_gram16_checked : box12132_15_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram16_run box12132_15_gram16_left_eq box12132_15_gram16_right_eq box12132_15_gram17_checked box12132_15_gram20_checked

private theorem box12132_15_gram21_run : box12132_15_gram15_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram15_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram15_right

private def box12132_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram15_right 0 0 1 10 (92973432741043) false).map Grid.toRows)
private def box12132_15_gram21_left : Option (Grid 12) := box12132_15_gram21_leftRows.map Grid.ofRows
private theorem box12132_15_gram21_left_eq : splitChild? row12132Orientation.signs box12132_15_gram15_right 0 0 1 10 (92973432741043) false = box12132_15_gram21_left := by decide +kernel

private def box12132_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram15_right 0 0 1 10 (92973432741043) true).map Grid.toRows)
private def box12132_15_gram21_right : Option (Grid 12) := box12132_15_gram21_rightRows.map Grid.ofRows
private theorem box12132_15_gram21_right_eq : splitChild? row12132Orientation.signs box12132_15_gram15_right 0 0 1 10 (92973432741043) true = box12132_15_gram21_right := by decide +kernel

private def box12132_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram21_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_15_gram22_run0 : Option (Grid 12) := box12132_15_gram22_run0Rows.map Grid.ofRows
private theorem box12132_15_gram22_run0_eq : (box12132_15_gram21_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_15_gram22_run0 := by decide +kernel

private theorem box12132_15_gram22_run : box12132_15_gram21_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_15_gram22_run0 :=
  box12132_15_gram22_run0_eq

private def box12132_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram22_run0 0 0 1 5 (-22060000802859) false).map Grid.toRows)
private def box12132_15_gram22_left : Option (Grid 12) := box12132_15_gram22_leftRows.map Grid.ofRows
private theorem box12132_15_gram22_left_eq : splitChild? row12132Orientation.signs box12132_15_gram22_run0 0 0 1 5 (-22060000802859) false = box12132_15_gram22_left := by decide +kernel

private def box12132_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram22_run0 0 0 1 5 (-22060000802859) true).map Grid.toRows)
private def box12132_15_gram22_right : Option (Grid 12) := box12132_15_gram22_rightRows.map Grid.ofRows
private theorem box12132_15_gram22_right_eq : splitChild? row12132Orientation.signs box12132_15_gram22_run0 0 0 1 5 (-22060000802859) true = box12132_15_gram22_right := by decide +kernel

private def box12132_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram22_left.bind (run row12132Orientation.signs 3 0x975175a1a051))).map Grid.toRows)
private def box12132_15_gram23_run0 : Option (Grid 12) := box12132_15_gram23_run0Rows.map Grid.ofRows
private theorem box12132_15_gram23_run0_eq : (box12132_15_gram22_left.bind (run row12132Orientation.signs 3 0x975175a1a051)) = box12132_15_gram23_run0 := by decide +kernel

private theorem box12132_15_gram23_run : box12132_15_gram22_left.bind (run row12132Orientation.signs 3 0x975175a1a051) = box12132_15_gram23_run0 :=
  box12132_15_gram23_run0_eq

private def box12132_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram23_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram23_left : Option (Grid 12) := box12132_15_gram23_leftRows.map Grid.ofRows
private theorem box12132_15_gram23_left_eq : splitChild? row12132Orientation.signs box12132_15_gram23_run0 0 0 3 10 (-74831993377562) false = box12132_15_gram23_left := by decide +kernel

private def box12132_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram23_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram23_right : Option (Grid 12) := box12132_15_gram23_rightRows.map Grid.ofRows
private theorem box12132_15_gram23_right_eq : splitChild? row12132Orientation.signs box12132_15_gram23_run0 0 0 3 10 (-74831993377562) true = box12132_15_gram23_right := by decide +kernel

private def box12132_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram23_left.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_15_gram24_run0 : Option (Grid 12) := box12132_15_gram24_run0Rows.map Grid.ofRows
private theorem box12132_15_gram24_run0_eq : (box12132_15_gram23_left.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_15_gram24_run0 := by decide +kernel

private theorem box12132_15_gram24_run : box12132_15_gram23_left.bind (run row12132Orientation.signs 1 0x93a7) = box12132_15_gram24_run0 :=
  box12132_15_gram24_run0_eq

private def box12132_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram24_run0 0 0 1 10 (61424902347322) false).map Grid.toRows)
private def box12132_15_gram24_left : Option (Grid 12) := box12132_15_gram24_leftRows.map Grid.ofRows
private theorem box12132_15_gram24_left_eq : splitChild? row12132Orientation.signs box12132_15_gram24_run0 0 0 1 10 (61424902347322) false = box12132_15_gram24_left := by decide +kernel

private def box12132_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram24_run0 0 0 1 10 (61424902347322) true).map Grid.toRows)
private def box12132_15_gram24_right : Option (Grid 12) := box12132_15_gram24_rightRows.map Grid.ofRows
private theorem box12132_15_gram24_right_eq : splitChild? row12132Orientation.signs box12132_15_gram24_run0 0 0 1 10 (61424902347322) true = box12132_15_gram24_right := by decide +kernel

private def box12132_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram24_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1))).map Grid.toRows)
private def box12132_15_gram25_run0 : Option (Grid 12) := box12132_15_gram25_run0Rows.map Grid.ofRows
private theorem box12132_15_gram25_run0_eq : (box12132_15_gram24_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1)) = box12132_15_gram25_run0 := by decide +kernel

private theorem box12132_15_gram25_run : box12132_15_gram24_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1) = box12132_15_gram25_run0 :=
  box12132_15_gram25_run0_eq

def box12132_15_gram25 : Tree 12 := .close 6 0xa194a17371a991a791a497a1
private theorem box12132_15_gram25_checked : box12132_15_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram25_run (by decide +kernel)

private def box12132_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram24_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1))).map Grid.toRows)
private def box12132_15_gram26_run0 : Option (Grid 12) := box12132_15_gram26_run0Rows.map Grid.ofRows
private theorem box12132_15_gram26_run0_eq : (box12132_15_gram24_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1)) = box12132_15_gram26_run0 := by decide +kernel

private theorem box12132_15_gram26_run : box12132_15_gram24_right.bind (run row12132Orientation.signs 8 0x73527591539195719371975191a475a1) = box12132_15_gram26_run0 :=
  box12132_15_gram26_run0_eq

def box12132_15_gram26 : Tree 12 := .close 8 0x73527591539195719371975191a475a1
private theorem box12132_15_gram26_checked : box12132_15_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram26_run (by decide +kernel)

def box12132_15_gram24 : Tree 12 := .split 1 0x93a7 1 10 (61424902347322) box12132_15_gram25 box12132_15_gram26
private theorem box12132_15_gram24_checked : box12132_15_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram24_run box12132_15_gram24_left_eq box12132_15_gram24_right_eq box12132_15_gram25_checked box12132_15_gram26_checked

private def box12132_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram23_right.bind (run row12132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12132_15_gram27_run0 : Option (Grid 12) := box12132_15_gram27_run0Rows.map Grid.ofRows
private theorem box12132_15_gram27_run0_eq : (box12132_15_gram23_right.bind (run row12132Orientation.signs 1 0x4031)) = box12132_15_gram27_run0 := by decide +kernel

private theorem box12132_15_gram27_run : box12132_15_gram23_right.bind (run row12132Orientation.signs 1 0x4031) = box12132_15_gram27_run0 :=
  box12132_15_gram27_run0_eq

private def box12132_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram27_run0 0 0 1 10 (61424902347322) false).map Grid.toRows)
private def box12132_15_gram27_left : Option (Grid 12) := box12132_15_gram27_leftRows.map Grid.ofRows
private theorem box12132_15_gram27_left_eq : splitChild? row12132Orientation.signs box12132_15_gram27_run0 0 0 1 10 (61424902347322) false = box12132_15_gram27_left := by decide +kernel

private def box12132_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram27_run0 0 0 1 10 (61424902347322) true).map Grid.toRows)
private def box12132_15_gram27_right : Option (Grid 12) := box12132_15_gram27_rightRows.map Grid.ofRows
private theorem box12132_15_gram27_right_eq : splitChild? row12132Orientation.signs box12132_15_gram27_run0 0 0 1 10 (61424902347322) true = box12132_15_gram27_right := by decide +kernel

private def box12132_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram27_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031))).map Grid.toRows)
private def box12132_15_gram28_run0 : Option (Grid 12) := box12132_15_gram28_run0Rows.map Grid.ofRows
private theorem box12132_15_gram28_run0_eq : (box12132_15_gram27_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031)) = box12132_15_gram28_run0 := by decide +kernel

private theorem box12132_15_gram28_run : box12132_15_gram27_left.bind (run row12132Orientation.signs 4 0x4031431040a1a031) = box12132_15_gram28_run0 :=
  box12132_15_gram28_run0_eq

def box12132_15_gram28 : Tree 12 := .close 4 0x4031431040a1a031
private theorem box12132_15_gram28_checked : box12132_15_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram28_run (by decide +kernel)

private def box12132_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram27_right.bind (run row12132Orientation.signs 3 0x91a7975191a4))).map Grid.toRows)
private def box12132_15_gram29_run0 : Option (Grid 12) := box12132_15_gram29_run0Rows.map Grid.ofRows
private theorem box12132_15_gram29_run0_eq : (box12132_15_gram27_right.bind (run row12132Orientation.signs 3 0x91a7975191a4)) = box12132_15_gram29_run0 := by decide +kernel

private theorem box12132_15_gram29_run : box12132_15_gram27_right.bind (run row12132Orientation.signs 3 0x91a7975191a4) = box12132_15_gram29_run0 :=
  box12132_15_gram29_run0_eq

def box12132_15_gram29 : Tree 12 := .close 3 0x91a7975191a4
private theorem box12132_15_gram29_checked : box12132_15_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram29_run (by decide +kernel)

def box12132_15_gram27 : Tree 12 := .split 1 0x4031 1 10 (61424902347322) box12132_15_gram28 box12132_15_gram29
private theorem box12132_15_gram27_checked : box12132_15_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram27_run box12132_15_gram27_left_eq box12132_15_gram27_right_eq box12132_15_gram28_checked box12132_15_gram29_checked

def box12132_15_gram23 : Tree 12 := .split 3 0x975175a1a051 3 10 (-74831993377562) box12132_15_gram24 box12132_15_gram27
private theorem box12132_15_gram23_checked : box12132_15_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram23_run box12132_15_gram23_left_eq box12132_15_gram23_right_eq box12132_15_gram24_checked box12132_15_gram27_checked

private def box12132_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram22_right.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_15_gram30_run0 : Option (Grid 12) := box12132_15_gram30_run0Rows.map Grid.ofRows
private theorem box12132_15_gram30_run0_eq : (box12132_15_gram22_right.bind (run row12132Orientation.signs 1 0x9751)) = box12132_15_gram30_run0 := by decide +kernel

private theorem box12132_15_gram30_run : box12132_15_gram22_right.bind (run row12132Orientation.signs 1 0x9751) = box12132_15_gram30_run0 :=
  box12132_15_gram30_run0_eq

private def box12132_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram30_left : Option (Grid 12) := box12132_15_gram30_leftRows.map Grid.ofRows
private theorem box12132_15_gram30_left_eq : splitChild? row12132Orientation.signs box12132_15_gram30_run0 0 0 3 10 (-74831993377562) false = box12132_15_gram30_left := by decide +kernel

private def box12132_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram30_right : Option (Grid 12) := box12132_15_gram30_rightRows.map Grid.ofRows
private theorem box12132_15_gram30_right_eq : splitChild? row12132Orientation.signs box12132_15_gram30_run0 0 0 3 10 (-74831993377562) true = box12132_15_gram30_right := by decide +kernel

private theorem box12132_15_gram31_run : box12132_15_gram30_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram30_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram30_left

private def box12132_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_left 0 0 1 10 (61424902347322) false).map Grid.toRows)
private def box12132_15_gram31_left : Option (Grid 12) := box12132_15_gram31_leftRows.map Grid.ofRows
private theorem box12132_15_gram31_left_eq : splitChild? row12132Orientation.signs box12132_15_gram30_left 0 0 1 10 (61424902347322) false = box12132_15_gram31_left := by decide +kernel

private def box12132_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_left 0 0 1 10 (61424902347322) true).map Grid.toRows)
private def box12132_15_gram31_right : Option (Grid 12) := box12132_15_gram31_rightRows.map Grid.ofRows
private theorem box12132_15_gram31_right_eq : splitChild? row12132Orientation.signs box12132_15_gram30_left 0 0 1 10 (61424902347322) true = box12132_15_gram31_right := by decide +kernel

private def box12132_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram31_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1))).map Grid.toRows)
private def box12132_15_gram32_run0 : Option (Grid 12) := box12132_15_gram32_run0Rows.map Grid.ofRows
private theorem box12132_15_gram32_run0_eq : (box12132_15_gram31_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1)) = box12132_15_gram32_run0 := by decide +kernel

private theorem box12132_15_gram32_run : box12132_15_gram31_left.bind (run row12132Orientation.signs 6 0xa194a17371a991a791a497a1) = box12132_15_gram32_run0 :=
  box12132_15_gram32_run0_eq

def box12132_15_gram32 : Tree 12 := .close 6 0xa194a17371a991a791a497a1
private theorem box12132_15_gram32_checked : box12132_15_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram32_run (by decide +kernel)

private def box12132_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram31_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1))).map Grid.toRows)
private def box12132_15_gram33_run0 : Option (Grid 12) := box12132_15_gram33_run0Rows.map Grid.ofRows
private theorem box12132_15_gram33_run0_eq : (box12132_15_gram31_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1)) = box12132_15_gram33_run0 := by decide +kernel

private theorem box12132_15_gram33_run : box12132_15_gram31_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1) = box12132_15_gram33_run0 :=
  box12132_15_gram33_run0_eq

def box12132_15_gram33 : Tree 12 := .close 5 0x519791a4517475a154a1
private theorem box12132_15_gram33_checked : box12132_15_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram33_run (by decide +kernel)

def box12132_15_gram31 : Tree 12 := .split 0 0x0 1 10 (61424902347322) box12132_15_gram32 box12132_15_gram33
private theorem box12132_15_gram31_checked : box12132_15_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram31_run box12132_15_gram31_left_eq box12132_15_gram31_right_eq box12132_15_gram32_checked box12132_15_gram33_checked

private theorem box12132_15_gram34_run : box12132_15_gram30_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram30_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram30_right

private def box12132_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_right 0 0 1 10 (61424902347322) false).map Grid.toRows)
private def box12132_15_gram34_left : Option (Grid 12) := box12132_15_gram34_leftRows.map Grid.ofRows
private theorem box12132_15_gram34_left_eq : splitChild? row12132Orientation.signs box12132_15_gram30_right 0 0 1 10 (61424902347322) false = box12132_15_gram34_left := by decide +kernel

private def box12132_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram30_right 0 0 1 10 (61424902347322) true).map Grid.toRows)
private def box12132_15_gram34_right : Option (Grid 12) := box12132_15_gram34_rightRows.map Grid.ofRows
private theorem box12132_15_gram34_right_eq : splitChild? row12132Orientation.signs box12132_15_gram30_right 0 0 1 10 (61424902347322) true = box12132_15_gram34_right := by decide +kernel

private def box12132_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram34_left.bind (run row12132Orientation.signs 3 0x53a775a153a1))).map Grid.toRows)
private def box12132_15_gram35_run0 : Option (Grid 12) := box12132_15_gram35_run0Rows.map Grid.ofRows
private theorem box12132_15_gram35_run0_eq : (box12132_15_gram34_left.bind (run row12132Orientation.signs 3 0x53a775a153a1)) = box12132_15_gram35_run0 := by decide +kernel

private theorem box12132_15_gram35_run : box12132_15_gram34_left.bind (run row12132Orientation.signs 3 0x53a775a153a1) = box12132_15_gram35_run0 :=
  box12132_15_gram35_run0_eq

def box12132_15_gram35 : Tree 12 := .close 3 0x53a775a153a1
private theorem box12132_15_gram35_checked : box12132_15_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram35_run (by decide +kernel)

private def box12132_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram34_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1))).map Grid.toRows)
private def box12132_15_gram36_run0 : Option (Grid 12) := box12132_15_gram36_run0Rows.map Grid.ofRows
private theorem box12132_15_gram36_run0_eq : (box12132_15_gram34_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1)) = box12132_15_gram36_run0 := by decide +kernel

private theorem box12132_15_gram36_run : box12132_15_gram34_right.bind (run row12132Orientation.signs 5 0x519791a4517475a154a1) = box12132_15_gram36_run0 :=
  box12132_15_gram36_run0_eq

def box12132_15_gram36 : Tree 12 := .close 5 0x519791a4517475a154a1
private theorem box12132_15_gram36_checked : box12132_15_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram36_run (by decide +kernel)

def box12132_15_gram34 : Tree 12 := .split 0 0x0 1 10 (61424902347322) box12132_15_gram35 box12132_15_gram36
private theorem box12132_15_gram34_checked : box12132_15_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram34_run box12132_15_gram34_left_eq box12132_15_gram34_right_eq box12132_15_gram35_checked box12132_15_gram36_checked

def box12132_15_gram30 : Tree 12 := .split 1 0x9751 3 10 (-74831993377562) box12132_15_gram31 box12132_15_gram34
private theorem box12132_15_gram30_checked : box12132_15_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram30_run box12132_15_gram30_left_eq box12132_15_gram30_right_eq box12132_15_gram31_checked box12132_15_gram34_checked

def box12132_15_gram22 : Tree 12 := .split 1 0x91a4 1 5 (-22060000802859) box12132_15_gram23 box12132_15_gram30
private theorem box12132_15_gram22_checked : box12132_15_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram22_run box12132_15_gram22_left_eq box12132_15_gram22_right_eq box12132_15_gram23_checked box12132_15_gram30_checked

private def box12132_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram21_right.bind (run row12132Orientation.signs 12 0x97a1975171a991a4a1947591975191a4a19491a451a4a154))).map Grid.toRows)
private def box12132_15_gram37_run0 : Option (Grid 12) := box12132_15_gram37_run0Rows.map Grid.ofRows
private theorem box12132_15_gram37_run0_eq : (box12132_15_gram21_right.bind (run row12132Orientation.signs 12 0x97a1975171a991a4a1947591975191a4a19491a451a4a154)) = box12132_15_gram37_run0 := by decide +kernel

private theorem box12132_15_gram37_run : box12132_15_gram21_right.bind (run row12132Orientation.signs 12 0x97a1975171a991a4a1947591975191a4a19491a451a4a154) = box12132_15_gram37_run0 :=
  box12132_15_gram37_run0_eq

def box12132_15_gram37 : Tree 12 := .close 12 0x97a1975171a991a4a1947591975191a4a19491a451a4a154
private theorem box12132_15_gram37_checked : box12132_15_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram37_run (by decide +kernel)

def box12132_15_gram21 : Tree 12 := .split 0 0x0 1 10 (92973432741043) box12132_15_gram22 box12132_15_gram37
private theorem box12132_15_gram21_checked : box12132_15_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram21_run box12132_15_gram21_left_eq box12132_15_gram21_right_eq box12132_15_gram22_checked box12132_15_gram37_checked

def box12132_15_gram15 : Tree 12 := .split 0 0x0 3 10 (-119787614801521) box12132_15_gram16 box12132_15_gram21
private theorem box12132_15_gram15_checked : box12132_15_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram15_run box12132_15_gram15_left_eq box12132_15_gram15_right_eq box12132_15_gram16_checked box12132_15_gram21_checked

def box12132_15_gram1 : Tree 12 := .split 0 0x0 1 5 (-68411772493318) box12132_15_gram2 box12132_15_gram15
private theorem box12132_15_gram1_checked : box12132_15_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram1_run box12132_15_gram1_left_eq box12132_15_gram1_right_eq box12132_15_gram2_checked box12132_15_gram15_checked

private theorem box12132_15_gram38_run : box12132_15_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram0_right

private def box12132_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_right 0 0 1 5 (116995314268520) false).map Grid.toRows)
private def box12132_15_gram38_left : Option (Grid 12) := box12132_15_gram38_leftRows.map Grid.ofRows
private theorem box12132_15_gram38_left_eq : splitChild? row12132Orientation.signs box12132_15_gram0_right 0 0 1 5 (116995314268520) false = box12132_15_gram38_left := by decide +kernel

private def box12132_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram0_right 0 0 1 5 (116995314268520) true).map Grid.toRows)
private def box12132_15_gram38_right : Option (Grid 12) := box12132_15_gram38_rightRows.map Grid.ofRows
private theorem box12132_15_gram38_right_eq : splitChild? row12132Orientation.signs box12132_15_gram0_right 0 0 1 5 (116995314268520) true = box12132_15_gram38_right := by decide +kernel

private theorem box12132_15_gram39_run : box12132_15_gram38_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram38_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram38_left

private def box12132_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram38_left 0 0 3 10 (-119787614801521) false).map Grid.toRows)
private def box12132_15_gram39_left : Option (Grid 12) := box12132_15_gram39_leftRows.map Grid.ofRows
private theorem box12132_15_gram39_left_eq : splitChild? row12132Orientation.signs box12132_15_gram38_left 0 0 3 10 (-119787614801521) false = box12132_15_gram39_left := by decide +kernel

private def box12132_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram38_left 0 0 3 10 (-119787614801521) true).map Grid.toRows)
private def box12132_15_gram39_right : Option (Grid 12) := box12132_15_gram39_rightRows.map Grid.ofRows
private theorem box12132_15_gram39_right_eq : splitChild? row12132Orientation.signs box12132_15_gram38_left 0 0 3 10 (-119787614801521) true = box12132_15_gram39_right := by decide +kernel

private theorem box12132_15_gram40_run : box12132_15_gram39_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram39_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram39_left

private def box12132_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram39_left 0 0 1 10 (80381435670207) false).map Grid.toRows)
private def box12132_15_gram40_left : Option (Grid 12) := box12132_15_gram40_leftRows.map Grid.ofRows
private theorem box12132_15_gram40_left_eq : splitChild? row12132Orientation.signs box12132_15_gram39_left 0 0 1 10 (80381435670207) false = box12132_15_gram40_left := by decide +kernel

private def box12132_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram39_left 0 0 1 10 (80381435670207) true).map Grid.toRows)
private def box12132_15_gram40_right : Option (Grid 12) := box12132_15_gram40_rightRows.map Grid.ofRows
private theorem box12132_15_gram40_right_eq : splitChild? row12132Orientation.signs box12132_15_gram39_left 0 0 1 10 (80381435670207) true = box12132_15_gram40_right := by decide +kernel

private theorem box12132_15_gram41_run : box12132_15_gram40_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram40_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram40_left

private def box12132_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram40_left 0 0 1 5 (70643542578060) false).map Grid.toRows)
private def box12132_15_gram41_left : Option (Grid 12) := box12132_15_gram41_leftRows.map Grid.ofRows
private theorem box12132_15_gram41_left_eq : splitChild? row12132Orientation.signs box12132_15_gram40_left 0 0 1 5 (70643542578060) false = box12132_15_gram41_left := by decide +kernel

private def box12132_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram40_left 0 0 1 5 (70643542578060) true).map Grid.toRows)
private def box12132_15_gram41_right : Option (Grid 12) := box12132_15_gram41_rightRows.map Grid.ofRows
private theorem box12132_15_gram41_right_eq : splitChild? row12132Orientation.signs box12132_15_gram40_left 0 0 1 5 (70643542578060) true = box12132_15_gram41_right := by decide +kernel

private def box12132_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram41_left.bind (run row12132Orientation.signs 2 0x53105031))).map Grid.toRows)
private def box12132_15_gram42_run0 : Option (Grid 12) := box12132_15_gram42_run0Rows.map Grid.ofRows
private theorem box12132_15_gram42_run0_eq : (box12132_15_gram41_left.bind (run row12132Orientation.signs 2 0x53105031)) = box12132_15_gram42_run0 := by decide +kernel

private theorem box12132_15_gram42_run : box12132_15_gram41_left.bind (run row12132Orientation.signs 2 0x53105031) = box12132_15_gram42_run0 :=
  box12132_15_gram42_run0_eq

private def box12132_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram42_run0 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box12132_15_gram42_left : Option (Grid 12) := box12132_15_gram42_leftRows.map Grid.ofRows
private theorem box12132_15_gram42_left_eq : splitChild? row12132Orientation.signs box12132_15_gram42_run0 0 0 3 10 (-164743236225480) false = box12132_15_gram42_left := by decide +kernel

private def box12132_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram42_run0 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box12132_15_gram42_right : Option (Grid 12) := box12132_15_gram42_rightRows.map Grid.ofRows
private theorem box12132_15_gram42_right_eq : splitChild? row12132Orientation.signs box12132_15_gram42_run0 0 0 3 10 (-164743236225480) true = box12132_15_gram42_right := by decide +kernel

private def box12132_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram42_left.bind (run row12132Orientation.signs 12 0x71a991a791a4a14397a143a1975191a475a3a14353a143a1))).map Grid.toRows)
private def box12132_15_gram43_run0 : Option (Grid 12) := box12132_15_gram43_run0Rows.map Grid.ofRows
private theorem box12132_15_gram43_run0_eq : (box12132_15_gram42_left.bind (run row12132Orientation.signs 12 0x71a991a791a4a14397a143a1975191a475a3a14353a143a1)) = box12132_15_gram43_run0 := by decide +kernel

private theorem box12132_15_gram43_run : box12132_15_gram42_left.bind (run row12132Orientation.signs 12 0x71a991a791a4a14397a143a1975191a475a3a14353a143a1) = box12132_15_gram43_run0 :=
  box12132_15_gram43_run0_eq

def box12132_15_gram43 : Tree 12 := .close 12 0x71a991a791a4a14397a143a1975191a475a3a14353a143a1
private theorem box12132_15_gram43_checked : box12132_15_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram43_run (by decide +kernel)

private theorem box12132_15_gram44_run : box12132_15_gram42_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram42_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram42_right

private def box12132_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram42_right 0 0 1 10 (55128903811904) false).map Grid.toRows)
private def box12132_15_gram44_left : Option (Grid 12) := box12132_15_gram44_leftRows.map Grid.ofRows
private theorem box12132_15_gram44_left_eq : splitChild? row12132Orientation.signs box12132_15_gram42_right 0 0 1 10 (55128903811904) false = box12132_15_gram44_left := by decide +kernel

private def box12132_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram42_right 0 0 1 10 (55128903811904) true).map Grid.toRows)
private def box12132_15_gram44_right : Option (Grid 12) := box12132_15_gram44_rightRows.map Grid.ofRows
private theorem box12132_15_gram44_right_eq : splitChild? row12132Orientation.signs box12132_15_gram42_right 0 0 1 10 (55128903811904) true = box12132_15_gram44_right := by decide +kernel

private def box12132_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram44_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a191a797a5719591a475a1))).map Grid.toRows)
private def box12132_15_gram45_run0 : Option (Grid 12) := box12132_15_gram45_run0Rows.map Grid.ofRows
private theorem box12132_15_gram45_run0_eq : (box12132_15_gram44_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a191a797a5719591a475a1)) = box12132_15_gram45_run0 := by decide +kernel

private theorem box12132_15_gram45_run : box12132_15_gram44_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a191a797a5719591a475a1) = box12132_15_gram45_run0 :=
  box12132_15_gram45_run0_eq

def box12132_15_gram45 : Tree 12 := .close 9 0xa19791a4a19497a191a797a5719591a475a1
private theorem box12132_15_gram45_checked : box12132_15_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram45_run (by decide +kernel)

private def box12132_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram44_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_15_gram46_run0 : Option (Grid 12) := box12132_15_gram46_run0Rows.map Grid.ofRows
private theorem box12132_15_gram46_run0_eq : (box12132_15_gram44_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_15_gram46_run0 := by decide +kernel

private theorem box12132_15_gram46_run : box12132_15_gram44_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_15_gram46_run0 :=
  box12132_15_gram46_run0_eq

def box12132_15_gram46 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_15_gram46_checked : box12132_15_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram46_run (by decide +kernel)

def box12132_15_gram44 : Tree 12 := .split 0 0x0 1 10 (55128903811904) box12132_15_gram45 box12132_15_gram46
private theorem box12132_15_gram44_checked : box12132_15_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram44_run box12132_15_gram44_left_eq box12132_15_gram44_right_eq box12132_15_gram45_checked box12132_15_gram46_checked

def box12132_15_gram42 : Tree 12 := .split 2 0x53105031 3 10 (-164743236225480) box12132_15_gram43 box12132_15_gram44
private theorem box12132_15_gram42_checked : box12132_15_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram42_run box12132_15_gram42_left_eq box12132_15_gram42_right_eq box12132_15_gram43_checked box12132_15_gram44_checked

private def box12132_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram41_right.bind (run row12132Orientation.signs 3 0x531081a55031))).map Grid.toRows)
private def box12132_15_gram47_run0 : Option (Grid 12) := box12132_15_gram47_run0Rows.map Grid.ofRows
private theorem box12132_15_gram47_run0_eq : (box12132_15_gram41_right.bind (run row12132Orientation.signs 3 0x531081a55031)) = box12132_15_gram47_run0 := by decide +kernel

private theorem box12132_15_gram47_run : box12132_15_gram41_right.bind (run row12132Orientation.signs 3 0x531081a55031) = box12132_15_gram47_run0 :=
  box12132_15_gram47_run0_eq

private def box12132_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram47_run0 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box12132_15_gram47_left : Option (Grid 12) := box12132_15_gram47_leftRows.map Grid.ofRows
private theorem box12132_15_gram47_left_eq : splitChild? row12132Orientation.signs box12132_15_gram47_run0 0 0 3 10 (-164743236225480) false = box12132_15_gram47_left := by decide +kernel

private def box12132_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram47_run0 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box12132_15_gram47_right : Option (Grid 12) := box12132_15_gram47_rightRows.map Grid.ofRows
private theorem box12132_15_gram47_right_eq : splitChild? row12132Orientation.signs box12132_15_gram47_run0 0 0 3 10 (-164743236225480) true = box12132_15_gram47_right := by decide +kernel

private def box12132_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram47_left.bind (run row12132Orientation.signs 14 0x743043104073704343a17081403181a587a340a3a14343a1a831a031))).map Grid.toRows)
private def box12132_15_gram48_run0 : Option (Grid 12) := box12132_15_gram48_run0Rows.map Grid.ofRows
private theorem box12132_15_gram48_run0_eq : (box12132_15_gram47_left.bind (run row12132Orientation.signs 14 0x743043104073704343a17081403181a587a340a3a14343a1a831a031)) = box12132_15_gram48_run0 := by decide +kernel

private theorem box12132_15_gram48_run : box12132_15_gram47_left.bind (run row12132Orientation.signs 14 0x743043104073704343a17081403181a587a340a3a14343a1a831a031) = box12132_15_gram48_run0 :=
  box12132_15_gram48_run0_eq

def box12132_15_gram48 : Tree 12 := .close 14 0x743043104073704343a17081403181a587a340a3a14343a1a831a031
private theorem box12132_15_gram48_checked : box12132_15_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram48_run (by decide +kernel)

private def box12132_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram47_right.bind (run row12132Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box12132_15_gram49_run0 : Option (Grid 12) := box12132_15_gram49_run0Rows.map Grid.ofRows
private theorem box12132_15_gram49_run0_eq : (box12132_15_gram47_right.bind (run row12132Orientation.signs 1 0x75a3)) = box12132_15_gram49_run0 := by decide +kernel

private theorem box12132_15_gram49_run : box12132_15_gram47_right.bind (run row12132Orientation.signs 1 0x75a3) = box12132_15_gram49_run0 :=
  box12132_15_gram49_run0_eq

private def box12132_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram49_run0 0 0 1 10 (55128903811904) false).map Grid.toRows)
private def box12132_15_gram49_left : Option (Grid 12) := box12132_15_gram49_leftRows.map Grid.ofRows
private theorem box12132_15_gram49_left_eq : splitChild? row12132Orientation.signs box12132_15_gram49_run0 0 0 1 10 (55128903811904) false = box12132_15_gram49_left := by decide +kernel

private def box12132_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram49_run0 0 0 1 10 (55128903811904) true).map Grid.toRows)
private def box12132_15_gram49_right : Option (Grid 12) := box12132_15_gram49_rightRows.map Grid.ofRows
private theorem box12132_15_gram49_right_eq : splitChild? row12132Orientation.signs box12132_15_gram49_run0 0 0 1 10 (55128903811904) true = box12132_15_gram49_right := by decide +kernel

private def box12132_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram49_left.bind (run row12132Orientation.signs 15 0xa19791a4a19497a171a991a797a575a175a353212130321021a591a4a251))).map Grid.toRows)
private def box12132_15_gram50_run0 : Option (Grid 12) := box12132_15_gram50_run0Rows.map Grid.ofRows
private theorem box12132_15_gram50_run0_eq : (box12132_15_gram49_left.bind (run row12132Orientation.signs 15 0xa19791a4a19497a171a991a797a575a175a353212130321021a591a4a251)) = box12132_15_gram50_run0 := by decide +kernel

private theorem box12132_15_gram50_run : box12132_15_gram49_left.bind (run row12132Orientation.signs 15 0xa19791a4a19497a171a991a797a575a175a353212130321021a591a4a251) = box12132_15_gram50_run0 :=
  box12132_15_gram50_run0_eq

def box12132_15_gram50 : Tree 12 := .close 15 0xa19791a4a19497a171a991a797a575a175a353212130321021a591a4a251
private theorem box12132_15_gram50_checked : box12132_15_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram50_run (by decide +kernel)

private def box12132_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram49_right.bind (run row12132Orientation.signs 5 0x93a797a193a1975191a4))).map Grid.toRows)
private def box12132_15_gram51_run0 : Option (Grid 12) := box12132_15_gram51_run0Rows.map Grid.ofRows
private theorem box12132_15_gram51_run0_eq : (box12132_15_gram49_right.bind (run row12132Orientation.signs 5 0x93a797a193a1975191a4)) = box12132_15_gram51_run0 := by decide +kernel

private theorem box12132_15_gram51_run : box12132_15_gram49_right.bind (run row12132Orientation.signs 5 0x93a797a193a1975191a4) = box12132_15_gram51_run0 :=
  box12132_15_gram51_run0_eq

def box12132_15_gram51 : Tree 12 := .close 5 0x93a797a193a1975191a4
private theorem box12132_15_gram51_checked : box12132_15_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram51_run (by decide +kernel)

def box12132_15_gram49 : Tree 12 := .split 1 0x75a3 1 10 (55128903811904) box12132_15_gram50 box12132_15_gram51
private theorem box12132_15_gram49_checked : box12132_15_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram49_run box12132_15_gram49_left_eq box12132_15_gram49_right_eq box12132_15_gram50_checked box12132_15_gram51_checked

def box12132_15_gram47 : Tree 12 := .split 3 0x531081a55031 3 10 (-164743236225480) box12132_15_gram48 box12132_15_gram49
private theorem box12132_15_gram47_checked : box12132_15_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram47_run box12132_15_gram47_left_eq box12132_15_gram47_right_eq box12132_15_gram48_checked box12132_15_gram49_checked

def box12132_15_gram41 : Tree 12 := .split 0 0x0 1 5 (70643542578060) box12132_15_gram42 box12132_15_gram47
private theorem box12132_15_gram41_checked : box12132_15_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram41_run box12132_15_gram41_left_eq box12132_15_gram41_right_eq box12132_15_gram42_checked box12132_15_gram47_checked

private def box12132_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram40_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3))).map Grid.toRows)
private def box12132_15_gram52_run0 : Option (Grid 12) := box12132_15_gram52_run0Rows.map Grid.ofRows
private theorem box12132_15_gram52_run0_eq : (box12132_15_gram40_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3)) = box12132_15_gram52_run0 := by decide +kernel

private theorem box12132_15_gram52_run : box12132_15_gram40_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3) = box12132_15_gram52_run0 :=
  box12132_15_gram52_run0_eq

def box12132_15_gram52 : Tree 12 := .close 6 0xa1b9ba94b49393a191a4b1a3
private theorem box12132_15_gram52_checked : box12132_15_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram52_run (by decide +kernel)

def box12132_15_gram40 : Tree 12 := .split 0 0x0 1 10 (80381435670207) box12132_15_gram41 box12132_15_gram52
private theorem box12132_15_gram40_checked : box12132_15_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram40_run box12132_15_gram40_left_eq box12132_15_gram40_right_eq box12132_15_gram41_checked box12132_15_gram52_checked

private theorem box12132_15_gram53_run : box12132_15_gram39_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram39_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram39_right

private def box12132_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram39_right 0 0 1 10 (93259581761167) false).map Grid.toRows)
private def box12132_15_gram53_left : Option (Grid 12) := box12132_15_gram53_leftRows.map Grid.ofRows
private theorem box12132_15_gram53_left_eq : splitChild? row12132Orientation.signs box12132_15_gram39_right 0 0 1 10 (93259581761167) false = box12132_15_gram53_left := by decide +kernel

private def box12132_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram39_right 0 0 1 10 (93259581761167) true).map Grid.toRows)
private def box12132_15_gram53_right : Option (Grid 12) := box12132_15_gram53_rightRows.map Grid.ofRows
private theorem box12132_15_gram53_right_eq : splitChild? row12132Orientation.signs box12132_15_gram39_right 0 0 1 10 (93259581761167) true = box12132_15_gram53_right := by decide +kernel

private theorem box12132_15_gram54_run : box12132_15_gram53_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram53_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram53_left

private def box12132_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram53_left 0 0 1 5 (70643542578060) false).map Grid.toRows)
private def box12132_15_gram54_left : Option (Grid 12) := box12132_15_gram54_leftRows.map Grid.ofRows
private theorem box12132_15_gram54_left_eq : splitChild? row12132Orientation.signs box12132_15_gram53_left 0 0 1 5 (70643542578060) false = box12132_15_gram54_left := by decide +kernel

private def box12132_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram53_left 0 0 1 5 (70643542578060) true).map Grid.toRows)
private def box12132_15_gram54_right : Option (Grid 12) := box12132_15_gram54_rightRows.map Grid.ofRows
private theorem box12132_15_gram54_right_eq : splitChild? row12132Orientation.signs box12132_15_gram53_left 0 0 1 5 (70643542578060) true = box12132_15_gram54_right := by decide +kernel

private theorem box12132_15_gram55_run : box12132_15_gram54_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram54_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram54_left

private def box12132_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram54_left 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram55_left : Option (Grid 12) := box12132_15_gram55_leftRows.map Grid.ofRows
private theorem box12132_15_gram55_left_eq : splitChild? row12132Orientation.signs box12132_15_gram54_left 0 0 3 10 (-74831993377562) false = box12132_15_gram55_left := by decide +kernel

private def box12132_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram54_left 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram55_right : Option (Grid 12) := box12132_15_gram55_rightRows.map Grid.ofRows
private theorem box12132_15_gram55_right_eq : splitChild? row12132Orientation.signs box12132_15_gram54_left 0 0 3 10 (-74831993377562) true = box12132_15_gram55_right := by decide +kernel

private theorem box12132_15_gram56_run : box12132_15_gram55_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram55_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram55_left

private def box12132_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram55_left 0 0 1 10 (61567976857384) false).map Grid.toRows)
private def box12132_15_gram56_left : Option (Grid 12) := box12132_15_gram56_leftRows.map Grid.ofRows
private theorem box12132_15_gram56_left_eq : splitChild? row12132Orientation.signs box12132_15_gram55_left 0 0 1 10 (61567976857384) false = box12132_15_gram56_left := by decide +kernel

private def box12132_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram55_left 0 0 1 10 (61567976857384) true).map Grid.toRows)
private def box12132_15_gram56_right : Option (Grid 12) := box12132_15_gram56_rightRows.map Grid.ofRows
private theorem box12132_15_gram56_right_eq : splitChild? row12132Orientation.signs box12132_15_gram55_left 0 0 1 10 (61567976857384) true = box12132_15_gram56_right := by decide +kernel

private def box12132_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram56_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1))).map Grid.toRows)
private def box12132_15_gram57_run0 : Option (Grid 12) := box12132_15_gram57_run0Rows.map Grid.ofRows
private theorem box12132_15_gram57_run0_eq : (box12132_15_gram56_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1)) = box12132_15_gram57_run0 := by decide +kernel

private theorem box12132_15_gram57_run : box12132_15_gram56_left.bind (run row12132Orientation.signs 7 0xa194a17371a991a797a591a475a1) = box12132_15_gram57_run0 :=
  box12132_15_gram57_run0_eq

def box12132_15_gram57 : Tree 12 := .close 7 0xa194a17371a991a797a591a475a1
private theorem box12132_15_gram57_checked : box12132_15_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram57_run (by decide +kernel)

private def box12132_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram56_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1))).map Grid.toRows)
private def box12132_15_gram58_run0 : Option (Grid 12) := box12132_15_gram58_run0Rows.map Grid.ofRows
private theorem box12132_15_gram58_run0_eq : (box12132_15_gram56_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1)) = box12132_15_gram58_run0 := by decide +kernel

private theorem box12132_15_gram58_run : box12132_15_gram56_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1) = box12132_15_gram58_run0 :=
  box12132_15_gram58_run0_eq

def box12132_15_gram58 : Tree 12 := .close 9 0x705275a1759191a795a19751754191a454a1
private theorem box12132_15_gram58_checked : box12132_15_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram58_run (by decide +kernel)

def box12132_15_gram56 : Tree 12 := .split 0 0x0 1 10 (61567976857384) box12132_15_gram57 box12132_15_gram58
private theorem box12132_15_gram56_checked : box12132_15_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram56_run box12132_15_gram56_left_eq box12132_15_gram56_right_eq box12132_15_gram57_checked box12132_15_gram58_checked

private theorem box12132_15_gram59_run : box12132_15_gram55_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram55_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram55_right

private def box12132_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram55_right 0 0 1 10 (61567976857384) false).map Grid.toRows)
private def box12132_15_gram59_left : Option (Grid 12) := box12132_15_gram59_leftRows.map Grid.ofRows
private theorem box12132_15_gram59_left_eq : splitChild? row12132Orientation.signs box12132_15_gram55_right 0 0 1 10 (61567976857384) false = box12132_15_gram59_left := by decide +kernel

private def box12132_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram55_right 0 0 1 10 (61567976857384) true).map Grid.toRows)
private def box12132_15_gram59_right : Option (Grid 12) := box12132_15_gram59_rightRows.map Grid.ofRows
private theorem box12132_15_gram59_right_eq : splitChild? row12132Orientation.signs box12132_15_gram55_right 0 0 1 10 (61567976857384) true = box12132_15_gram59_right := by decide +kernel

private def box12132_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram59_left.bind (run row12132Orientation.signs 3 0x53a775a153a1))).map Grid.toRows)
private def box12132_15_gram60_run0 : Option (Grid 12) := box12132_15_gram60_run0Rows.map Grid.ofRows
private theorem box12132_15_gram60_run0_eq : (box12132_15_gram59_left.bind (run row12132Orientation.signs 3 0x53a775a153a1)) = box12132_15_gram60_run0 := by decide +kernel

private theorem box12132_15_gram60_run : box12132_15_gram59_left.bind (run row12132Orientation.signs 3 0x53a775a153a1) = box12132_15_gram60_run0 :=
  box12132_15_gram60_run0_eq

def box12132_15_gram60 : Tree 12 := .close 3 0x53a775a153a1
private theorem box12132_15_gram60_checked : box12132_15_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram60_run (by decide +kernel)

private def box12132_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram59_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1))).map Grid.toRows)
private def box12132_15_gram61_run0 : Option (Grid 12) := box12132_15_gram61_run0Rows.map Grid.ofRows
private theorem box12132_15_gram61_run0_eq : (box12132_15_gram59_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1)) = box12132_15_gram61_run0 := by decide +kernel

private theorem box12132_15_gram61_run : box12132_15_gram59_right.bind (run row12132Orientation.signs 9 0x705275a1759191a795a19751754191a454a1) = box12132_15_gram61_run0 :=
  box12132_15_gram61_run0_eq

def box12132_15_gram61 : Tree 12 := .close 9 0x705275a1759191a795a19751754191a454a1
private theorem box12132_15_gram61_checked : box12132_15_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram61_run (by decide +kernel)

def box12132_15_gram59 : Tree 12 := .split 0 0x0 1 10 (61567976857384) box12132_15_gram60 box12132_15_gram61
private theorem box12132_15_gram59_checked : box12132_15_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram59_run box12132_15_gram59_left_eq box12132_15_gram59_right_eq box12132_15_gram60_checked box12132_15_gram61_checked

def box12132_15_gram55 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box12132_15_gram56 box12132_15_gram59
private theorem box12132_15_gram55_checked : box12132_15_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram55_run box12132_15_gram55_left_eq box12132_15_gram55_right_eq box12132_15_gram56_checked box12132_15_gram59_checked

private theorem box12132_15_gram62_run : box12132_15_gram54_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram54_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram54_right

private def box12132_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram54_right 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram62_left : Option (Grid 12) := box12132_15_gram62_leftRows.map Grid.ofRows
private theorem box12132_15_gram62_left_eq : splitChild? row12132Orientation.signs box12132_15_gram54_right 0 0 3 10 (-74831993377562) false = box12132_15_gram62_left := by decide +kernel

private def box12132_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram54_right 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram62_right : Option (Grid 12) := box12132_15_gram62_rightRows.map Grid.ofRows
private theorem box12132_15_gram62_right_eq : splitChild? row12132Orientation.signs box12132_15_gram54_right 0 0 3 10 (-74831993377562) true = box12132_15_gram62_right := by decide +kernel

private theorem box12132_15_gram63_run : box12132_15_gram62_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram62_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram62_left

private def box12132_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram62_left 0 0 1 10 (61567976857384) false).map Grid.toRows)
private def box12132_15_gram63_left : Option (Grid 12) := box12132_15_gram63_leftRows.map Grid.ofRows
private theorem box12132_15_gram63_left_eq : splitChild? row12132Orientation.signs box12132_15_gram62_left 0 0 1 10 (61567976857384) false = box12132_15_gram63_left := by decide +kernel

private def box12132_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram62_left 0 0 1 10 (61567976857384) true).map Grid.toRows)
private def box12132_15_gram63_right : Option (Grid 12) := box12132_15_gram63_rightRows.map Grid.ofRows
private theorem box12132_15_gram63_right_eq : splitChild? row12132Orientation.signs box12132_15_gram62_left 0 0 1 10 (61567976857384) true = box12132_15_gram63_right := by decide +kernel

private def box12132_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram63_left.bind (run row12132Orientation.signs 6 0x32102130321021a591a4a251))).map Grid.toRows)
private def box12132_15_gram64_run0 : Option (Grid 12) := box12132_15_gram64_run0Rows.map Grid.ofRows
private theorem box12132_15_gram64_run0_eq : (box12132_15_gram63_left.bind (run row12132Orientation.signs 6 0x32102130321021a591a4a251)) = box12132_15_gram64_run0 := by decide +kernel

private theorem box12132_15_gram64_run : box12132_15_gram63_left.bind (run row12132Orientation.signs 6 0x32102130321021a591a4a251) = box12132_15_gram64_run0 :=
  box12132_15_gram64_run0_eq

private def box12132_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram64_run0 0 0 1 5 (93819428423290) false).map Grid.toRows)
private def box12132_15_gram64_left : Option (Grid 12) := box12132_15_gram64_leftRows.map Grid.ofRows
private theorem box12132_15_gram64_left_eq : splitChild? row12132Orientation.signs box12132_15_gram64_run0 0 0 1 5 (93819428423290) false = box12132_15_gram64_left := by decide +kernel

private def box12132_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram64_run0 0 0 1 5 (93819428423290) true).map Grid.toRows)
private def box12132_15_gram64_right : Option (Grid 12) := box12132_15_gram64_rightRows.map Grid.ofRows
private theorem box12132_15_gram64_right_eq : splitChild? row12132Orientation.signs box12132_15_gram64_run0 0 0 1 5 (93819428423290) true = box12132_15_gram64_right := by decide +kernel

private theorem box12132_15_gram65_run : box12132_15_gram64_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram64_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram64_left

private def box12132_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram64_left 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12132_15_gram65_left : Option (Grid 12) := box12132_15_gram65_leftRows.map Grid.ofRows
private theorem box12132_15_gram65_left_eq : splitChild? row12132Orientation.signs box12132_15_gram64_left 0 0 3 10 (-97309804089542) false = box12132_15_gram65_left := by decide +kernel

private def box12132_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram64_left 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12132_15_gram65_right : Option (Grid 12) := box12132_15_gram65_rightRows.map Grid.ofRows
private theorem box12132_15_gram65_right_eq : splitChild? row12132Orientation.signs box12132_15_gram64_left 0 0 3 10 (-97309804089542) true = box12132_15_gram65_right := by decide +kernel

private def box12132_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram65_left.bind (run row12132Orientation.signs 9 0xa173a37171a991a797a1975175a371a353a1))).map Grid.toRows)
private def box12132_15_gram66_run0 : Option (Grid 12) := box12132_15_gram66_run0Rows.map Grid.ofRows
private theorem box12132_15_gram66_run0_eq : (box12132_15_gram65_left.bind (run row12132Orientation.signs 9 0xa173a37171a991a797a1975175a371a353a1)) = box12132_15_gram66_run0 := by decide +kernel

private theorem box12132_15_gram66_run : box12132_15_gram65_left.bind (run row12132Orientation.signs 9 0xa173a37171a991a797a1975175a371a353a1) = box12132_15_gram66_run0 :=
  box12132_15_gram66_run0_eq

def box12132_15_gram66 : Tree 12 := .close 9 0xa173a37171a991a797a1975175a371a353a1
private theorem box12132_15_gram66_checked : box12132_15_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram66_run (by decide +kernel)

private def box12132_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram65_right.bind (run row12132Orientation.signs 2 0xa152a231))).map Grid.toRows)
private def box12132_15_gram67_run0 : Option (Grid 12) := box12132_15_gram67_run0Rows.map Grid.ofRows
private theorem box12132_15_gram67_run0_eq : (box12132_15_gram65_right.bind (run row12132Orientation.signs 2 0xa152a231)) = box12132_15_gram67_run0 := by decide +kernel

private theorem box12132_15_gram67_run : box12132_15_gram65_right.bind (run row12132Orientation.signs 2 0xa152a231) = box12132_15_gram67_run0 :=
  box12132_15_gram67_run0_eq

def box12132_15_gram67 : Tree 12 := .close 2 0xa152a231
private theorem box12132_15_gram67_checked : box12132_15_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram67_run (by decide +kernel)

def box12132_15_gram65 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12132_15_gram66 box12132_15_gram67
private theorem box12132_15_gram65_checked : box12132_15_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram65_run box12132_15_gram65_left_eq box12132_15_gram65_right_eq box12132_15_gram66_checked box12132_15_gram67_checked

private def box12132_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram64_right.bind (run row12132Orientation.signs 5 0xa2312130321021a5a251))).map Grid.toRows)
private def box12132_15_gram68_run0 : Option (Grid 12) := box12132_15_gram68_run0Rows.map Grid.ofRows
private theorem box12132_15_gram68_run0_eq : (box12132_15_gram64_right.bind (run row12132Orientation.signs 5 0xa2312130321021a5a251)) = box12132_15_gram68_run0 := by decide +kernel

private theorem box12132_15_gram68_run : box12132_15_gram64_right.bind (run row12132Orientation.signs 5 0xa2312130321021a5a251) = box12132_15_gram68_run0 :=
  box12132_15_gram68_run0_eq

def box12132_15_gram68 : Tree 12 := .close 5 0xa2312130321021a5a251
private theorem box12132_15_gram68_checked : box12132_15_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram68_run (by decide +kernel)

def box12132_15_gram64 : Tree 12 := .split 6 0x32102130321021a591a4a251 1 5 (93819428423290) box12132_15_gram65 box12132_15_gram68
private theorem box12132_15_gram64_checked : box12132_15_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram64_run box12132_15_gram64_left_eq box12132_15_gram64_right_eq box12132_15_gram65_checked box12132_15_gram68_checked

private def box12132_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram63_right.bind (run row12132Orientation.signs 11 0x53a7759193a797a295a19251934192a591a443a1a251))).map Grid.toRows)
private def box12132_15_gram69_run0 : Option (Grid 12) := box12132_15_gram69_run0Rows.map Grid.ofRows
private theorem box12132_15_gram69_run0_eq : (box12132_15_gram63_right.bind (run row12132Orientation.signs 11 0x53a7759193a797a295a19251934192a591a443a1a251)) = box12132_15_gram69_run0 := by decide +kernel

private theorem box12132_15_gram69_run : box12132_15_gram63_right.bind (run row12132Orientation.signs 11 0x53a7759193a797a295a19251934192a591a443a1a251) = box12132_15_gram69_run0 :=
  box12132_15_gram69_run0_eq

private def box12132_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram69_run0 0 0 1 5 (93819428423290) false).map Grid.toRows)
private def box12132_15_gram69_left : Option (Grid 12) := box12132_15_gram69_leftRows.map Grid.ofRows
private theorem box12132_15_gram69_left_eq : splitChild? row12132Orientation.signs box12132_15_gram69_run0 0 0 1 5 (93819428423290) false = box12132_15_gram69_left := by decide +kernel

private def box12132_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram69_run0 0 0 1 5 (93819428423290) true).map Grid.toRows)
private def box12132_15_gram69_right : Option (Grid 12) := box12132_15_gram69_rightRows.map Grid.ofRows
private theorem box12132_15_gram69_right_eq : splitChild? row12132Orientation.signs box12132_15_gram69_run0 0 0 1 5 (93819428423290) true = box12132_15_gram69_right := by decide +kernel

private def box12132_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram69_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1))).map Grid.toRows)
private def box12132_15_gram70_run0 : Option (Grid 12) := box12132_15_gram70_run0Rows.map Grid.ofRows
private theorem box12132_15_gram70_run0_eq : (box12132_15_gram69_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1)) = box12132_15_gram70_run0 := by decide +kernel

private theorem box12132_15_gram70_run : box12132_15_gram69_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1) = box12132_15_gram70_run0 :=
  box12132_15_gram70_run0_eq

def box12132_15_gram70 : Tree 12 := .close 4 0x705275a1754154a1
private theorem box12132_15_gram70_checked : box12132_15_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram70_run (by decide +kernel)

private def box12132_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram69_right.bind (run row12132Orientation.signs 30 0x97a1975171a991a751a771a575a397a272a1a251923153212130321093a753a771a575a321537591539197512130321053a775a3215395a175915391))).map Grid.toRows)
private def box12132_15_gram71_run0 : Option (Grid 12) := box12132_15_gram71_run0Rows.map Grid.ofRows
private theorem box12132_15_gram71_run0_eq : (box12132_15_gram69_right.bind (run row12132Orientation.signs 30 0x97a1975171a991a751a771a575a397a272a1a251923153212130321093a753a771a575a321537591539197512130321053a775a3215395a175915391)) = box12132_15_gram71_run0 := by decide +kernel

private theorem box12132_15_gram71_run : box12132_15_gram69_right.bind (run row12132Orientation.signs 30 0x97a1975171a991a751a771a575a397a272a1a251923153212130321093a753a771a575a321537591539197512130321053a775a3215395a175915391) = box12132_15_gram71_run0 :=
  box12132_15_gram71_run0_eq

def box12132_15_gram71 : Tree 12 := .close 30 0x97a1975171a991a751a771a575a397a272a1a251923153212130321093a753a771a575a321537591539197512130321053a775a3215395a175915391
private theorem box12132_15_gram71_checked : box12132_15_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram71_run (by decide +kernel)

def box12132_15_gram69 : Tree 12 := .split 11 0x53a7759193a797a295a19251934192a591a443a1a251 1 5 (93819428423290) box12132_15_gram70 box12132_15_gram71
private theorem box12132_15_gram69_checked : box12132_15_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram69_run box12132_15_gram69_left_eq box12132_15_gram69_right_eq box12132_15_gram70_checked box12132_15_gram71_checked

def box12132_15_gram63 : Tree 12 := .split 0 0x0 1 10 (61567976857384) box12132_15_gram64 box12132_15_gram69
private theorem box12132_15_gram63_checked : box12132_15_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram63_run box12132_15_gram63_left_eq box12132_15_gram63_right_eq box12132_15_gram64_checked box12132_15_gram69_checked

private theorem box12132_15_gram72_run : box12132_15_gram62_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram62_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram62_right

private def box12132_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram62_right 0 0 1 10 (61567976857384) false).map Grid.toRows)
private def box12132_15_gram72_left : Option (Grid 12) := box12132_15_gram72_leftRows.map Grid.ofRows
private theorem box12132_15_gram72_left_eq : splitChild? row12132Orientation.signs box12132_15_gram62_right 0 0 1 10 (61567976857384) false = box12132_15_gram72_left := by decide +kernel

private def box12132_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram62_right 0 0 1 10 (61567976857384) true).map Grid.toRows)
private def box12132_15_gram72_right : Option (Grid 12) := box12132_15_gram72_rightRows.map Grid.ofRows
private theorem box12132_15_gram72_right_eq : splitChild? row12132Orientation.signs box12132_15_gram62_right 0 0 1 10 (61567976857384) true = box12132_15_gram72_right := by decide +kernel

private def box12132_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251))).map Grid.toRows)
private def box12132_15_gram73_run0 : Option (Grid 12) := box12132_15_gram73_run0Rows.map Grid.ofRows
private theorem box12132_15_gram73_run0_eq : (box12132_15_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251)) = box12132_15_gram73_run0 := by decide +kernel

private theorem box12132_15_gram73_run : box12132_15_gram72_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251) = box12132_15_gram73_run0 :=
  box12132_15_gram73_run0_eq

def box12132_15_gram73 : Tree 12 := .close 4 0x312021a532a1a251
private theorem box12132_15_gram73_checked : box12132_15_gram73.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram73_run (by decide +kernel)

private theorem box12132_15_gram74_run : box12132_15_gram72_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram72_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram72_right

private def box12132_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram72_right 0 0 1 5 (93819428423290) false).map Grid.toRows)
private def box12132_15_gram74_left : Option (Grid 12) := box12132_15_gram74_leftRows.map Grid.ofRows
private theorem box12132_15_gram74_left_eq : splitChild? row12132Orientation.signs box12132_15_gram72_right 0 0 1 5 (93819428423290) false = box12132_15_gram74_left := by decide +kernel

private def box12132_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram72_right 0 0 1 5 (93819428423290) true).map Grid.toRows)
private def box12132_15_gram74_right : Option (Grid 12) := box12132_15_gram74_rightRows.map Grid.ofRows
private theorem box12132_15_gram74_right_eq : splitChild? row12132Orientation.signs box12132_15_gram72_right 0 0 1 5 (93819428423290) true = box12132_15_gram74_right := by decide +kernel

private def box12132_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram74_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1))).map Grid.toRows)
private def box12132_15_gram75_run0 : Option (Grid 12) := box12132_15_gram75_run0Rows.map Grid.ofRows
private theorem box12132_15_gram75_run0_eq : (box12132_15_gram74_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1)) = box12132_15_gram75_run0 := by decide +kernel

private theorem box12132_15_gram75_run : box12132_15_gram74_left.bind (run row12132Orientation.signs 4 0x705275a1754154a1) = box12132_15_gram75_run0 :=
  box12132_15_gram75_run0_eq

def box12132_15_gram75 : Tree 12 := .close 4 0x705275a1754154a1
private theorem box12132_15_gram75_checked : box12132_15_gram75.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram75_run (by decide +kernel)

private def box12132_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram74_right.bind (run row12132Orientation.signs 7 0x21a3215332a1a2512130321021a5))).map Grid.toRows)
private def box12132_15_gram76_run0 : Option (Grid 12) := box12132_15_gram76_run0Rows.map Grid.ofRows
private theorem box12132_15_gram76_run0_eq : (box12132_15_gram74_right.bind (run row12132Orientation.signs 7 0x21a3215332a1a2512130321021a5)) = box12132_15_gram76_run0 := by decide +kernel

private theorem box12132_15_gram76_run : box12132_15_gram74_right.bind (run row12132Orientation.signs 7 0x21a3215332a1a2512130321021a5) = box12132_15_gram76_run0 :=
  box12132_15_gram76_run0_eq

def box12132_15_gram76 : Tree 12 := .close 7 0x21a3215332a1a2512130321021a5
private theorem box12132_15_gram76_checked : box12132_15_gram76.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram76_run (by decide +kernel)

def box12132_15_gram74 : Tree 12 := .split 0 0x0 1 5 (93819428423290) box12132_15_gram75 box12132_15_gram76
private theorem box12132_15_gram74_checked : box12132_15_gram74.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram74_run box12132_15_gram74_left_eq box12132_15_gram74_right_eq box12132_15_gram75_checked box12132_15_gram76_checked

def box12132_15_gram72 : Tree 12 := .split 0 0x0 1 10 (61567976857384) box12132_15_gram73 box12132_15_gram74
private theorem box12132_15_gram72_checked : box12132_15_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram72_run box12132_15_gram72_left_eq box12132_15_gram72_right_eq box12132_15_gram73_checked box12132_15_gram74_checked

def box12132_15_gram62 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box12132_15_gram63 box12132_15_gram72
private theorem box12132_15_gram62_checked : box12132_15_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram62_run box12132_15_gram62_left_eq box12132_15_gram62_right_eq box12132_15_gram63_checked box12132_15_gram72_checked

def box12132_15_gram54 : Tree 12 := .split 0 0x0 1 5 (70643542578060) box12132_15_gram55 box12132_15_gram62
private theorem box12132_15_gram54_checked : box12132_15_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram54_run box12132_15_gram54_left_eq box12132_15_gram54_right_eq box12132_15_gram55_checked box12132_15_gram62_checked

private def box12132_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram53_right.bind (run row12132Orientation.signs 11 0x7052759197a195a191a4a19491a4a19491a4a19491a4))).map Grid.toRows)
private def box12132_15_gram77_run0 : Option (Grid 12) := box12132_15_gram77_run0Rows.map Grid.ofRows
private theorem box12132_15_gram77_run0_eq : (box12132_15_gram53_right.bind (run row12132Orientation.signs 11 0x7052759197a195a191a4a19491a4a19491a4a19491a4)) = box12132_15_gram77_run0 := by decide +kernel

private theorem box12132_15_gram77_run : box12132_15_gram53_right.bind (run row12132Orientation.signs 11 0x7052759197a195a191a4a19491a4a19491a4a19491a4) = box12132_15_gram77_run0 :=
  box12132_15_gram77_run0_eq

def box12132_15_gram77 : Tree 12 := .close 11 0x7052759197a195a191a4a19491a4a19491a4a19491a4
private theorem box12132_15_gram77_checked : box12132_15_gram77.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram77_run (by decide +kernel)

def box12132_15_gram53 : Tree 12 := .split 0 0x0 1 10 (93259581761167) box12132_15_gram54 box12132_15_gram77
private theorem box12132_15_gram53_checked : box12132_15_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram53_run box12132_15_gram53_left_eq box12132_15_gram53_right_eq box12132_15_gram54_checked box12132_15_gram77_checked

def box12132_15_gram39 : Tree 12 := .split 0 0x0 3 10 (-119787614801521) box12132_15_gram40 box12132_15_gram53
private theorem box12132_15_gram39_checked : box12132_15_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram39_run box12132_15_gram39_left_eq box12132_15_gram39_right_eq box12132_15_gram40_checked box12132_15_gram53_checked

private def box12132_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram38_right.bind (run row12132Orientation.signs 5 0x32105132213032102153))).map Grid.toRows)
private def box12132_15_gram78_run0 : Option (Grid 12) := box12132_15_gram78_run0Rows.map Grid.ofRows
private theorem box12132_15_gram78_run0_eq : (box12132_15_gram38_right.bind (run row12132Orientation.signs 5 0x32105132213032102153)) = box12132_15_gram78_run0 := by decide +kernel

private theorem box12132_15_gram78_run : box12132_15_gram38_right.bind (run row12132Orientation.signs 5 0x32105132213032102153) = box12132_15_gram78_run0 :=
  box12132_15_gram78_run0_eq

private def box12132_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_run0 0 0 3 10 (-119787614801521) false).map Grid.toRows)
private def box12132_15_gram78_left : Option (Grid 12) := box12132_15_gram78_leftRows.map Grid.ofRows
private theorem box12132_15_gram78_left_eq : splitChild? row12132Orientation.signs box12132_15_gram78_run0 0 0 3 10 (-119787614801521) false = box12132_15_gram78_left := by decide +kernel

private def box12132_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_run0 0 0 3 10 (-119787614801521) true).map Grid.toRows)
private def box12132_15_gram78_right : Option (Grid 12) := box12132_15_gram78_rightRows.map Grid.ofRows
private theorem box12132_15_gram78_right_eq : splitChild? row12132Orientation.signs box12132_15_gram78_run0 0 0 3 10 (-119787614801521) true = box12132_15_gram78_right := by decide +kernel

private theorem box12132_15_gram79_run : box12132_15_gram78_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram78_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram78_left

private def box12132_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_left 0 0 1 10 (80381435670207) false).map Grid.toRows)
private def box12132_15_gram79_left : Option (Grid 12) := box12132_15_gram79_leftRows.map Grid.ofRows
private theorem box12132_15_gram79_left_eq : splitChild? row12132Orientation.signs box12132_15_gram78_left 0 0 1 10 (80381435670207) false = box12132_15_gram79_left := by decide +kernel

private def box12132_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_left 0 0 1 10 (80381435670207) true).map Grid.toRows)
private def box12132_15_gram79_right : Option (Grid 12) := box12132_15_gram79_rightRows.map Grid.ofRows
private theorem box12132_15_gram79_right_eq : splitChild? row12132Orientation.signs box12132_15_gram78_left 0 0 1 10 (80381435670207) true = box12132_15_gram79_right := by decide +kernel

private def box12132_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram79_left.bind (run row12132Orientation.signs 4 0x9041403191a443a1))).map Grid.toRows)
private def box12132_15_gram80_run0 : Option (Grid 12) := box12132_15_gram80_run0Rows.map Grid.ofRows
private theorem box12132_15_gram80_run0_eq : (box12132_15_gram79_left.bind (run row12132Orientation.signs 4 0x9041403191a443a1)) = box12132_15_gram80_run0 := by decide +kernel

private theorem box12132_15_gram80_run : box12132_15_gram79_left.bind (run row12132Orientation.signs 4 0x9041403191a443a1) = box12132_15_gram80_run0 :=
  box12132_15_gram80_run0_eq

private def box12132_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram80_run0 0 0 3 10 (-164743236225480) false).map Grid.toRows)
private def box12132_15_gram80_left : Option (Grid 12) := box12132_15_gram80_leftRows.map Grid.ofRows
private theorem box12132_15_gram80_left_eq : splitChild? row12132Orientation.signs box12132_15_gram80_run0 0 0 3 10 (-164743236225480) false = box12132_15_gram80_left := by decide +kernel

private def box12132_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram80_run0 0 0 3 10 (-164743236225480) true).map Grid.toRows)
private def box12132_15_gram80_right : Option (Grid 12) := box12132_15_gram80_rightRows.map Grid.ofRows
private theorem box12132_15_gram80_right_eq : splitChild? row12132Orientation.signs box12132_15_gram80_run0 0 0 3 10 (-164743236225480) true = box12132_15_gram80_right := by decide +kernel

private def box12132_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram80_left.bind (run row12132Orientation.signs 2 0xa53153a7))).map Grid.toRows)
private def box12132_15_gram81_run0 : Option (Grid 12) := box12132_15_gram81_run0Rows.map Grid.ofRows
private theorem box12132_15_gram81_run0_eq : (box12132_15_gram80_left.bind (run row12132Orientation.signs 2 0xa53153a7)) = box12132_15_gram81_run0 := by decide +kernel

private theorem box12132_15_gram81_run : box12132_15_gram80_left.bind (run row12132Orientation.signs 2 0xa53153a7) = box12132_15_gram81_run0 :=
  box12132_15_gram81_run0_eq

def box12132_15_gram81 : Tree 12 := .close 2 0xa53153a7
private theorem box12132_15_gram81_checked : box12132_15_gram81.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram81_run (by decide +kernel)

private def box12132_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram80_right.bind (run row12132Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12132_15_gram82_run0 : Option (Grid 12) := box12132_15_gram82_run0Rows.map Grid.ofRows
private theorem box12132_15_gram82_run0_eq : (box12132_15_gram80_right.bind (run row12132Orientation.signs 1 0x87a3)) = box12132_15_gram82_run0 := by decide +kernel

private theorem box12132_15_gram82_run : box12132_15_gram80_right.bind (run row12132Orientation.signs 1 0x87a3) = box12132_15_gram82_run0 :=
  box12132_15_gram82_run0_eq

private def box12132_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram82_run0 0 0 1 5 (154917651745724) false).map Grid.toRows)
private def box12132_15_gram82_left : Option (Grid 12) := box12132_15_gram82_leftRows.map Grid.ofRows
private theorem box12132_15_gram82_left_eq : splitChild? row12132Orientation.signs box12132_15_gram82_run0 0 0 1 5 (154917651745724) false = box12132_15_gram82_left := by decide +kernel

private def box12132_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram82_run0 0 0 1 5 (154917651745724) true).map Grid.toRows)
private def box12132_15_gram82_right : Option (Grid 12) := box12132_15_gram82_rightRows.map Grid.ofRows
private theorem box12132_15_gram82_right_eq : splitChild? row12132Orientation.signs box12132_15_gram82_run0 0 0 1 5 (154917651745724) true = box12132_15_gram82_right := by decide +kernel

private def box12132_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram82_left.bind (run row12132Orientation.signs 32 0x918681a56195916591a496538653a1526532613298a1a89186916571a2516321532198a021306120321093a521a5938591a4a073a853a152613260327081a251a0519051532150212130321081a521a5a251))).map Grid.toRows)
private def box12132_15_gram83_run0 : Option (Grid 12) := box12132_15_gram83_run0Rows.map Grid.ofRows
private theorem box12132_15_gram83_run0_eq : (box12132_15_gram82_left.bind (run row12132Orientation.signs 32 0x918681a56195916591a496538653a1526532613298a1a89186916571a2516321532198a021306120321093a521a5938591a4a073a853a152613260327081a251a0519051532150212130321081a521a5a251)) = box12132_15_gram83_run0 := by decide +kernel

private def box12132_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram83_run0.bind (run row12132Orientation.signs 9 0x918681a56195916591a496538653a1526532))).map Grid.toRows)
private def box12132_15_gram83_run32 : Option (Grid 12) := box12132_15_gram83_run32Rows.map Grid.ofRows
private theorem box12132_15_gram83_run32_eq : (box12132_15_gram83_run0.bind (run row12132Orientation.signs 9 0x918681a56195916591a496538653a1526532)) = box12132_15_gram83_run32 := by decide +kernel

private theorem box12132_15_gram83_run : box12132_15_gram82_left.bind (run row12132Orientation.signs 41 0x918681a56195916591a496538653a1526532613298a1a89186916571a2516321532198a021306120321093a521a5938591a4a073a853a152613260327081a251a0519051532150212130321081a521a5a251) = box12132_15_gram83_run32 :=
  run_from_eq row12132Orientation.signs 32 9 0x918681a56195916591a496538653a1526532613298a1a89186916571a2516321532198a021306120321093a521a5938591a4a073a853a152613260327081a251a0519051532150212130321081a521a5a251 box12132_15_gram83_run0_eq (box12132_15_gram83_run32_eq)

def box12132_15_gram83 : Tree 12 := .close 41 0x918681a56195916591a496538653a1526532613298a1a89186916571a2516321532198a021306120321093a521a5938591a4a073a853a152613260327081a251a0519051532150212130321081a521a5a251
private theorem box12132_15_gram83_checked : box12132_15_gram83.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram83_run (by decide +kernel)

private def box12132_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321))).map Grid.toRows)
private def box12132_15_gram84_run0 : Option (Grid 12) := box12132_15_gram84_run0Rows.map Grid.ofRows
private theorem box12132_15_gram84_run0_eq : (box12132_15_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321)) = box12132_15_gram84_run0 := by decide +kernel

private theorem box12132_15_gram84_run : box12132_15_gram82_right.bind (run row12132Orientation.signs 3 0x53a775315321) = box12132_15_gram84_run0 :=
  box12132_15_gram84_run0_eq

def box12132_15_gram84 : Tree 12 := .close 3 0x53a775315321
private theorem box12132_15_gram84_checked : box12132_15_gram84.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram84_run (by decide +kernel)

def box12132_15_gram82 : Tree 12 := .split 1 0x87a3 1 5 (154917651745724) box12132_15_gram83 box12132_15_gram84
private theorem box12132_15_gram82_checked : box12132_15_gram82.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram82_run box12132_15_gram82_left_eq box12132_15_gram82_right_eq box12132_15_gram83_checked box12132_15_gram84_checked

def box12132_15_gram80 : Tree 12 := .split 4 0x9041403191a443a1 3 10 (-164743236225480) box12132_15_gram81 box12132_15_gram82
private theorem box12132_15_gram80_checked : box12132_15_gram80.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram80_run box12132_15_gram80_left_eq box12132_15_gram80_right_eq box12132_15_gram81_checked box12132_15_gram82_checked

private def box12132_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3))).map Grid.toRows)
private def box12132_15_gram85_run0 : Option (Grid 12) := box12132_15_gram85_run0Rows.map Grid.ofRows
private theorem box12132_15_gram85_run0_eq : (box12132_15_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3)) = box12132_15_gram85_run0 := by decide +kernel

private theorem box12132_15_gram85_run : box12132_15_gram79_right.bind (run row12132Orientation.signs 6 0xa1b9ba94b49393a191a4b1a3) = box12132_15_gram85_run0 :=
  box12132_15_gram85_run0_eq

def box12132_15_gram85 : Tree 12 := .close 6 0xa1b9ba94b49393a191a4b1a3
private theorem box12132_15_gram85_checked : box12132_15_gram85.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram85_run (by decide +kernel)

def box12132_15_gram79 : Tree 12 := .split 0 0x0 1 10 (80381435670207) box12132_15_gram80 box12132_15_gram85
private theorem box12132_15_gram79_checked : box12132_15_gram79.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram79_run box12132_15_gram79_left_eq box12132_15_gram79_right_eq box12132_15_gram80_checked box12132_15_gram85_checked

private theorem box12132_15_gram86_run : box12132_15_gram78_right.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram78_right :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram78_right

private def box12132_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_right 0 0 1 10 (93259581761167) false).map Grid.toRows)
private def box12132_15_gram86_left : Option (Grid 12) := box12132_15_gram86_leftRows.map Grid.ofRows
private theorem box12132_15_gram86_left_eq : splitChild? row12132Orientation.signs box12132_15_gram78_right 0 0 1 10 (93259581761167) false = box12132_15_gram86_left := by decide +kernel

private def box12132_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram78_right 0 0 1 10 (93259581761167) true).map Grid.toRows)
private def box12132_15_gram86_right : Option (Grid 12) := box12132_15_gram86_rightRows.map Grid.ofRows
private theorem box12132_15_gram86_right_eq : splitChild? row12132Orientation.signs box12132_15_gram78_right 0 0 1 10 (93259581761167) true = box12132_15_gram86_right := by decide +kernel

private def box12132_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram86_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_15_gram87_run0 : Option (Grid 12) := box12132_15_gram87_run0Rows.map Grid.ofRows
private theorem box12132_15_gram87_run0_eq : (box12132_15_gram86_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_15_gram87_run0 := by decide +kernel

private theorem box12132_15_gram87_run : box12132_15_gram86_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_15_gram87_run0 :=
  box12132_15_gram87_run0_eq

private def box12132_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram87_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12132_15_gram87_left : Option (Grid 12) := box12132_15_gram87_leftRows.map Grid.ofRows
private theorem box12132_15_gram87_left_eq : splitChild? row12132Orientation.signs box12132_15_gram87_run0 0 0 3 10 (-74831993377562) false = box12132_15_gram87_left := by decide +kernel

private def box12132_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram87_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12132_15_gram87_right : Option (Grid 12) := box12132_15_gram87_rightRows.map Grid.ofRows
private theorem box12132_15_gram87_right_eq : splitChild? row12132Orientation.signs box12132_15_gram87_run0 0 0 3 10 (-74831993377562) true = box12132_15_gram87_right := by decide +kernel

private theorem box12132_15_gram88_run : box12132_15_gram87_left.bind (run row12132Orientation.signs 0 0x0) = box12132_15_gram87_left :=
  run_from_zero row12132Orientation.signs 0 box12132_15_gram87_left

private def box12132_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram87_left 0 0 1 5 (154917651745724) false).map Grid.toRows)
private def box12132_15_gram88_left : Option (Grid 12) := box12132_15_gram88_leftRows.map Grid.ofRows
private theorem box12132_15_gram88_left_eq : splitChild? row12132Orientation.signs box12132_15_gram87_left 0 0 1 5 (154917651745724) false = box12132_15_gram88_left := by decide +kernel

private def box12132_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_15_gram87_left 0 0 1 5 (154917651745724) true).map Grid.toRows)
private def box12132_15_gram88_right : Option (Grid 12) := box12132_15_gram88_rightRows.map Grid.ofRows
private theorem box12132_15_gram88_right_eq : splitChild? row12132Orientation.signs box12132_15_gram87_left 0 0 1 5 (154917651745724) true = box12132_15_gram88_right := by decide +kernel

private def box12132_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram88_left.bind (run row12132Orientation.signs 32 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1a891975190517231a32153212130321093a781a591a4a253a152975153212130321092a591a475a3a253a152a251a051904153212130321021a5a25140515031))).map Grid.toRows)
private def box12132_15_gram89_run0 : Option (Grid 12) := box12132_15_gram89_run0Rows.map Grid.ofRows
private theorem box12132_15_gram89_run0_eq : (box12132_15_gram88_left.bind (run row12132Orientation.signs 32 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1a891975190517231a32153212130321093a781a591a4a253a152975153212130321092a591a475a3a253a152a251a051904153212130321021a5a25140515031)) = box12132_15_gram89_run0 := by decide +kernel

private def box12132_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram89_run0.bind (run row12132Orientation.signs 32 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1))).map Grid.toRows)
private def box12132_15_gram89_run32 : Option (Grid 12) := box12132_15_gram89_run32Rows.map Grid.ofRows
private theorem box12132_15_gram89_run32_eq : (box12132_15_gram89_run0.bind (run row12132Orientation.signs 32 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1)) = box12132_15_gram89_run32 := by decide +kernel

private def box12132_15_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram89_run32.bind (run row12132Orientation.signs 23 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a5))).map Grid.toRows)
private def box12132_15_gram89_run64 : Option (Grid 12) := box12132_15_gram89_run64Rows.map Grid.ofRows
private theorem box12132_15_gram89_run64_eq : (box12132_15_gram89_run32.bind (run row12132Orientation.signs 23 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a5)) = box12132_15_gram89_run64 := by decide +kernel

private theorem box12132_15_gram89_run : box12132_15_gram88_left.bind (run row12132Orientation.signs 87 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1a891975190517231a32153212130321093a781a591a4a253a152975153212130321092a591a475a3a253a152a251a051904153212130321021a5a25140515031) = box12132_15_gram89_run64 :=
  run_from_eq row12132Orientation.signs 32 55 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1a891975190517231a32153212130321093a781a591a4a253a152975153212130321092a591a475a3a253a152a251a051904153212130321021a5a25140515031 box12132_15_gram89_run0_eq (run_from_eq row12132Orientation.signs 32 23 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1 box12132_15_gram89_run32_eq (box12132_15_gram89_run64_eq))

def box12132_15_gram89 : Tree 12 := .close 87 0x9632638192619621932192b681a5b29591a461836392a1529632a891869192319321632121306120321093a781a591a492a398539753a253a152a8917591968186718731a3219321532198a021306120321093a781a591a475a392a3a073a853a253a15261327032603293a192a1a891975190517231a32153212130321093a781a591a4a253a152975153212130321092a591a475a3a253a152a251a051904153212130321021a5a25140515031
private theorem box12132_15_gram89_checked : box12132_15_gram89.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box12132_15_gram89_run (by decide +kernel)

private def box12132_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram88_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_15_gram90_run0 : Option (Grid 12) := box12132_15_gram90_run0Rows.map Grid.ofRows
private theorem box12132_15_gram90_run0_eq : (box12132_15_gram88_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_15_gram90_run0 := by decide +kernel

private theorem box12132_15_gram90_run : box12132_15_gram88_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_15_gram90_run0 :=
  box12132_15_gram90_run0_eq

def box12132_15_gram90 : Tree 12 := .close 2 0x31202153
private theorem box12132_15_gram90_checked : box12132_15_gram90.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram90_run (by decide +kernel)

def box12132_15_gram88 : Tree 12 := .split 0 0x0 1 5 (154917651745724) box12132_15_gram89 box12132_15_gram90
private theorem box12132_15_gram88_checked : box12132_15_gram88.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram88_run box12132_15_gram88_left_eq box12132_15_gram88_right_eq box12132_15_gram89_checked box12132_15_gram90_checked

private def box12132_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231))).map Grid.toRows)
private def box12132_15_gram91_run0 : Option (Grid 12) := box12132_15_gram91_run0Rows.map Grid.ofRows
private theorem box12132_15_gram91_run0_eq : (box12132_15_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231)) = box12132_15_gram91_run0 := by decide +kernel

private theorem box12132_15_gram91_run : box12132_15_gram87_right.bind (run row12132Orientation.signs 4 0x21a5a273a152a231) = box12132_15_gram91_run0 :=
  box12132_15_gram91_run0_eq

def box12132_15_gram91 : Tree 12 := .close 4 0x21a5a273a152a231
private theorem box12132_15_gram91_checked : box12132_15_gram91.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram91_run (by decide +kernel)

def box12132_15_gram87 : Tree 12 := .split 1 0x91a4 3 10 (-74831993377562) box12132_15_gram88 box12132_15_gram91
private theorem box12132_15_gram87_checked : box12132_15_gram87.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box12132_15_gram87_run box12132_15_gram87_left_eq box12132_15_gram87_right_eq box12132_15_gram88_checked box12132_15_gram91_checked

private def box12132_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram86_right.bind (run row12132Orientation.signs 32 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a175919381a3219321532121309210321081a521a591a4a194513297a192a19081a25190312130321081a521a591a4a194513298a193a12130321021a591a4a19491a4))).map Grid.toRows)
private def box12132_15_gram92_run0 : Option (Grid 12) := box12132_15_gram92_run0Rows.map Grid.ofRows
private theorem box12132_15_gram92_run0_eq : (box12132_15_gram86_right.bind (run row12132Orientation.signs 32 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a175919381a3219321532121309210321081a521a591a4a194513297a192a19081a25190312130321081a521a591a4a194513298a193a12130321021a591a4a19491a4)) = box12132_15_gram92_run0 := by decide +kernel

private def box12132_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_15_gram92_run0.bind (run row12132Orientation.signs 19 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a17591))).map Grid.toRows)
private def box12132_15_gram92_run32 : Option (Grid 12) := box12132_15_gram92_run32Rows.map Grid.ofRows
private theorem box12132_15_gram92_run32_eq : (box12132_15_gram92_run0.bind (run row12132Orientation.signs 19 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a17591)) = box12132_15_gram92_run32 := by decide +kernel

private theorem box12132_15_gram92_run : box12132_15_gram86_right.bind (run row12132Orientation.signs 51 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a175919381a3219321532121309210321081a521a591a4a194513297a192a19081a25190312130321081a521a591a4a194513298a193a12130321021a591a4a19491a4) = box12132_15_gram92_run32 :=
  run_from_eq row12132Orientation.signs 32 19 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a175919381a3219321532121309210321081a521a591a4a194513297a192a19081a25190312130321081a521a591a4a194513298a193a12130321021a591a4a19491a4 box12132_15_gram92_run0_eq (box12132_15_gram92_run32_eq)

def box12132_15_gram92 : Tree 12 := .close 51 0x72a1a29172917251923197212130321093a721a591a4a19475937253513297a195a192a175919381a3219321532121309210321081a521a591a4a194513297a192a19081a25190312130321081a521a591a4a194513298a193a12130321021a591a4a19491a4
private theorem box12132_15_gram92_checked : box12132_15_gram92.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box12132_15_gram92_run (by decide +kernel)

def box12132_15_gram86 : Tree 12 := .split 0 0x0 1 10 (93259581761167) box12132_15_gram87 box12132_15_gram92
private theorem box12132_15_gram86_checked : box12132_15_gram86.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram86_run box12132_15_gram86_left_eq box12132_15_gram86_right_eq box12132_15_gram87_checked box12132_15_gram92_checked

def box12132_15_gram78 : Tree 12 := .split 5 0x32105132213032102153 3 10 (-119787614801521) box12132_15_gram79 box12132_15_gram86
private theorem box12132_15_gram78_checked : box12132_15_gram78.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram78_run box12132_15_gram78_left_eq box12132_15_gram78_right_eq box12132_15_gram79_checked box12132_15_gram86_checked

def box12132_15_gram38 : Tree 12 := .split 0 0x0 1 5 (116995314268520) box12132_15_gram39 box12132_15_gram78
private theorem box12132_15_gram38_checked : box12132_15_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_15_gram38_run box12132_15_gram38_left_eq box12132_15_gram38_right_eq box12132_15_gram39_checked box12132_15_gram78_checked

def box12132_15_gram0 : Tree 12 := .split 7 0x2130321021303210a89551a4a194 1 5 (24291770887601) box12132_15_gram1 box12132_15_gram38
private theorem box12132_15_gram0_checked : box12132_15_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_15_start = true :=
  Tree.checkToFrom_split_eq box12132_15_gram0_run box12132_15_gram0_left_eq box12132_15_gram0_right_eq box12132_15_gram1_checked box12132_15_gram38_checked

def box12132_15 : CoherenceTree 12 := .box box12132_15_gram0

theorem box12132_15_checked : box12132_15.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12132_15_gram0)
    box12132_15_start_eq box12132_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
