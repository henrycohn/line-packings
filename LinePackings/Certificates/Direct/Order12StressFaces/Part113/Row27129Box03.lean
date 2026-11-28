module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27129_3_start : Option (Grid 12) := box27129_3_startRows.map Grid.ofRows
private theorem box27129_3_start_eq : (some (angleStart row27129Pattern row27129Cuts (204896190859312, 205265626766245))) = box27129_3_start := by decide +kernel

private def box27129_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041))).map Grid.toRows)
private def box27129_3_gram0_run0 : Option (Grid 12) := box27129_3_gram0_run0Rows.map Grid.ofRows
private theorem box27129_3_gram0_run0_eq : (box27129_3_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041)) = box27129_3_gram0_run0 := by decide +kernel

private theorem box27129_3_gram0_run : box27129_3_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041) = box27129_3_gram0_run0 :=
  box27129_3_gram0_run0_eq

private def box27129_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram0_run0 0 0 0 6 (111046945961443) false).map Grid.toRows)
private def box27129_3_gram0_left : Option (Grid 12) := box27129_3_gram0_leftRows.map Grid.ofRows
private theorem box27129_3_gram0_left_eq : splitChild? row27129Orientation.signs box27129_3_gram0_run0 0 0 0 6 (111046945961443) false = box27129_3_gram0_left := by decide +kernel

private def box27129_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram0_run0 0 0 0 6 (111046945961443) true).map Grid.toRows)
private def box27129_3_gram0_right : Option (Grid 12) := box27129_3_gram0_rightRows.map Grid.ofRows
private theorem box27129_3_gram0_right_eq : splitChild? row27129Orientation.signs box27129_3_gram0_run0 0 0 0 6 (111046945961443) true = box27129_3_gram0_right := by decide +kernel

private theorem box27129_3_gram1_run : box27129_3_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_3_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_3_gram0_left

private def box27129_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram0_left 0 0 4 6 (-117416537395020) false).map Grid.toRows)
private def box27129_3_gram1_left : Option (Grid 12) := box27129_3_gram1_leftRows.map Grid.ofRows
private theorem box27129_3_gram1_left_eq : splitChild? row27129Orientation.signs box27129_3_gram0_left 0 0 4 6 (-117416537395020) false = box27129_3_gram1_left := by decide +kernel

private def box27129_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram0_left 0 0 4 6 (-117416537395020) true).map Grid.toRows)
private def box27129_3_gram1_right : Option (Grid 12) := box27129_3_gram1_rightRows.map Grid.ofRows
private theorem box27129_3_gram1_right_eq : splitChild? row27129Orientation.signs box27129_3_gram0_left 0 0 4 6 (-117416537395020) true = box27129_3_gram1_right := by decide +kernel

private def box27129_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_3_gram2_run0 : Option (Grid 12) := box27129_3_gram2_run0Rows.map Grid.ofRows
private theorem box27129_3_gram2_run0_eq : (box27129_3_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_3_gram2_run0 := by decide +kernel

private theorem box27129_3_gram2_run : box27129_3_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_3_gram2_run0 :=
  box27129_3_gram2_run0_eq

private def box27129_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram2_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27129_3_gram2_left : Option (Grid 12) := box27129_3_gram2_leftRows.map Grid.ofRows
private theorem box27129_3_gram2_left_eq : splitChild? row27129Orientation.signs box27129_3_gram2_run0 0 0 0 6 (63937605559042) false = box27129_3_gram2_left := by decide +kernel

private def box27129_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram2_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27129_3_gram2_right : Option (Grid 12) := box27129_3_gram2_rightRows.map Grid.ofRows
private theorem box27129_3_gram2_right_eq : splitChild? row27129Orientation.signs box27129_3_gram2_run0 0 0 0 6 (63937605559042) true = box27129_3_gram2_right := by decide +kernel

private def box27129_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram2_left.bind (run row27129Orientation.signs 5 0x40a6a096609490616190))).map Grid.toRows)
private def box27129_3_gram3_run0 : Option (Grid 12) := box27129_3_gram3_run0Rows.map Grid.ofRows
private theorem box27129_3_gram3_run0_eq : (box27129_3_gram2_left.bind (run row27129Orientation.signs 5 0x40a6a096609490616190)) = box27129_3_gram3_run0 := by decide +kernel

private theorem box27129_3_gram3_run : box27129_3_gram2_left.bind (run row27129Orientation.signs 5 0x40a6a096609490616190) = box27129_3_gram3_run0 :=
  box27129_3_gram3_run0_eq

def box27129_3_gram3 : Tree 12 := .close 5 0x40a6a096609490616190
private theorem box27129_3_gram3_checked : box27129_3_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_3_gram3_run (by decide +kernel)

private theorem box27129_3_gram4_run : box27129_3_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_3_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_3_gram2_right

private def box27129_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram2_right 0 0 4 6 (-161341082080633) false).map Grid.toRows)
private def box27129_3_gram4_left : Option (Grid 12) := box27129_3_gram4_leftRows.map Grid.ofRows
private theorem box27129_3_gram4_left_eq : splitChild? row27129Orientation.signs box27129_3_gram2_right 0 0 4 6 (-161341082080633) false = box27129_3_gram4_left := by decide +kernel

private def box27129_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram2_right 0 0 4 6 (-161341082080633) true).map Grid.toRows)
private def box27129_3_gram4_right : Option (Grid 12) := box27129_3_gram4_rightRows.map Grid.ofRows
private theorem box27129_3_gram4_right_eq : splitChild? row27129Orientation.signs box27129_3_gram2_right 0 0 4 6 (-161341082080633) true = box27129_3_gram4_right := by decide +kernel

private def box27129_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964))).map Grid.toRows)
private def box27129_3_gram5_run0 : Option (Grid 12) := box27129_3_gram5_run0Rows.map Grid.ofRows
private theorem box27129_3_gram5_run0_eq : (box27129_3_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964)) = box27129_3_gram5_run0 := by decide +kernel

private theorem box27129_3_gram5_run : box27129_3_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964) = box27129_3_gram5_run0 :=
  box27129_3_gram5_run0_eq

private def box27129_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram5_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27129_3_gram5_left : Option (Grid 12) := box27129_3_gram5_leftRows.map Grid.ofRows
private theorem box27129_3_gram5_left_eq : splitChild? row27129Orientation.signs box27129_3_gram5_run0 0 0 0 6 (87492275760242) false = box27129_3_gram5_left := by decide +kernel

private def box27129_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram5_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27129_3_gram5_right : Option (Grid 12) := box27129_3_gram5_rightRows.map Grid.ofRows
private theorem box27129_3_gram5_right_eq : splitChild? row27129Orientation.signs box27129_3_gram5_run0 0 0 0 6 (87492275760242) true = box27129_3_gram5_right := by decide +kernel

private def box27129_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061))).map Grid.toRows)
private def box27129_3_gram6_run0 : Option (Grid 12) := box27129_3_gram6_run0Rows.map Grid.ofRows
private theorem box27129_3_gram6_run0_eq : (box27129_3_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061)) = box27129_3_gram6_run0 := by decide +kernel

private theorem box27129_3_gram6_run : box27129_3_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061) = box27129_3_gram6_run0 :=
  box27129_3_gram6_run0_eq

def box27129_3_gram6 : Tree 12 := .close 3 0x609490649061
private theorem box27129_3_gram6_checked : box27129_3_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_3_gram6_run (by decide +kernel)

private def box27129_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram5_right.bind (run row27129Orientation.signs 19 0x9064906164906130612063106394609490616490619061209310609490616190906161406120))).map Grid.toRows)
private def box27129_3_gram7_run0 : Option (Grid 12) := box27129_3_gram7_run0Rows.map Grid.ofRows
private theorem box27129_3_gram7_run0_eq : (box27129_3_gram5_right.bind (run row27129Orientation.signs 19 0x9064906164906130612063106394609490616490619061209310609490616190906161406120)) = box27129_3_gram7_run0 := by decide +kernel

private theorem box27129_3_gram7_run : box27129_3_gram5_right.bind (run row27129Orientation.signs 19 0x9064906164906130612063106394609490616490619061209310609490616190906161406120) = box27129_3_gram7_run0 :=
  box27129_3_gram7_run0_eq

def box27129_3_gram7 : Tree 12 := .close 19 0x9064906164906130612063106394609490616490619061209310609490616190906161406120
private theorem box27129_3_gram7_checked : box27129_3_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram7_run (by decide +kernel)

def box27129_3_gram5 : Tree 12 := .split 3 0x61a4a194a964 0 6 (87492275760242) box27129_3_gram6 box27129_3_gram7
private theorem box27129_3_gram5_checked : box27129_3_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram5_run box27129_3_gram5_left_eq box27129_3_gram5_right_eq box27129_3_gram6_checked box27129_3_gram7_checked

private def box27129_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064))).map Grid.toRows)
private def box27129_3_gram8_run0 : Option (Grid 12) := box27129_3_gram8_run0Rows.map Grid.ofRows
private theorem box27129_3_gram8_run0_eq : (box27129_3_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064)) = box27129_3_gram8_run0 := by decide +kernel

private theorem box27129_3_gram8_run : box27129_3_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064) = box27129_3_gram8_run0 :=
  box27129_3_gram8_run0_eq

def box27129_3_gram8 : Tree 12 := .close 4 0xa09690a4a964a064
private theorem box27129_3_gram8_checked : box27129_3_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram8_run (by decide +kernel)

def box27129_3_gram4 : Tree 12 := .split 0 0x0 4 6 (-161341082080633) box27129_3_gram5 box27129_3_gram8
private theorem box27129_3_gram4_checked : box27129_3_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_3_gram4_run box27129_3_gram4_left_eq box27129_3_gram4_right_eq box27129_3_gram5_checked box27129_3_gram8_checked

def box27129_3_gram2 : Tree 12 := .split 1 0x61a4 0 6 (63937605559042) box27129_3_gram3 box27129_3_gram4
private theorem box27129_3_gram2_checked : box27129_3_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram2_run box27129_3_gram2_left_eq box27129_3_gram2_right_eq box27129_3_gram3_checked box27129_3_gram4_checked

private def box27129_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_3_gram9_run0 : Option (Grid 12) := box27129_3_gram9_run0Rows.map Grid.ofRows
private theorem box27129_3_gram9_run0_eq : (box27129_3_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_3_gram9_run0 := by decide +kernel

private theorem box27129_3_gram9_run : box27129_3_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_3_gram9_run0 :=
  box27129_3_gram9_run0_eq

def box27129_3_gram9 : Tree 12 := .close 3 0x506450415460
private theorem box27129_3_gram9_checked : box27129_3_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram9_run (by decide +kernel)

def box27129_3_gram1 : Tree 12 := .split 0 0x0 4 6 (-117416537395020) box27129_3_gram2 box27129_3_gram9
private theorem box27129_3_gram1_checked : box27129_3_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram1_run box27129_3_gram1_left_eq box27129_3_gram1_right_eq box27129_3_gram2_checked box27129_3_gram9_checked

private def box27129_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram0_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_3_gram10_run0 : Option (Grid 12) := box27129_3_gram10_run0Rows.map Grid.ofRows
private theorem box27129_3_gram10_run0_eq : (box27129_3_gram0_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_3_gram10_run0 := by decide +kernel

private theorem box27129_3_gram10_run : box27129_3_gram0_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_3_gram10_run0 :=
  box27129_3_gram10_run0_eq

private def box27129_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram10_run0 0 0 4 6 (-117416537395020) false).map Grid.toRows)
private def box27129_3_gram10_left : Option (Grid 12) := box27129_3_gram10_leftRows.map Grid.ofRows
private theorem box27129_3_gram10_left_eq : splitChild? row27129Orientation.signs box27129_3_gram10_run0 0 0 4 6 (-117416537395020) false = box27129_3_gram10_left := by decide +kernel

private def box27129_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram10_run0 0 0 4 6 (-117416537395020) true).map Grid.toRows)
private def box27129_3_gram10_right : Option (Grid 12) := box27129_3_gram10_rightRows.map Grid.ofRows
private theorem box27129_3_gram10_right_eq : splitChild? row27129Orientation.signs box27129_3_gram10_run0 0 0 4 6 (-117416537395020) true = box27129_3_gram10_right := by decide +kernel

private theorem box27129_3_gram11_run : box27129_3_gram10_left.bind (run row27129Orientation.signs 0 0x0) = box27129_3_gram10_left :=
  run_from_zero row27129Orientation.signs 0 box27129_3_gram10_left

private def box27129_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram10_left 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27129_3_gram11_left : Option (Grid 12) := box27129_3_gram11_leftRows.map Grid.ofRows
private theorem box27129_3_gram11_left_eq : splitChild? row27129Orientation.signs box27129_3_gram10_left 0 0 0 6 (158156286363844) false = box27129_3_gram11_left := by decide +kernel

private def box27129_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram10_left 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27129_3_gram11_right : Option (Grid 12) := box27129_3_gram11_rightRows.map Grid.ofRows
private theorem box27129_3_gram11_right_eq : splitChild? row27129Orientation.signs box27129_3_gram10_left 0 0 0 6 (158156286363844) true = box27129_3_gram11_right := by decide +kernel

private theorem box27129_3_gram12_run : box27129_3_gram11_left.bind (run row27129Orientation.signs 0 0x0) = box27129_3_gram11_left :=
  run_from_zero row27129Orientation.signs 0 box27129_3_gram11_left

private def box27129_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram11_left 0 0 4 6 (-161341082080633) false).map Grid.toRows)
private def box27129_3_gram12_left : Option (Grid 12) := box27129_3_gram12_leftRows.map Grid.ofRows
private theorem box27129_3_gram12_left_eq : splitChild? row27129Orientation.signs box27129_3_gram11_left 0 0 4 6 (-161341082080633) false = box27129_3_gram12_left := by decide +kernel

private def box27129_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram11_left 0 0 4 6 (-161341082080633) true).map Grid.toRows)
private def box27129_3_gram12_right : Option (Grid 12) := box27129_3_gram12_rightRows.map Grid.ofRows
private theorem box27129_3_gram12_right_eq : splitChild? row27129Orientation.signs box27129_3_gram11_left 0 0 4 6 (-161341082080633) true = box27129_3_gram12_right := by decide +kernel

private def box27129_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram12_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_3_gram13_run0 : Option (Grid 12) := box27129_3_gram13_run0Rows.map Grid.ofRows
private theorem box27129_3_gram13_run0_eq : (box27129_3_gram12_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_3_gram13_run0 := by decide +kernel

private theorem box27129_3_gram13_run : box27129_3_gram12_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_3_gram13_run0 :=
  box27129_3_gram13_run0_eq

private def box27129_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram13_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27129_3_gram13_left : Option (Grid 12) := box27129_3_gram13_leftRows.map Grid.ofRows
private theorem box27129_3_gram13_left_eq : splitChild? row27129Orientation.signs box27129_3_gram13_run0 0 0 0 6 (134601616162643) false = box27129_3_gram13_left := by decide +kernel

private def box27129_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram13_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27129_3_gram13_right : Option (Grid 12) := box27129_3_gram13_rightRows.map Grid.ofRows
private theorem box27129_3_gram13_right_eq : splitChild? row27129Orientation.signs box27129_3_gram13_run0 0 0 0 6 (134601616162643) true = box27129_3_gram13_right := by decide +kernel

private def box27129_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram13_left.bind (run row27129Orientation.signs 32 0x5472754252614231652154a06150214042306120521042a632a660a4639450a3a053a062506142319321a2906190631032104296a053a062a29192619061506121606140))).map Grid.toRows)
private def box27129_3_gram14_run0 : Option (Grid 12) := box27129_3_gram14_run0Rows.map Grid.ofRows
private theorem box27129_3_gram14_run0_eq : (box27129_3_gram13_left.bind (run row27129Orientation.signs 32 0x5472754252614231652154a06150214042306120521042a632a660a4639450a3a053a062506142319321a2906190631032104296a053a062a29192619061506121606140)) = box27129_3_gram14_run0 := by decide +kernel

private def box27129_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram14_run0.bind (run row27129Orientation.signs 2 0x54727542))).map Grid.toRows)
private def box27129_3_gram14_run32 : Option (Grid 12) := box27129_3_gram14_run32Rows.map Grid.ofRows
private theorem box27129_3_gram14_run32_eq : (box27129_3_gram14_run0.bind (run row27129Orientation.signs 2 0x54727542)) = box27129_3_gram14_run32 := by decide +kernel

private theorem box27129_3_gram14_run : box27129_3_gram13_left.bind (run row27129Orientation.signs 34 0x5472754252614231652154a06150214042306120521042a632a660a4639450a3a053a062506142319321a2906190631032104296a053a062a29192619061506121606140) = box27129_3_gram14_run32 :=
  run_from_eq row27129Orientation.signs 32 2 0x5472754252614231652154a06150214042306120521042a632a660a4639450a3a053a062506142319321a2906190631032104296a053a062a29192619061506121606140 box27129_3_gram14_run0_eq (box27129_3_gram14_run32_eq)

def box27129_3_gram14 : Tree 12 := .close 34 0x5472754252614231652154a06150214042306120521042a632a660a4639450a3a053a062506142319321a2906190631032104296a053a062a29192619061506121606140
private theorem box27129_3_gram14_checked : box27129_3_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27129_3_gram14_run (by decide +kernel)

private def box27129_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a062a2907540a053a0627062a291926190615061216061406120))).map Grid.toRows)
private def box27129_3_gram15_run0 : Option (Grid 12) := box27129_3_gram15_run0Rows.map Grid.ofRows
private theorem box27129_3_gram15_run0_eq : (box27129_3_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a062a2907540a053a0627062a291926190615061216061406120)) = box27129_3_gram15_run0 := by decide +kernel

private theorem box27129_3_gram15_run : box27129_3_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a062a2907540a053a0627062a291926190615061216061406120) = box27129_3_gram15_run0 :=
  box27129_3_gram15_run0_eq

def box27129_3_gram15 : Tree 12 := .close 17 0x742042a670a550a3a062a2907540a053a0627062a291926190615061216061406120
private theorem box27129_3_gram15_checked : box27129_3_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram15_run (by decide +kernel)

def box27129_3_gram13 : Tree 12 := .split 1 0xa964 0 6 (134601616162643) box27129_3_gram14 box27129_3_gram15
private theorem box27129_3_gram13_checked : box27129_3_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram13_run box27129_3_gram13_left_eq box27129_3_gram13_right_eq box27129_3_gram14_checked box27129_3_gram15_checked

private def box27129_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram12_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_3_gram16_run0 : Option (Grid 12) := box27129_3_gram16_run0Rows.map Grid.ofRows
private theorem box27129_3_gram16_run0_eq : (box27129_3_gram12_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_3_gram16_run0 := by decide +kernel

private theorem box27129_3_gram16_run : box27129_3_gram12_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_3_gram16_run0 :=
  box27129_3_gram16_run0_eq

private def box27129_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram16_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27129_3_gram16_left : Option (Grid 12) := box27129_3_gram16_leftRows.map Grid.ofRows
private theorem box27129_3_gram16_left_eq : splitChild? row27129Orientation.signs box27129_3_gram16_run0 0 0 0 6 (134601616162643) false = box27129_3_gram16_left := by decide +kernel

private def box27129_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram16_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27129_3_gram16_right : Option (Grid 12) := box27129_3_gram16_rightRows.map Grid.ofRows
private theorem box27129_3_gram16_right_eq : splitChild? row27129Orientation.signs box27129_3_gram16_run0 0 0 0 6 (134601616162643) true = box27129_3_gram16_right := by decide +kernel

private def box27129_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram16_left.bind (run row27129Orientation.signs 8 0x906490616490619090a6a09690616140))).map Grid.toRows)
private def box27129_3_gram17_run0 : Option (Grid 12) := box27129_3_gram17_run0Rows.map Grid.ofRows
private theorem box27129_3_gram17_run0_eq : (box27129_3_gram16_left.bind (run row27129Orientation.signs 8 0x906490616490619090a6a09690616140)) = box27129_3_gram17_run0 := by decide +kernel

private theorem box27129_3_gram17_run : box27129_3_gram16_left.bind (run row27129Orientation.signs 8 0x906490616490619090a6a09690616140) = box27129_3_gram17_run0 :=
  box27129_3_gram17_run0_eq

def box27129_3_gram17 : Tree 12 := .close 8 0x906490616490619090a6a09690616140
private theorem box27129_3_gram17_checked : box27129_3_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27129_3_gram17_run (by decide +kernel)

private def box27129_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram16_right.bind (run row27129Orientation.signs 10 0x9041916061202196906292619061216061406120))).map Grid.toRows)
private def box27129_3_gram18_run0 : Option (Grid 12) := box27129_3_gram18_run0Rows.map Grid.ofRows
private theorem box27129_3_gram18_run0_eq : (box27129_3_gram16_right.bind (run row27129Orientation.signs 10 0x9041916061202196906292619061216061406120)) = box27129_3_gram18_run0 := by decide +kernel

private theorem box27129_3_gram18_run : box27129_3_gram16_right.bind (run row27129Orientation.signs 10 0x9041916061202196906292619061216061406120) = box27129_3_gram18_run0 :=
  box27129_3_gram18_run0_eq

def box27129_3_gram18 : Tree 12 := .close 10 0x9041916061202196906292619061216061406120
private theorem box27129_3_gram18_checked : box27129_3_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram18_run (by decide +kernel)

def box27129_3_gram16 : Tree 12 := .split 1 0xa964 0 6 (134601616162643) box27129_3_gram17 box27129_3_gram18
private theorem box27129_3_gram16_checked : box27129_3_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_3_gram16_run box27129_3_gram16_left_eq box27129_3_gram16_right_eq box27129_3_gram17_checked box27129_3_gram18_checked

def box27129_3_gram12 : Tree 12 := .split 0 0x0 4 6 (-161341082080633) box27129_3_gram13 box27129_3_gram16
private theorem box27129_3_gram12_checked : box27129_3_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram12_run box27129_3_gram12_left_eq box27129_3_gram12_right_eq box27129_3_gram13_checked box27129_3_gram16_checked

private def box27129_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram11_right.bind (run row27129Orientation.signs 26 0x61202196926591625261216061209210521021966195906295619261612092102196619590629561926121606195956161406120))).map Grid.toRows)
private def box27129_3_gram19_run0 : Option (Grid 12) := box27129_3_gram19_run0Rows.map Grid.ofRows
private theorem box27129_3_gram19_run0_eq : (box27129_3_gram11_right.bind (run row27129Orientation.signs 26 0x61202196926591625261216061209210521021966195906295619261612092102196619590629561926121606195956161406120)) = box27129_3_gram19_run0 := by decide +kernel

private theorem box27129_3_gram19_run : box27129_3_gram11_right.bind (run row27129Orientation.signs 26 0x61202196926591625261216061209210521021966195906295619261612092102196619590629561926121606195956161406120) = box27129_3_gram19_run0 :=
  box27129_3_gram19_run0_eq

def box27129_3_gram19 : Tree 12 := .close 26 0x61202196926591625261216061209210521021966195906295619261612092102196619590629561926121606195956161406120
private theorem box27129_3_gram19_checked : box27129_3_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram19_run (by decide +kernel)

def box27129_3_gram11 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27129_3_gram12 box27129_3_gram19
private theorem box27129_3_gram11_checked : box27129_3_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box27129_3_gram11_run box27129_3_gram11_left_eq box27129_3_gram11_right_eq box27129_3_gram12_checked box27129_3_gram19_checked

private def box27129_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram10_right.bind (run row27129Orientation.signs 7 0x706276a46495619595a35496a964))).map Grid.toRows)
private def box27129_3_gram20_run0 : Option (Grid 12) := box27129_3_gram20_run0Rows.map Grid.ofRows
private theorem box27129_3_gram20_run0_eq : (box27129_3_gram10_right.bind (run row27129Orientation.signs 7 0x706276a46495619595a35496a964)) = box27129_3_gram20_run0 := by decide +kernel

private theorem box27129_3_gram20_run : box27129_3_gram10_right.bind (run row27129Orientation.signs 7 0x706276a46495619595a35496a964) = box27129_3_gram20_run0 :=
  box27129_3_gram20_run0_eq

private def box27129_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram20_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27129_3_gram20_left : Option (Grid 12) := box27129_3_gram20_leftRows.map Grid.ofRows
private theorem box27129_3_gram20_left_eq : splitChild? row27129Orientation.signs box27129_3_gram20_run0 0 0 0 6 (158156286363844) false = box27129_3_gram20_left := by decide +kernel

private def box27129_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_3_gram20_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27129_3_gram20_right : Option (Grid 12) := box27129_3_gram20_rightRows.map Grid.ofRows
private theorem box27129_3_gram20_right_eq : splitChild? row27129Orientation.signs box27129_3_gram20_run0 0 0 0 6 (158156286363844) true = box27129_3_gram20_right := by decide +kernel

private def box27129_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram20_left.bind (run row27129Orientation.signs 10 0x40a6a07660747064a07260727062647074607640))).map Grid.toRows)
private def box27129_3_gram21_run0 : Option (Grid 12) := box27129_3_gram21_run0Rows.map Grid.ofRows
private theorem box27129_3_gram21_run0_eq : (box27129_3_gram20_left.bind (run row27129Orientation.signs 10 0x40a6a07660747064a07260727062647074607640)) = box27129_3_gram21_run0 := by decide +kernel

private theorem box27129_3_gram21_run : box27129_3_gram20_left.bind (run row27129Orientation.signs 10 0x40a6a07660747064a07260727062647074607640) = box27129_3_gram21_run0 :=
  box27129_3_gram21_run0_eq

def box27129_3_gram21 : Tree 12 := .close 10 0x40a6a07660747064a07260727062647074607640
private theorem box27129_3_gram21_checked : box27129_3_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27129_3_gram21_run (by decide +kernel)

private def box27129_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_3_gram20_right.bind (run row27129Orientation.signs 26 0x7064647270627642423132702130421032104296219673a5926132702160754073a5619595615061754061957062956150616120))).map Grid.toRows)
private def box27129_3_gram22_run0 : Option (Grid 12) := box27129_3_gram22_run0Rows.map Grid.ofRows
private theorem box27129_3_gram22_run0_eq : (box27129_3_gram20_right.bind (run row27129Orientation.signs 26 0x7064647270627642423132702130421032104296219673a5926132702160754073a5619595615061754061957062956150616120)) = box27129_3_gram22_run0 := by decide +kernel

private theorem box27129_3_gram22_run : box27129_3_gram20_right.bind (run row27129Orientation.signs 26 0x7064647270627642423132702130421032104296219673a5926132702160754073a5619595615061754061957062956150616120) = box27129_3_gram22_run0 :=
  box27129_3_gram22_run0_eq

def box27129_3_gram22 : Tree 12 := .close 26 0x7064647270627642423132702130421032104296219673a5926132702160754073a5619595615061754061957062956150616120
private theorem box27129_3_gram22_checked : box27129_3_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27129_3_gram22_run (by decide +kernel)

def box27129_3_gram20 : Tree 12 := .split 7 0x706276a46495619595a35496a964 0 6 (158156286363844) box27129_3_gram21 box27129_3_gram22
private theorem box27129_3_gram20_checked : box27129_3_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27129_3_gram20_run box27129_3_gram20_left_eq box27129_3_gram20_right_eq box27129_3_gram21_checked box27129_3_gram22_checked

def box27129_3_gram10 : Tree 12 := .split 1 0x6120 4 6 (-117416537395020) box27129_3_gram11 box27129_3_gram20
private theorem box27129_3_gram10_checked : box27129_3_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_3_gram10_run box27129_3_gram10_left_eq box27129_3_gram10_right_eq box27129_3_gram11_checked box27129_3_gram20_checked

def box27129_3_gram0 : Tree 12 := .split 5 0x54a350a3a153a0439041 0 6 (111046945961443) box27129_3_gram1 box27129_3_gram10
private theorem box27129_3_gram0_checked : box27129_3_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_3_start = true :=
  Tree.checkToFrom_split_eq box27129_3_gram0_run box27129_3_gram0_left_eq box27129_3_gram0_right_eq box27129_3_gram1_checked box27129_3_gram10_checked

def box27129_3 : CoherenceTree 12 := .box box27129_3_gram0

theorem box27129_3_checked : box27129_3.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27129_3_gram0)
    box27129_3_start_eq box27129_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
