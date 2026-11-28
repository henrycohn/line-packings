module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram62_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251))).map Grid.toRows)
private def box23072_12_gram86_run0 : Option (Grid 12) := box23072_12_gram86_run0Rows.map Grid.ofRows
private theorem box23072_12_gram86_run0_eq : (box23072_12_gram62_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251)) = box23072_12_gram86_run0 := by decide +kernel

private theorem box23072_12_gram86_run : box23072_12_gram62_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251) = box23072_12_gram86_run0 :=
  box23072_12_gram86_run0_eq

private def box23072_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram86_run0 0 0 0 5 (165627414455267) false).map Grid.toRows)
private def box23072_12_gram86_left : Option (Grid 12) := box23072_12_gram86_leftRows.map Grid.ofRows
private theorem box23072_12_gram86_left_eq : splitChild? row23072Orientation.signs box23072_12_gram86_run0 0 0 0 5 (165627414455267) false = box23072_12_gram86_left := by decide +kernel

private def box23072_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram86_run0 0 0 0 5 (165627414455267) true).map Grid.toRows)
private def box23072_12_gram86_right : Option (Grid 12) := box23072_12_gram86_rightRows.map Grid.ofRows
private theorem box23072_12_gram86_right_eq : splitChild? row23072Orientation.signs box23072_12_gram86_run0 0 0 0 5 (165627414455267) true = box23072_12_gram86_right := by decide +kernel

private def box23072_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram86_left.bind (run row23072Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23072_12_gram87_run0 : Option (Grid 12) := box23072_12_gram87_run0Rows.map Grid.ofRows
private theorem box23072_12_gram87_run0_eq : (box23072_12_gram86_left.bind (run row23072Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23072_12_gram87_run0 := by decide +kernel

private theorem box23072_12_gram87_run : box23072_12_gram86_left.bind (run row23072Orientation.signs 7 0x521021b6b2536152b35121505310) = box23072_12_gram87_run0 :=
  box23072_12_gram87_run0_eq

def box23072_12_gram87 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23072_12_gram87_checked : box23072_12_gram87.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram87_run (by decide +kernel)

private def box23072_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram86_right.bind (run row23072Orientation.signs 32 0x7064b253215365b2605286b1768121307120321074ba61b57064b253215365b27681b460b26021307120321074bab06286b16490b46061b5b25321536052b7537385b351b0515310))).map Grid.toRows)
private def box23072_12_gram88_run0 : Option (Grid 12) := box23072_12_gram88_run0Rows.map Grid.ofRows
private theorem box23072_12_gram88_run0_eq : (box23072_12_gram86_right.bind (run row23072Orientation.signs 32 0x7064b253215365b2605286b1768121307120321074ba61b57064b253215365b27681b460b26021307120321074bab06286b16490b46061b5b25321536052b7537385b351b0515310)) = box23072_12_gram88_run0 := by decide +kernel

private def box23072_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram88_run0.bind (run row23072Orientation.signs 4 0x7064b253215365b2))).map Grid.toRows)
private def box23072_12_gram88_run32 : Option (Grid 12) := box23072_12_gram88_run32Rows.map Grid.ofRows
private theorem box23072_12_gram88_run32_eq : (box23072_12_gram88_run0.bind (run row23072Orientation.signs 4 0x7064b253215365b2)) = box23072_12_gram88_run32 := by decide +kernel

private theorem box23072_12_gram88_run : box23072_12_gram86_right.bind (run row23072Orientation.signs 36 0x7064b253215365b2605286b1768121307120321074ba61b57064b253215365b27681b460b26021307120321074bab06286b16490b46061b5b25321536052b7537385b351b0515310) = box23072_12_gram88_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0x7064b253215365b2605286b1768121307120321074ba61b57064b253215365b27681b460b26021307120321074bab06286b16490b46061b5b25321536052b7537385b351b0515310 box23072_12_gram88_run0_eq (box23072_12_gram88_run32_eq)

private def box23072_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram88_run32 0 0 1 11 (181543797403839) false).map Grid.toRows)
private def box23072_12_gram88_left : Option (Grid 12) := box23072_12_gram88_leftRows.map Grid.ofRows
private theorem box23072_12_gram88_left_eq : splitChild? row23072Orientation.signs box23072_12_gram88_run32 0 0 1 11 (181543797403839) false = box23072_12_gram88_left := by decide +kernel

private def box23072_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram88_run32 0 0 1 11 (181543797403839) true).map Grid.toRows)
private def box23072_12_gram88_right : Option (Grid 12) := box23072_12_gram88_rightRows.map Grid.ofRows
private theorem box23072_12_gram88_right_eq : splitChild? row23072Orientation.signs box23072_12_gram88_run32 0 0 1 11 (181543797403839) true = box23072_12_gram88_right := by decide +kernel

private def box23072_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram88_left.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120321074ba61b521b57064b253215365b286b1b7817681b261b061b490b96074607120321074ba21b661b5706465b2b062605286b1b7817681b051b46074607120))).map Grid.toRows)
private def box23072_12_gram89_run0 : Option (Grid 12) := box23072_12_gram89_run0Rows.map Grid.ofRows
private theorem box23072_12_gram89_run0_eq : (box23072_12_gram88_left.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120321074ba61b521b57064b253215365b286b1b7817681b261b061b490b96074607120321074ba21b661b5706465b2b062605286b1b7817681b051b46074607120)) = box23072_12_gram89_run0 := by decide +kernel

private def box23072_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram89_run0.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120))).map Grid.toRows)
private def box23072_12_gram89_run32 : Option (Grid 12) := box23072_12_gram89_run32Rows.map Grid.ofRows
private theorem box23072_12_gram89_run32_eq : (box23072_12_gram89_run0.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120)) = box23072_12_gram89_run32 := by decide +kernel

private def box23072_12_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram89_run32.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062))).map Grid.toRows)
private def box23072_12_gram89_run64 : Option (Grid 12) := box23072_12_gram89_run64Rows.map Grid.ofRows
private theorem box23072_12_gram89_run64_eq : (box23072_12_gram89_run32.bind (run row23072Orientation.signs 32 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062)) = box23072_12_gram89_run64 := by decide +kernel

private def box23072_12_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram89_run64.bind (run row23072Orientation.signs 9 0x976497b3b7816471b76174617641b3217321))).map Grid.toRows)
private def box23072_12_gram89_run96 : Option (Grid 12) := box23072_12_gram89_run96Rows.map Grid.ofRows
private theorem box23072_12_gram89_run96_eq : (box23072_12_gram89_run64.bind (run row23072Orientation.signs 9 0x976497b3b7816471b76174617641b3217321)) = box23072_12_gram89_run96 := by decide +kernel

private theorem box23072_12_gram89_run : box23072_12_gram88_left.bind (run row23072Orientation.signs 105 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120321074ba61b521b57064b253215365b286b1b7817681b261b061b490b96074607120321074ba21b661b5706465b2b062605286b1b7817681b051b46074607120) = box23072_12_gram89_run96 :=
  run_from_eq row23072Orientation.signs 32 73 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120321074ba61b521b57064b253215365b286b1b7817681b261b061b490b96074607120321074ba21b661b5706465b2b062605286b1b7817681b051b46074607120 box23072_12_gram89_run0_eq (run_from_eq row23072Orientation.signs 32 41 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120 box23072_12_gram89_run32_eq (run_from_eq row23072Orientation.signs 32 9 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062 box23072_12_gram89_run64_eq (box23072_12_gram89_run96_eq)))

def box23072_12_gram89 : Tree 12 := .close 105 0x976497b3b7816471b76174617641b3217321649097607160764074ba21b661b57164706490b3b25365b29762b0626052b7817681b451b3216490b9607460716074ba547661b521b5706490b3b25365b2b062605286b1b7817681b261b061b321b4906490b9607460716074ba61b521b5706492b3b253215365b2b062605286b1b7817681b261b061b321b490b96074607120321074ba61b521b57064b253215365b286b1b7817681b261b061b490b96074607120321074ba21b661b5706465b2b062605286b1b7817681b051b46074607120
private theorem box23072_12_gram89_checked : box23072_12_gram89.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram89_run (by decide +kernel)

private def box23072_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram88_right.bind (run row23072Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23072_12_gram90_run0 : Option (Grid 12) := box23072_12_gram90_run0Rows.map Grid.ofRows
private theorem box23072_12_gram90_run0_eq : (box23072_12_gram88_right.bind (run row23072Orientation.signs 1 0xb031)) = box23072_12_gram90_run0 := by decide +kernel

private theorem box23072_12_gram90_run : box23072_12_gram88_right.bind (run row23072Orientation.signs 1 0xb031) = box23072_12_gram90_run0 :=
  box23072_12_gram90_run0_eq

def box23072_12_gram90 : Tree 12 := .close 1 0xb031
private theorem box23072_12_gram90_checked : box23072_12_gram90.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram90_run (by decide +kernel)

def box23072_12_gram88 : Tree 12 := .split 36 0x7064b253215365b2605286b1768121307120321074ba61b57064b253215365b27681b460b26021307120321074bab06286b16490b46061b5b25321536052b7537385b351b0515310 1 11 (181543797403839) box23072_12_gram89 box23072_12_gram90
private theorem box23072_12_gram88_checked : box23072_12_gram88.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram88_run box23072_12_gram88_left_eq box23072_12_gram88_right_eq box23072_12_gram89_checked box23072_12_gram90_checked

def box23072_12_gram86 : Tree 12 := .split 4 0x65b2b253b351b251 0 5 (165627414455267) box23072_12_gram87 box23072_12_gram88
theorem box23072_12_gram86_checked : box23072_12_gram86.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram86_run box23072_12_gram86_left_eq box23072_12_gram86_right_eq box23072_12_gram87_checked box23072_12_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
