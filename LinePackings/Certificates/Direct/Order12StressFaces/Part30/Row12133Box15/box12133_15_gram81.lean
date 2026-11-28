module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram43_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_15_gram81_run0 : Option (Grid 12) := box12133_15_gram81_run0Rows.map Grid.ofRows
private theorem box12133_15_gram81_run0_eq : (box12133_15_gram43_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_15_gram81_run0 := by decide +kernel

private theorem box12133_15_gram81_run : box12133_15_gram43_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_15_gram81_run0 :=
  box12133_15_gram81_run0_eq

private def box12133_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram81_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram81_left : Option (Grid 12) := box12133_15_gram81_leftRows.map Grid.ofRows
private theorem box12133_15_gram81_left_eq : splitChild? row12133Orientation.signs box12133_15_gram81_run0 0 0 1 10 (97309804089540) false = box12133_15_gram81_left := by decide +kernel

private def box12133_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram81_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram81_right : Option (Grid 12) := box12133_15_gram81_rightRows.map Grid.ofRows
private theorem box12133_15_gram81_right_eq : splitChild? row12133Orientation.signs box12133_15_gram81_run0 0 0 1 10 (97309804089540) true = box12133_15_gram81_right := by decide +kernel

private def box12133_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram81_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_15_gram82_run0 : Option (Grid 12) := box12133_15_gram82_run0Rows.map Grid.ofRows
private theorem box12133_15_gram82_run0_eq : (box12133_15_gram81_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_15_gram82_run0 := by decide +kernel

private theorem box12133_15_gram82_run : box12133_15_gram81_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_15_gram82_run0 :=
  box12133_15_gram82_run0_eq

private def box12133_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram82_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram82_left : Option (Grid 12) := box12133_15_gram82_leftRows.map Grid.ofRows
private theorem box12133_15_gram82_left_eq : splitChild? row12133Orientation.signs box12133_15_gram82_run0 0 0 1 8 (99733248854096) false = box12133_15_gram82_left := by decide +kernel

private def box12133_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram82_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram82_right : Option (Grid 12) := box12133_15_gram82_rightRows.map Grid.ofRows
private theorem box12133_15_gram82_right_eq : splitChild? row12133Orientation.signs box12133_15_gram82_run0 0 0 1 8 (99733248854096) true = box12133_15_gram82_right := by decide +kernel

private def box12133_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram82_left.bind (run row12133Orientation.signs 22 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b084a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram83_run0 : Option (Grid 12) := box12133_15_gram83_run0Rows.map Grid.ofRows
private theorem box12133_15_gram83_run0_eq : (box12133_15_gram82_left.bind (run row12133Orientation.signs 22 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b084a0814081a8418031)) = box12133_15_gram83_run0 := by decide +kernel

private theorem box12133_15_gram83_run : box12133_15_gram82_left.bind (run row12133Orientation.signs 22 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b084a0814081a8418031) = box12133_15_gram83_run0 :=
  box12133_15_gram83_run0_eq

def box12133_15_gram83 : Tree 12 := .close 22 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b084a0814081a8418031
private theorem box12133_15_gram83_checked : box12133_15_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram83_run (by decide +kernel)

private def box12133_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram82_right.bind (run row12133Orientation.signs 32 0xa072a2b172b1ba7121b0ba402130b062b240b24332404210ba85b0524250213054b8b59860b3a041b731b580958032404210b1985098b084908443814081a8418031))).map Grid.toRows)
private def box12133_15_gram84_run0 : Option (Grid 12) := box12133_15_gram84_run0Rows.map Grid.ofRows
private theorem box12133_15_gram84_run0_eq : (box12133_15_gram82_right.bind (run row12133Orientation.signs 32 0xa072a2b172b1ba7121b0ba402130b062b240b24332404210ba85b0524250213054b8b59860b3a041b731b580958032404210b1985098b084908443814081a8418031)) = box12133_15_gram84_run0 := by decide +kernel

private def box12133_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram84_run0.bind (run row12133Orientation.signs 1 0xa072))).map Grid.toRows)
private def box12133_15_gram84_run32 : Option (Grid 12) := box12133_15_gram84_run32Rows.map Grid.ofRows
private theorem box12133_15_gram84_run32_eq : (box12133_15_gram84_run0.bind (run row12133Orientation.signs 1 0xa072)) = box12133_15_gram84_run32 := by decide +kernel

private theorem box12133_15_gram84_run : box12133_15_gram82_right.bind (run row12133Orientation.signs 33 0xa072a2b172b1ba7121b0ba402130b062b240b24332404210ba85b0524250213054b8b59860b3a041b731b580958032404210b1985098b084908443814081a8418031) = box12133_15_gram84_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa072a2b172b1ba7121b0ba402130b062b240b24332404210ba85b0524250213054b8b59860b3a041b731b580958032404210b1985098b084908443814081a8418031 box12133_15_gram84_run0_eq (box12133_15_gram84_run32_eq)

def box12133_15_gram84 : Tree 12 := .close 33 0xa072a2b172b1ba7121b0ba402130b062b240b24332404210ba85b0524250213054b8b59860b3a041b731b580958032404210b1985098b084908443814081a8418031
private theorem box12133_15_gram84_checked : box12133_15_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram84_run (by decide +kernel)

def box12133_15_gram82 : Tree 12 := .split 2 0x42a1a041 1 8 (99733248854096) box12133_15_gram83 box12133_15_gram84
private theorem box12133_15_gram82_checked : box12133_15_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram82_run box12133_15_gram82_left_eq box12133_15_gram82_right_eq box12133_15_gram83_checked box12133_15_gram84_checked

private def box12133_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram81_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_15_gram85_run0 : Option (Grid 12) := box12133_15_gram85_run0Rows.map Grid.ofRows
private theorem box12133_15_gram85_run0_eq : (box12133_15_gram81_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_15_gram85_run0 := by decide +kernel

private theorem box12133_15_gram85_run : box12133_15_gram81_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_15_gram85_run0 :=
  box12133_15_gram85_run0_eq

private def box12133_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram85_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram85_left : Option (Grid 12) := box12133_15_gram85_leftRows.map Grid.ofRows
private theorem box12133_15_gram85_left_eq : splitChild? row12133Orientation.signs box12133_15_gram85_run0 0 0 1 8 (99733248854096) false = box12133_15_gram85_left := by decide +kernel

private def box12133_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram85_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram85_right : Option (Grid 12) := box12133_15_gram85_rightRows.map Grid.ofRows
private theorem box12133_15_gram85_right_eq : splitChild? row12133Orientation.signs box12133_15_gram85_run0 0 0 1 8 (99733248854096) true = box12133_15_gram85_right := by decide +kernel

private def box12133_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram85_left.bind (run row12133Orientation.signs 32 0x432142b021b0b2403240214042a5b052a2b1b2712130321054b8b598ba8571b3b73121a0b5809580ba40a8404210b1985098ba849184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram86_run0 : Option (Grid 12) := box12133_15_gram86_run0Rows.map Grid.ofRows
private theorem box12133_15_gram86_run0_eq : (box12133_15_gram85_left.bind (run row12133Orientation.signs 32 0x432142b021b0b2403240214042a5b052a2b1b2712130321054b8b598ba8571b3b73121a0b5809580ba40a8404210b1985098ba849184b08490844381a0814081a8418031)) = box12133_15_gram86_run0 := by decide +kernel

private def box12133_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram86_run0.bind (run row12133Orientation.signs 2 0x432142b0))).map Grid.toRows)
private def box12133_15_gram86_run32 : Option (Grid 12) := box12133_15_gram86_run32Rows.map Grid.ofRows
private theorem box12133_15_gram86_run32_eq : (box12133_15_gram86_run0.bind (run row12133Orientation.signs 2 0x432142b0)) = box12133_15_gram86_run32 := by decide +kernel

private theorem box12133_15_gram86_run : box12133_15_gram85_left.bind (run row12133Orientation.signs 34 0x432142b021b0b2403240214042a5b052a2b1b2712130321054b8b598ba8571b3b73121a0b5809580ba40a8404210b1985098ba849184b08490844381a0814081a8418031) = box12133_15_gram86_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x432142b021b0b2403240214042a5b052a2b1b2712130321054b8b598ba8571b3b73121a0b5809580ba40a8404210b1985098ba849184b08490844381a0814081a8418031 box12133_15_gram86_run0_eq (box12133_15_gram86_run32_eq)

def box12133_15_gram86 : Tree 12 := .close 34 0x432142b021b0b2403240214042a5b052a2b1b2712130321054b8b598ba8571b3b73121a0b5809580ba40a8404210b1985098ba849184b08490844381a0814081a8418031
private theorem box12133_15_gram86_checked : box12133_15_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram86_run (by decide +kernel)

private def box12133_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram85_right.bind (run row12133Orientation.signs 32 0x402142b021b02130b120b210321042a521a5b062a2b1b2a1a2512130ba85ba40a8403240a0b451a4b052425054b8b5985198ba8560b3a041b58095804210b1985098ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_15_gram87_run0 : Option (Grid 12) := box12133_15_gram87_run0Rows.map Grid.ofRows
private theorem box12133_15_gram87_run0_eq : (box12133_15_gram85_right.bind (run row12133Orientation.signs 32 0x402142b021b02130b120b210321042a521a5b062a2b1b2a1a2512130ba85ba40a8403240a0b451a4b052425054b8b5985198ba8560b3a041b58095804210b1985098ba84b084908443814081a8418031)) = box12133_15_gram87_run0 := by decide +kernel

private def box12133_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram87_run0.bind (run row12133Orientation.signs 8 0x402142b021b02130b120b210321042a5))).map Grid.toRows)
private def box12133_15_gram87_run32 : Option (Grid 12) := box12133_15_gram87_run32Rows.map Grid.ofRows
private theorem box12133_15_gram87_run32_eq : (box12133_15_gram87_run0.bind (run row12133Orientation.signs 8 0x402142b021b02130b120b210321042a5)) = box12133_15_gram87_run32 := by decide +kernel

private theorem box12133_15_gram87_run : box12133_15_gram85_right.bind (run row12133Orientation.signs 40 0x402142b021b02130b120b210321042a521a5b062a2b1b2a1a2512130ba85ba40a8403240a0b451a4b052425054b8b5985198ba8560b3a041b58095804210b1985098ba84b084908443814081a8418031) = box12133_15_gram87_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x402142b021b02130b120b210321042a521a5b062a2b1b2a1a2512130ba85ba40a8403240a0b451a4b052425054b8b5985198ba8560b3a041b58095804210b1985098ba84b084908443814081a8418031 box12133_15_gram87_run0_eq (box12133_15_gram87_run32_eq)

def box12133_15_gram87 : Tree 12 := .close 40 0x402142b021b02130b120b210321042a521a5b062a2b1b2a1a2512130ba85ba40a8403240a0b451a4b052425054b8b5985198ba8560b3a041b58095804210b1985098ba84b084908443814081a8418031
private theorem box12133_15_gram87_checked : box12133_15_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram87_run (by decide +kernel)

def box12133_15_gram85 : Tree 12 := .split 1 0xa041 1 8 (99733248854096) box12133_15_gram86 box12133_15_gram87
private theorem box12133_15_gram85_checked : box12133_15_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram85_run box12133_15_gram85_left_eq box12133_15_gram85_right_eq box12133_15_gram86_checked box12133_15_gram87_checked

def box12133_15_gram81 : Tree 12 := .split 3 0x9041b4989184 1 10 (97309804089540) box12133_15_gram82 box12133_15_gram85
theorem box12133_15_gram81_checked : box12133_15_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram81_run box12133_15_gram81_left_eq box12133_15_gram81_right_eq box12133_15_gram82_checked box12133_15_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
