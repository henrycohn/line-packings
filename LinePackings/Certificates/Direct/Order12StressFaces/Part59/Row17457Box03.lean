module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17457_3_start : Option (Grid 12) := box17457_3_startRows.map Grid.ofRows
private theorem box17457_3_start_eq : (some (angleStart row17457Pattern row17457Cuts (204896190859312, 205265626766245))) = box17457_3_start := by decide +kernel

private def box17457_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_start.bind (run row17457Orientation.signs 2 0x97a5a094))).map Grid.toRows)
private def box17457_3_gram0_run0 : Option (Grid 12) := box17457_3_gram0_run0Rows.map Grid.ofRows
private theorem box17457_3_gram0_run0_eq : (box17457_3_start.bind (run row17457Orientation.signs 2 0x97a5a094)) = box17457_3_gram0_run0 := by decide +kernel

private theorem box17457_3_gram0_run : box17457_3_start.bind (run row17457Orientation.signs 2 0x97a5a094) = box17457_3_gram0_run0 :=
  box17457_3_gram0_run0_eq

private def box17457_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram0_run0 0 0 3 5 (-111046945961444) false).map Grid.toRows)
private def box17457_3_gram0_left : Option (Grid 12) := box17457_3_gram0_leftRows.map Grid.ofRows
private theorem box17457_3_gram0_left_eq : splitChild? row17457Orientation.signs box17457_3_gram0_run0 0 0 3 5 (-111046945961444) false = box17457_3_gram0_left := by decide +kernel

private def box17457_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram0_run0 0 0 3 5 (-111046945961444) true).map Grid.toRows)
private def box17457_3_gram0_right : Option (Grid 12) := box17457_3_gram0_rightRows.map Grid.ofRows
private theorem box17457_3_gram0_right_eq : splitChild? row17457Orientation.signs box17457_3_gram0_run0 0 0 3 5 (-111046945961444) true = box17457_3_gram0_right := by decide +kernel

private def box17457_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram0_left.bind (run row17457Orientation.signs 9 0x40314320403132a54375a354509342537352))).map Grid.toRows)
private def box17457_3_gram1_run0 : Option (Grid 12) := box17457_3_gram1_run0Rows.map Grid.ofRows
private theorem box17457_3_gram1_run0_eq : (box17457_3_gram0_left.bind (run row17457Orientation.signs 9 0x40314320403132a54375a354509342537352)) = box17457_3_gram1_run0 := by decide +kernel

private theorem box17457_3_gram1_run : box17457_3_gram0_left.bind (run row17457Orientation.signs 9 0x40314320403132a54375a354509342537352) = box17457_3_gram1_run0 :=
  box17457_3_gram1_run0_eq

private def box17457_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram1_run0 0 0 0 5 (84226834691250) false).map Grid.toRows)
private def box17457_3_gram1_left : Option (Grid 12) := box17457_3_gram1_leftRows.map Grid.ofRows
private theorem box17457_3_gram1_left_eq : splitChild? row17457Orientation.signs box17457_3_gram1_run0 0 0 0 5 (84226834691250) false = box17457_3_gram1_left := by decide +kernel

private def box17457_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram1_run0 0 0 0 5 (84226834691250) true).map Grid.toRows)
private def box17457_3_gram1_right : Option (Grid 12) := box17457_3_gram1_rightRows.map Grid.ofRows
private theorem box17457_3_gram1_right_eq : splitChild? row17457Orientation.signs box17457_3_gram1_run0 0 0 0 5 (84226834691250) true = box17457_3_gram1_right := by decide +kernel

private def box17457_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram1_left.bind (run row17457Orientation.signs 16 0x8653867287b17650715051305310869563957065985353625062605265906520))).map Grid.toRows)
private def box17457_3_gram2_run0 : Option (Grid 12) := box17457_3_gram2_run0Rows.map Grid.ofRows
private theorem box17457_3_gram2_run0_eq : (box17457_3_gram1_left.bind (run row17457Orientation.signs 16 0x8653867287b17650715051305310869563957065985353625062605265906520)) = box17457_3_gram2_run0 := by decide +kernel

private theorem box17457_3_gram2_run : box17457_3_gram1_left.bind (run row17457Orientation.signs 16 0x8653867287b17650715051305310869563957065985353625062605265906520) = box17457_3_gram2_run0 :=
  box17457_3_gram2_run0_eq

def box17457_3_gram2 : Tree 12 := .close 16 0x8653867287b17650715051305310869563957065985353625062605265906520
private theorem box17457_3_gram2_checked : box17457_3_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram2_run (by decide +kernel)

private def box17457_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250))).map Grid.toRows)
private def box17457_3_gram3_run0 : Option (Grid 12) := box17457_3_gram3_run0Rows.map Grid.ofRows
private theorem box17457_3_gram3_run0_eq : (box17457_3_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250)) = box17457_3_gram3_run0 := by decide +kernel

private theorem box17457_3_gram3_run : box17457_3_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250) = box17457_3_gram3_run0 :=
  box17457_3_gram3_run0_eq

def box17457_3_gram3 : Tree 12 := .close 4 0x4052403143504250
private theorem box17457_3_gram3_checked : box17457_3_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram3_run (by decide +kernel)

def box17457_3_gram1 : Tree 12 := .split 9 0x40314320403132a54375a354509342537352 0 5 (84226834691250) box17457_3_gram2 box17457_3_gram3
private theorem box17457_3_gram1_checked : box17457_3_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_3_gram1_run box17457_3_gram1_left_eq box17457_3_gram1_right_eq box17457_3_gram2_checked box17457_3_gram3_checked

private theorem box17457_3_gram4_run : box17457_3_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_3_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_3_gram0_right

private def box17457_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram0_right 0 0 0 5 (113378073571005) false).map Grid.toRows)
private def box17457_3_gram4_left : Option (Grid 12) := box17457_3_gram4_leftRows.map Grid.ofRows
private theorem box17457_3_gram4_left_eq : splitChild? row17457Orientation.signs box17457_3_gram0_right 0 0 0 5 (113378073571005) false = box17457_3_gram4_left := by decide +kernel

private def box17457_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram0_right 0 0 0 5 (113378073571005) true).map Grid.toRows)
private def box17457_3_gram4_right : Option (Grid 12) := box17457_3_gram4_rightRows.map Grid.ofRows
private theorem box17457_3_gram4_right_eq : splitChild? row17457Orientation.signs box17457_3_gram0_right 0 0 0 5 (113378073571005) true = box17457_3_gram4_right := by decide +kernel

private def box17457_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram4_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_3_gram5_run0 : Option (Grid 12) := box17457_3_gram5_run0Rows.map Grid.ofRows
private theorem box17457_3_gram5_run0_eq : (box17457_3_gram4_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_3_gram5_run0 := by decide +kernel

private theorem box17457_3_gram5_run : box17457_3_gram4_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_3_gram5_run0 :=
  box17457_3_gram5_run0_eq

private def box17457_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram5_run0 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box17457_3_gram5_left : Option (Grid 12) := box17457_3_gram5_leftRows.map Grid.ofRows
private theorem box17457_3_gram5_left_eq : splitChild? row17457Orientation.signs box17457_3_gram5_run0 0 0 3 5 (-63937605559043) false = box17457_3_gram5_left := by decide +kernel

private def box17457_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram5_run0 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box17457_3_gram5_right : Option (Grid 12) := box17457_3_gram5_rightRows.map Grid.ofRows
private theorem box17457_3_gram5_right_eq : splitChild? row17457Orientation.signs box17457_3_gram5_run0 0 0 3 5 (-63937605559043) true = box17457_3_gram5_right := by decide +kernel

private theorem box17457_3_gram6_run : box17457_3_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_3_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_3_gram5_left

private def box17457_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram5_left 0 0 0 5 (67434296973385) false).map Grid.toRows)
private def box17457_3_gram6_left : Option (Grid 12) := box17457_3_gram6_leftRows.map Grid.ofRows
private theorem box17457_3_gram6_left_eq : splitChild? row17457Orientation.signs box17457_3_gram5_left 0 0 0 5 (67434296973385) false = box17457_3_gram6_left := by decide +kernel

private def box17457_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram5_left 0 0 0 5 (67434296973385) true).map Grid.toRows)
private def box17457_3_gram6_right : Option (Grid 12) := box17457_3_gram6_rightRows.map Grid.ofRows
private theorem box17457_3_gram6_right_eq : splitChild? row17457Orientation.signs box17457_3_gram5_left 0 0 0 5 (67434296973385) true = box17457_3_gram6_right := by decide +kernel

private def box17457_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram6_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_3_gram7_run0 : Option (Grid 12) := box17457_3_gram7_run0Rows.map Grid.ofRows
private theorem box17457_3_gram7_run0_eq : (box17457_3_gram6_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_3_gram7_run0 := by decide +kernel

private theorem box17457_3_gram7_run : box17457_3_gram6_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_3_gram7_run0 :=
  box17457_3_gram7_run0_eq

def box17457_3_gram7 : Tree 12 := .close 2 0x60526590
private theorem box17457_3_gram7_checked : box17457_3_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram7_run (by decide +kernel)

private def box17457_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram6_right.bind (run row17457Orientation.signs 1 0x6590))).map Grid.toRows)
private def box17457_3_gram8_run0 : Option (Grid 12) := box17457_3_gram8_run0Rows.map Grid.ofRows
private theorem box17457_3_gram8_run0_eq : (box17457_3_gram6_right.bind (run row17457Orientation.signs 1 0x6590)) = box17457_3_gram8_run0 := by decide +kernel

private theorem box17457_3_gram8_run : box17457_3_gram6_right.bind (run row17457Orientation.signs 1 0x6590) = box17457_3_gram8_run0 :=
  box17457_3_gram8_run0_eq

private def box17457_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram8_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box17457_3_gram8_left : Option (Grid 12) := box17457_3_gram8_leftRows.map Grid.ofRows
private theorem box17457_3_gram8_left_eq : splitChild? row17457Orientation.signs box17457_3_gram8_run0 0 0 3 5 (-87492275760244) false = box17457_3_gram8_left := by decide +kernel

private def box17457_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram8_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box17457_3_gram8_right : Option (Grid 12) := box17457_3_gram8_rightRows.map Grid.ofRows
private theorem box17457_3_gram8_right_eq : splitChild? row17457Orientation.signs box17457_3_gram8_run0 0 0 3 5 (-87492275760244) true = box17457_3_gram8_right := by decide +kernel

private def box17457_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram8_left.bind (run row17457Orientation.signs 15 0x91434031431040314310b287403143108695b985985342534053b5434031))).map Grid.toRows)
private def box17457_3_gram9_run0 : Option (Grid 12) := box17457_3_gram9_run0Rows.map Grid.ofRows
private theorem box17457_3_gram9_run0_eq : (box17457_3_gram8_left.bind (run row17457Orientation.signs 15 0x91434031431040314310b287403143108695b985985342534053b5434031)) = box17457_3_gram9_run0 := by decide +kernel

private theorem box17457_3_gram9_run : box17457_3_gram8_left.bind (run row17457Orientation.signs 15 0x91434031431040314310b287403143108695b985985342534053b5434031) = box17457_3_gram9_run0 :=
  box17457_3_gram9_run0_eq

private def box17457_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram9_run0 0 0 0 5 (90406185272195) false).map Grid.toRows)
private def box17457_3_gram9_left : Option (Grid 12) := box17457_3_gram9_leftRows.map Grid.ofRows
private theorem box17457_3_gram9_left_eq : splitChild? row17457Orientation.signs box17457_3_gram9_run0 0 0 0 5 (90406185272195) false = box17457_3_gram9_left := by decide +kernel

private def box17457_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram9_run0 0 0 0 5 (90406185272195) true).map Grid.toRows)
private def box17457_3_gram9_right : Option (Grid 12) := box17457_3_gram9_rightRows.map Grid.ofRows
private theorem box17457_3_gram9_right_eq : splitChild? row17457Orientation.signs box17457_3_gram9_run0 0 0 0 5 (90406185272195) true = box17457_3_gram9_right := by decide +kernel

private def box17457_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram9_left.bind (run row17457Orientation.signs 17 0x82b7879597627562b281765092502130652032108295926560526590215051306520))).map Grid.toRows)
private def box17457_3_gram10_run0 : Option (Grid 12) := box17457_3_gram10_run0Rows.map Grid.ofRows
private theorem box17457_3_gram10_run0_eq : (box17457_3_gram9_left.bind (run row17457Orientation.signs 17 0x82b7879597627562b281765092502130652032108295926560526590215051306520)) = box17457_3_gram10_run0 := by decide +kernel

private theorem box17457_3_gram10_run : box17457_3_gram9_left.bind (run row17457Orientation.signs 17 0x82b7879597627562b281765092502130652032108295926560526590215051306520) = box17457_3_gram10_run0 :=
  box17457_3_gram10_run0_eq

def box17457_3_gram10 : Tree 12 := .close 17 0x82b7879597627562b281765092502130652032108295926560526590215051306520
private theorem box17457_3_gram10_checked : box17457_3_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram10_run (by decide +kernel)

private def box17457_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram9_right.bind (run row17457Orientation.signs 32 0x60b880b6b086b0949043b6728672b642b0918091b981b2814031869064909180425021504310b2878795829551b4b05480534053914387b297628091b581b281928140317650435021505130))).map Grid.toRows)
private def box17457_3_gram11_run0 : Option (Grid 12) := box17457_3_gram11_run0Rows.map Grid.ofRows
private theorem box17457_3_gram11_run0_eq : (box17457_3_gram9_right.bind (run row17457Orientation.signs 32 0x60b880b6b086b0949043b6728672b642b0918091b981b2814031869064909180425021504310b2878795829551b4b05480534053914387b297628091b581b281928140317650435021505130)) = box17457_3_gram11_run0 := by decide +kernel

private def box17457_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram11_run0.bind (run row17457Orientation.signs 6 0x60b880b6b086b0949043b672))).map Grid.toRows)
private def box17457_3_gram11_run32 : Option (Grid 12) := box17457_3_gram11_run32Rows.map Grid.ofRows
private theorem box17457_3_gram11_run32_eq : (box17457_3_gram11_run0.bind (run row17457Orientation.signs 6 0x60b880b6b086b0949043b672)) = box17457_3_gram11_run32 := by decide +kernel

private theorem box17457_3_gram11_run : box17457_3_gram9_right.bind (run row17457Orientation.signs 38 0x60b880b6b086b0949043b6728672b642b0918091b981b2814031869064909180425021504310b2878795829551b4b05480534053914387b297628091b581b281928140317650435021505130) = box17457_3_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 6 0x60b880b6b086b0949043b6728672b642b0918091b981b2814031869064909180425021504310b2878795829551b4b05480534053914387b297628091b581b281928140317650435021505130 box17457_3_gram11_run0_eq (box17457_3_gram11_run32_eq)

def box17457_3_gram11 : Tree 12 := .close 38 0x60b880b6b086b0949043b6728672b642b0918091b981b2814031869064909180425021504310b2878795829551b4b05480534053914387b297628091b581b281928140317650435021505130
private theorem box17457_3_gram11_checked : box17457_3_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram11_run (by decide +kernel)

def box17457_3_gram9 : Tree 12 := .split 15 0x91434031431040314310b287403143108695b985985342534053b5434031 0 5 (90406185272195) box17457_3_gram10 box17457_3_gram11
private theorem box17457_3_gram9_checked : box17457_3_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_3_gram9_run box17457_3_gram9_left_eq box17457_3_gram9_right_eq box17457_3_gram10_checked box17457_3_gram11_checked

private theorem box17457_3_gram12_run : box17457_3_gram8_right.bind (run row17457Orientation.signs 0 0x0) = box17457_3_gram8_right :=
  run_from_zero row17457Orientation.signs 0 box17457_3_gram8_right

private def box17457_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram8_right 0 0 0 5 (90406185272195) false).map Grid.toRows)
private def box17457_3_gram12_left : Option (Grid 12) := box17457_3_gram12_leftRows.map Grid.ofRows
private theorem box17457_3_gram12_left_eq : splitChild? row17457Orientation.signs box17457_3_gram8_right 0 0 0 5 (90406185272195) false = box17457_3_gram12_left := by decide +kernel

private def box17457_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram8_right 0 0 0 5 (90406185272195) true).map Grid.toRows)
private def box17457_3_gram12_right : Option (Grid 12) := box17457_3_gram12_rightRows.map Grid.ofRows
private theorem box17457_3_gram12_right_eq : splitChild? row17457Orientation.signs box17457_3_gram8_right 0 0 0 5 (90406185272195) true = box17457_3_gram12_right := by decide +kernel

private def box17457_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram12_left.bind (run row17457Orientation.signs 13 0x50a660a5a0757562706260526590765065207065905360526590))).map Grid.toRows)
private def box17457_3_gram13_run0 : Option (Grid 12) := box17457_3_gram13_run0Rows.map Grid.ofRows
private theorem box17457_3_gram13_run0_eq : (box17457_3_gram12_left.bind (run row17457Orientation.signs 13 0x50a660a5a0757562706260526590765065207065905360526590)) = box17457_3_gram13_run0 := by decide +kernel

private theorem box17457_3_gram13_run : box17457_3_gram12_left.bind (run row17457Orientation.signs 13 0x50a660a5a0757562706260526590765065207065905360526590) = box17457_3_gram13_run0 :=
  box17457_3_gram13_run0_eq

def box17457_3_gram13 : Tree 12 := .close 13 0x50a660a5a0757562706260526590765065207065905360526590
private theorem box17457_3_gram13_checked : box17457_3_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram13_run (by decide +kernel)

private def box17457_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram12_right.bind (run row17457Orientation.signs 11 0x40314350403143504031431040534031765043506520))).map Grid.toRows)
private def box17457_3_gram14_run0 : Option (Grid 12) := box17457_3_gram14_run0Rows.map Grid.ofRows
private theorem box17457_3_gram14_run0_eq : (box17457_3_gram12_right.bind (run row17457Orientation.signs 11 0x40314350403143504031431040534031765043506520)) = box17457_3_gram14_run0 := by decide +kernel

private theorem box17457_3_gram14_run : box17457_3_gram12_right.bind (run row17457Orientation.signs 11 0x40314350403143504031431040534031765043506520) = box17457_3_gram14_run0 :=
  box17457_3_gram14_run0_eq

private def box17457_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram14_run0 0 0 3 5 (-75714940659644) false).map Grid.toRows)
private def box17457_3_gram14_left : Option (Grid 12) := box17457_3_gram14_leftRows.map Grid.ofRows
private theorem box17457_3_gram14_left_eq : splitChild? row17457Orientation.signs box17457_3_gram14_run0 0 0 3 5 (-75714940659644) false = box17457_3_gram14_left := by decide +kernel

private def box17457_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram14_run0 0 0 3 5 (-75714940659644) true).map Grid.toRows)
private def box17457_3_gram14_right : Option (Grid 12) := box17457_3_gram14_rightRows.map Grid.ofRows
private theorem box17457_3_gram14_right_eq : splitChild? row17457Orientation.signs box17457_3_gram14_run0 0 0 3 5 (-75714940659644) true = box17457_3_gram14_right := by decide +kernel

private def box17457_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram14_left.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b48193845392539143ba428091b2819281403191804250324043108193914387628091403184909180425043108695b9859853425380534053b54391434031435021505130))).map Grid.toRows)
private def box17457_3_gram15_run0 : Option (Grid 12) := box17457_3_gram15_run0Rows.map Grid.ofRows
private theorem box17457_3_gram15_run0_eq : (box17457_3_gram14_left.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b48193845392539143ba428091b2819281403191804250324043108193914387628091403184909180425043108695b9859853425380534053b54391434031435021505130)) = box17457_3_gram15_run0 := by decide +kernel

private def box17457_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram15_run0.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b481938453))).map Grid.toRows)
private def box17457_3_gram15_run32 : Option (Grid 12) := box17457_3_gram15_run32Rows.map Grid.ofRows
private theorem box17457_3_gram15_run32_eq : (box17457_3_gram15_run0.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b481938453)) = box17457_3_gram15_run32 := by decide +kernel

private def box17457_3_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram15_run32.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180))).map Grid.toRows)
private def box17457_3_gram15_run64 : Option (Grid 12) := box17457_3_gram15_run64Rows.map Grid.ofRows
private theorem box17457_3_gram15_run64_eq : (box17457_3_gram15_run32.bind (run row17457Orientation.signs 32 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180)) = box17457_3_gram15_run64 := by decide +kernel

private def box17457_3_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram15_run64.bind (run row17457Orientation.signs 3 0xb287b2969285))).map Grid.toRows)
private def box17457_3_gram15_run96 : Option (Grid 12) := box17457_3_gram15_run96Rows.map Grid.ofRows
private theorem box17457_3_gram15_run96_eq : (box17457_3_gram15_run64.bind (run row17457Orientation.signs 3 0xb287b2969285)) = box17457_3_gram15_run96 := by decide +kernel

private theorem box17457_3_gram15_run : box17457_3_gram14_left.bind (run row17457Orientation.signs 99 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b48193845392539143ba428091b2819281403191804250324043108193914387628091403184909180425043108695b9859853425380534053b54391434031435021505130) = box17457_3_gram15_run96 :=
  run_from_eq row17457Orientation.signs 32 67 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b48193845392539143ba428091b2819281403191804250324043108193914387628091403184909180425043108695b9859853425380534053b54391434031435021505130 box17457_3_gram15_run0_eq (run_from_eq row17457Orientation.signs 32 35 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b481938453 box17457_3_gram15_run32_eq (run_from_eq row17457Orientation.signs 32 3 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180 box17457_3_gram15_run64_eq (box17457_3_gram15_run96_eq)))

def box17457_3_gram15 : Tree 12 := .close 99 0xb287b296928587b2b6728762b642b981b2818690649082b7b28787b276a28762b281403182b7b287a2968795a9859485a875a8b4819384539253914387b276a29762b2819180425032404310b287a29697a587958295a985a875a8b4819384539253914397628762ba428091b2814031918042503240431097a58295a985a875a8b48193845392539143ba428091b2819281403191804250324043108193914387628091403184909180425043108695b9859853425380534053b54391434031435021505130
private theorem box17457_3_gram15_checked : box17457_3_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram15_run (by decide +kernel)

private def box17457_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram14_right.bind (run row17457Orientation.signs 18 0x82b78762b281869076508130213080536052659032503210869580959853905321505130))).map Grid.toRows)
private def box17457_3_gram16_run0 : Option (Grid 12) := box17457_3_gram16_run0Rows.map Grid.ofRows
private theorem box17457_3_gram16_run0_eq : (box17457_3_gram14_right.bind (run row17457Orientation.signs 18 0x82b78762b281869076508130213080536052659032503210869580959853905321505130)) = box17457_3_gram16_run0 := by decide +kernel

private theorem box17457_3_gram16_run : box17457_3_gram14_right.bind (run row17457Orientation.signs 18 0x82b78762b281869076508130213080536052659032503210869580959853905321505130) = box17457_3_gram16_run0 :=
  box17457_3_gram16_run0_eq

def box17457_3_gram16 : Tree 12 := .close 18 0x82b78762b281869076508130213080536052659032503210869580959853905321505130
private theorem box17457_3_gram16_checked : box17457_3_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram16_run (by decide +kernel)

def box17457_3_gram14 : Tree 12 := .split 11 0x40314350403143504031431040534031765043506520 3 5 (-75714940659644) box17457_3_gram15 box17457_3_gram16
private theorem box17457_3_gram14_checked : box17457_3_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram14_run box17457_3_gram14_left_eq box17457_3_gram14_right_eq box17457_3_gram15_checked box17457_3_gram16_checked

def box17457_3_gram12 : Tree 12 := .split 0 0x0 0 5 (90406185272195) box17457_3_gram13 box17457_3_gram14
private theorem box17457_3_gram12_checked : box17457_3_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram12_run box17457_3_gram12_left_eq box17457_3_gram12_right_eq box17457_3_gram13_checked box17457_3_gram14_checked

def box17457_3_gram8 : Tree 12 := .split 1 0x6590 3 5 (-87492275760244) box17457_3_gram9 box17457_3_gram12
private theorem box17457_3_gram8_checked : box17457_3_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram8_run box17457_3_gram8_left_eq box17457_3_gram8_right_eq box17457_3_gram9_checked box17457_3_gram12_checked

def box17457_3_gram6 : Tree 12 := .split 0 0x0 0 5 (67434296973385) box17457_3_gram7 box17457_3_gram8
private theorem box17457_3_gram6_checked : box17457_3_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_3_gram6_run box17457_3_gram6_left_eq box17457_3_gram6_right_eq box17457_3_gram7_checked box17457_3_gram8_checked

private def box17457_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram5_right.bind (run row17457Orientation.signs 12 0x539898535398985353989853539898535398985353989853))).map Grid.toRows)
private def box17457_3_gram17_run0 : Option (Grid 12) := box17457_3_gram17_run0Rows.map Grid.ofRows
private theorem box17457_3_gram17_run0_eq : (box17457_3_gram5_right.bind (run row17457Orientation.signs 12 0x539898535398985353989853539898535398985353989853)) = box17457_3_gram17_run0 := by decide +kernel

private theorem box17457_3_gram17_run : box17457_3_gram5_right.bind (run row17457Orientation.signs 12 0x539898535398985353989853539898535398985353989853) = box17457_3_gram17_run0 :=
  box17457_3_gram17_run0_eq

private def box17457_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram17_run0 0 0 0 5 (67434296973385) false).map Grid.toRows)
private def box17457_3_gram17_left : Option (Grid 12) := box17457_3_gram17_leftRows.map Grid.ofRows
private theorem box17457_3_gram17_left_eq : splitChild? row17457Orientation.signs box17457_3_gram17_run0 0 0 0 5 (67434296973385) false = box17457_3_gram17_left := by decide +kernel

private def box17457_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram17_run0 0 0 0 5 (67434296973385) true).map Grid.toRows)
private def box17457_3_gram17_right : Option (Grid 12) := box17457_3_gram17_rightRows.map Grid.ofRows
private theorem box17457_3_gram17_right_eq : splitChild? row17457Orientation.signs box17457_3_gram17_run0 0 0 0 5 (67434296973385) true = box17457_3_gram17_right := by decide +kernel

private def box17457_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram17_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_3_gram18_run0 : Option (Grid 12) := box17457_3_gram18_run0Rows.map Grid.ofRows
private theorem box17457_3_gram18_run0_eq : (box17457_3_gram17_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_3_gram18_run0 := by decide +kernel

private theorem box17457_3_gram18_run : box17457_3_gram17_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_3_gram18_run0 :=
  box17457_3_gram18_run0_eq

def box17457_3_gram18 : Tree 12 := .close 2 0x60526590
private theorem box17457_3_gram18_checked : box17457_3_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram18_run (by decide +kernel)

private def box17457_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram17_right.bind (run row17457Orientation.signs 28 0x87b287628652b28182b7b2878762b28186906590765081302130321090838053605265902130321053988695809598539053215051306520))).map Grid.toRows)
private def box17457_3_gram19_run0 : Option (Grid 12) := box17457_3_gram19_run0Rows.map Grid.ofRows
private theorem box17457_3_gram19_run0_eq : (box17457_3_gram17_right.bind (run row17457Orientation.signs 28 0x87b287628652b28182b7b2878762b28186906590765081302130321090838053605265902130321053988695809598539053215051306520)) = box17457_3_gram19_run0 := by decide +kernel

private theorem box17457_3_gram19_run : box17457_3_gram17_right.bind (run row17457Orientation.signs 28 0x87b287628652b28182b7b2878762b28186906590765081302130321090838053605265902130321053988695809598539053215051306520) = box17457_3_gram19_run0 :=
  box17457_3_gram19_run0_eq

def box17457_3_gram19 : Tree 12 := .close 28 0x87b287628652b28182b7b2878762b28186906590765081302130321090838053605265902130321053988695809598539053215051306520
private theorem box17457_3_gram19_checked : box17457_3_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram19_run (by decide +kernel)

def box17457_3_gram17 : Tree 12 := .split 12 0x539898535398985353989853539898535398985353989853 0 5 (67434296973385) box17457_3_gram18 box17457_3_gram19
private theorem box17457_3_gram17_checked : box17457_3_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram17_run box17457_3_gram17_left_eq box17457_3_gram17_right_eq box17457_3_gram18_checked box17457_3_gram19_checked

def box17457_3_gram5 : Tree 12 := .split 1 0x7052 3 5 (-63937605559043) box17457_3_gram6 box17457_3_gram17
private theorem box17457_3_gram5_checked : box17457_3_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_3_gram5_run box17457_3_gram5_left_eq box17457_3_gram5_right_eq box17457_3_gram6_checked box17457_3_gram17_checked

private def box17457_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590))).map Grid.toRows)
private def box17457_3_gram20_run0 : Option (Grid 12) := box17457_3_gram20_run0Rows.map Grid.ofRows
private theorem box17457_3_gram20_run0_eq : (box17457_3_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590)) = box17457_3_gram20_run0 := by decide +kernel

private theorem box17457_3_gram20_run : box17457_3_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590) = box17457_3_gram20_run0 :=
  box17457_3_gram20_run0_eq

private def box17457_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram20_run0 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box17457_3_gram20_left : Option (Grid 12) := box17457_3_gram20_leftRows.map Grid.ofRows
private theorem box17457_3_gram20_left_eq : splitChild? row17457Orientation.signs box17457_3_gram20_run0 0 0 3 5 (-63937605559043) false = box17457_3_gram20_left := by decide +kernel

private def box17457_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram20_run0 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box17457_3_gram20_right : Option (Grid 12) := box17457_3_gram20_rightRows.map Grid.ofRows
private theorem box17457_3_gram20_right_eq : splitChild? row17457Orientation.signs box17457_3_gram20_run0 0 0 3 5 (-63937605559043) true = box17457_3_gram20_right := by decide +kernel

private def box17457_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram20_left.bind (run row17457Orientation.signs 12 0x504340314310b28740314310403143104253405340314310))).map Grid.toRows)
private def box17457_3_gram21_run0 : Option (Grid 12) := box17457_3_gram21_run0Rows.map Grid.ofRows
private theorem box17457_3_gram21_run0_eq : (box17457_3_gram20_left.bind (run row17457Orientation.signs 12 0x504340314310b28740314310403143104253405340314310)) = box17457_3_gram21_run0 := by decide +kernel

private theorem box17457_3_gram21_run : box17457_3_gram20_left.bind (run row17457Orientation.signs 12 0x504340314310b28740314310403143104253405340314310) = box17457_3_gram21_run0 :=
  box17457_3_gram21_run0_eq

private def box17457_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram21_run0 0 0 0 5 (133116180605277) false).map Grid.toRows)
private def box17457_3_gram21_left : Option (Grid 12) := box17457_3_gram21_leftRows.map Grid.ofRows
private theorem box17457_3_gram21_left_eq : splitChild? row17457Orientation.signs box17457_3_gram21_run0 0 0 0 5 (133116180605277) false = box17457_3_gram21_left := by decide +kernel

private def box17457_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_3_gram21_run0 0 0 0 5 (133116180605277) true).map Grid.toRows)
private def box17457_3_gram21_right : Option (Grid 12) := box17457_3_gram21_rightRows.map Grid.ofRows
private theorem box17457_3_gram21_right_eq : splitChild? row17457Orientation.signs box17457_3_gram21_run0 0 0 0 5 (133116180605277) true = box17457_3_gram21_right := by decide +kernel

private def box17457_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram21_left.bind (run row17457Orientation.signs 32 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b2878695b98598538053b5439143904387b2813280914031b3216590425032405140214053104310b287b0549143904387b27052b281403142502150514051304310))).map Grid.toRows)
private def box17457_3_gram22_run0 : Option (Grid 12) := box17457_3_gram22_run0Rows.map Grid.ofRows
private theorem box17457_3_gram22_run0_eq : (box17457_3_gram21_left.bind (run row17457Orientation.signs 32 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b2878695b98598538053b5439143904387b2813280914031b3216590425032405140214053104310b287b0549143904387b27052b281403142502150514051304310)) = box17457_3_gram22_run0 := by decide +kernel

private def box17457_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram22_run0.bind (run row17457Orientation.signs 32 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b287))).map Grid.toRows)
private def box17457_3_gram22_run32 : Option (Grid 12) := box17457_3_gram22_run32Rows.map Grid.ofRows
private theorem box17457_3_gram22_run32_eq : (box17457_3_gram22_run0.bind (run row17457Orientation.signs 32 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b287)) = box17457_3_gram22_run32 := by decide +kernel

private def box17457_3_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram22_run32.bind (run row17457Orientation.signs 12 0x80b780b6b086876286b0b690b950b0868695b09498538053))).map Grid.toRows)
private def box17457_3_gram22_run64 : Option (Grid 12) := box17457_3_gram22_run64Rows.map Grid.ofRows
private theorem box17457_3_gram22_run64_eq : (box17457_3_gram22_run32.bind (run row17457Orientation.signs 12 0x80b780b6b086876286b0b690b950b0868695b09498538053)) = box17457_3_gram22_run64 := by decide +kernel

private theorem box17457_3_gram22_run : box17457_3_gram21_left.bind (run row17457Orientation.signs 76 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b2878695b98598538053b5439143904387b2813280914031b3216590425032405140214053104310b287b0549143904387b27052b281403142502150514051304310) = box17457_3_gram22_run64 :=
  run_from_eq row17457Orientation.signs 32 44 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b2878695b98598538053b5439143904387b2813280914031b3216590425032405140214053104310b287b0549143904387b27052b281403142502150514051304310 box17457_3_gram22_run0_eq (run_from_eq row17457Orientation.signs 32 12 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b287 box17457_3_gram22_run32_eq (box17457_3_gram22_run64_eq))

def box17457_3_gram22 : Tree 12 := .close 76 0x80b780b6b086876286b0b690b950b0868695b09498538053b672b281869076505310b287b09698538053b943904387b2b672b6428132b0918091b981b2814031b3216590649091807650425032405140214053104310b2878695b98598538053b5439143904387b2813280914031b3216590425032405140214053104310b287b0549143904387b27052b281403142502150514051304310
private theorem box17457_3_gram22_checked : box17457_3_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box17457_3_gram22_run (by decide +kernel)

private def box17457_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram21_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_3_gram23_run0 : Option (Grid 12) := box17457_3_gram23_run0Rows.map Grid.ofRows
private theorem box17457_3_gram23_run0_eq : (box17457_3_gram21_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_3_gram23_run0 := by decide +kernel

private theorem box17457_3_gram23_run : box17457_3_gram21_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_3_gram23_run0 :=
  box17457_3_gram23_run0_eq

def box17457_3_gram23 : Tree 12 := .close 1 0x4350
private theorem box17457_3_gram23_checked : box17457_3_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram23_run (by decide +kernel)

def box17457_3_gram21 : Tree 12 := .split 12 0x504340314310b28740314310403143104253405340314310 0 5 (133116180605277) box17457_3_gram22 box17457_3_gram23
private theorem box17457_3_gram21_checked : box17457_3_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box17457_3_gram21_run box17457_3_gram21_left_eq box17457_3_gram21_right_eq box17457_3_gram22_checked box17457_3_gram23_checked

private def box17457_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram20_right.bind (run row17457Orientation.signs 32 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b18091b281403184909180218043105398b9858193985380534053b543914340313280918043105398985380534053b08240312130431053988695985340314310))).map Grid.toRows)
private def box17457_3_gram24_run0 : Option (Grid 12) := box17457_3_gram24_run0Rows.map Grid.ofRows
private theorem box17457_3_gram24_run0_eq : (box17457_3_gram20_right.bind (run row17457Orientation.signs 32 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b18091b281403184909180218043105398b9858193985380534053b543914340313280918043105398985380534053b08240312130431053988695985340314310)) = box17457_3_gram24_run0 := by decide +kernel

private def box17457_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram24_run0.bind (run row17457Orientation.signs 32 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b1))).map Grid.toRows)
private def box17457_3_gram24_run32 : Option (Grid 12) := box17457_3_gram24_run32Rows.map Grid.ofRows
private theorem box17457_3_gram24_run32_eq : (box17457_3_gram24_run0.bind (run row17457Orientation.signs 32 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b1)) = box17457_3_gram24_run32 := by decide +kernel

private def box17457_3_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_3_gram24_run32.bind (run row17457Orientation.signs 24 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b2878295))).map Grid.toRows)
private def box17457_3_gram24_run64 : Option (Grid 12) := box17457_3_gram24_run64Rows.map Grid.ofRows
private theorem box17457_3_gram24_run64_eq : (box17457_3_gram24_run32.bind (run row17457Orientation.signs 24 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b2878295)) = box17457_3_gram24_run64 := by decide +kernel

private theorem box17457_3_gram24_run : box17457_3_gram20_right.bind (run row17457Orientation.signs 88 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b18091b281403184909180218043105398b9858193985380534053b543914340313280918043105398985380534053b08240312130431053988695985340314310) = box17457_3_gram24_run64 :=
  run_from_eq row17457Orientation.signs 32 56 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b18091b281403184909180218043105398b9858193985380534053b543914340313280918043105398985380534053b08240312130431053988695985340314310 box17457_3_gram24_run0_eq (run_from_eq row17457Orientation.signs 32 24 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b1 box17457_3_gram24_run32_eq (box17457_3_gram24_run64_eq))

def box17457_3_gram24 : Tree 12 := .close 88 0xb67276b0b6907680b086b09480534053904387b270b2b6727052b6428091b981b28186906490218043105398b28782959485b09481939853845392534253805340539143504387b2b981b28192819031403191802180324043105398b2879485819398538453425380534053914342b18091b281403184909180218043105398b9858193985380534053b543914340313280918043105398985380534053b08240312130431053988695985340314310
private theorem box17457_3_gram24_checked : box17457_3_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_3_gram24_run (by decide +kernel)

def box17457_3_gram20 : Tree 12 := .split 3 0x76a540956590 3 5 (-63937605559043) box17457_3_gram21 box17457_3_gram24
private theorem box17457_3_gram20_checked : box17457_3_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram20_run box17457_3_gram20_left_eq box17457_3_gram20_right_eq box17457_3_gram21_checked box17457_3_gram24_checked

def box17457_3_gram4 : Tree 12 := .split 0 0x0 0 5 (113378073571005) box17457_3_gram5 box17457_3_gram20
private theorem box17457_3_gram4_checked : box17457_3_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_3_gram4_run box17457_3_gram4_left_eq box17457_3_gram4_right_eq box17457_3_gram5_checked box17457_3_gram20_checked

def box17457_3_gram0 : Tree 12 := .split 2 0x97a5a094 3 5 (-111046945961444) box17457_3_gram1 box17457_3_gram4
private theorem box17457_3_gram0_checked : box17457_3_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_3_start = true :=
  Tree.checkToFrom_split_eq box17457_3_gram0_run box17457_3_gram0_left_eq box17457_3_gram0_right_eq box17457_3_gram1_checked box17457_3_gram4_checked

def box17457_3 : CoherenceTree 12 := .box box17457_3_gram0

theorem box17457_3_checked : box17457_3.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17457_3_gram0)
    box17457_3_start_eq box17457_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
