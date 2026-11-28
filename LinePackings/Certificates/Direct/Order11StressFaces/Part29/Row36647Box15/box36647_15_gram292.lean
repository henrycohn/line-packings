module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram272_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564))).map Grid.toRows)
private def box36647_15_gram292_run0 : Option (Grid 11) := box36647_15_gram292_run0Rows.map Grid.ofRows
private theorem box36647_15_gram292_run0_eq : (box36647_15_gram272_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564)) = box36647_15_gram292_run0 := by decide +kernel

private theorem box36647_15_gram292_run : box36647_15_gram272_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564) = box36647_15_gram292_run0 :=
  box36647_15_gram292_run0_eq

private def box36647_15_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram292_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram292_left : Option (Grid 11) := box36647_15_gram292_leftRows.map Grid.ofRows
private theorem box36647_15_gram292_left_eq : splitChild? row36647Orientation.signs box36647_15_gram292_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram292_left := by decide +kernel

private def box36647_15_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram292_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram292_right : Option (Grid 11) := box36647_15_gram292_rightRows.map Grid.ofRows
private theorem box36647_15_gram292_right_eq : splitChild? row36647Orientation.signs box36647_15_gram292_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram292_right := by decide +kernel

private def box36647_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram292_left.bind (run row36647Orientation.signs 8 0x904150424051502142a6a465216586946154))).map Grid.toRows)
private def box36647_15_gram293_run0 : Option (Grid 11) := box36647_15_gram293_run0Rows.map Grid.ofRows
private theorem box36647_15_gram293_run0_eq : (box36647_15_gram292_left.bind (run row36647Orientation.signs 8 0x904150424051502142a6a465216586946154)) = box36647_15_gram293_run0 := by decide +kernel

private def box36647_15_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram293_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_15_gram293_run8 : Option (Grid 11) := box36647_15_gram293_run8Rows.map Grid.ofRows
private theorem box36647_15_gram293_run8_eq : (box36647_15_gram293_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_15_gram293_run8 := by decide +kernel

private theorem box36647_15_gram293_run : box36647_15_gram292_left.bind (run row36647Orientation.signs 9 0x904150424051502142a6a465216586946154) = box36647_15_gram293_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x904150424051502142a6a465216586946154 box36647_15_gram293_run0_eq (box36647_15_gram293_run8_eq)

private def box36647_15_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram293_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram293_left : Option (Grid 11) := box36647_15_gram293_leftRows.map Grid.ofRows
private theorem box36647_15_gram293_left_eq : splitChild? row36647Orientation.signs box36647_15_gram293_run8 0 0 5 6 (90587810997658) false = box36647_15_gram293_left := by decide +kernel

private def box36647_15_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram293_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram293_right : Option (Grid 11) := box36647_15_gram293_rightRows.map Grid.ofRows
private theorem box36647_15_gram293_right_eq : splitChild? row36647Orientation.signs box36647_15_gram293_run8 0 0 5 6 (90587810997658) true = box36647_15_gram293_right := by decide +kernel

private def box36647_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram293_left.bind (run row36647Orientation.signs 5 0x7495a265716595646152))).map Grid.toRows)
private def box36647_15_gram294_run0 : Option (Grid 11) := box36647_15_gram294_run0Rows.map Grid.ofRows
private theorem box36647_15_gram294_run0_eq : (box36647_15_gram293_left.bind (run row36647Orientation.signs 5 0x7495a265716595646152)) = box36647_15_gram294_run0 := by decide +kernel

private theorem box36647_15_gram294_run : box36647_15_gram293_left.bind (run row36647Orientation.signs 5 0x7495a265716595646152) = box36647_15_gram294_run0 :=
  box36647_15_gram294_run0_eq

private def box36647_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram294_run0 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram294_left : Option (Grid 11) := box36647_15_gram294_leftRows.map Grid.ofRows
private theorem box36647_15_gram294_left_eq : splitChild? row36647Orientation.signs box36647_15_gram294_run0 0 0 4 5 (72169850332888) false = box36647_15_gram294_left := by decide +kernel

private def box36647_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram294_run0 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram294_right : Option (Grid 11) := box36647_15_gram294_rightRows.map Grid.ofRows
private theorem box36647_15_gram294_right_eq : splitChild? row36647Orientation.signs box36647_15_gram294_run0 0 0 4 5 (72169850332888) true = box36647_15_gram294_right := by decide +kernel

private def box36647_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram294_left.bind (run row36647Orientation.signs 8 0x86a4725491544051502142a67495a4652165956481546154))).map Grid.toRows)
private def box36647_15_gram295_run0 : Option (Grid 11) := box36647_15_gram295_run0Rows.map Grid.ofRows
private theorem box36647_15_gram295_run0_eq : (box36647_15_gram294_left.bind (run row36647Orientation.signs 8 0x86a4725491544051502142a67495a4652165956481546154)) = box36647_15_gram295_run0 := by decide +kernel

private def box36647_15_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram295_run0.bind (run row36647Orientation.signs 4 0x86a4725491544051))).map Grid.toRows)
private def box36647_15_gram295_run8 : Option (Grid 11) := box36647_15_gram295_run8Rows.map Grid.ofRows
private theorem box36647_15_gram295_run8_eq : (box36647_15_gram295_run0.bind (run row36647Orientation.signs 4 0x86a4725491544051)) = box36647_15_gram295_run8 := by decide +kernel

private theorem box36647_15_gram295_run : box36647_15_gram294_left.bind (run row36647Orientation.signs 12 0x86a4725491544051502142a67495a4652165956481546154) = box36647_15_gram295_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x86a4725491544051502142a67495a4652165956481546154 box36647_15_gram295_run0_eq (box36647_15_gram295_run8_eq)

private def box36647_15_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram295_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram295_left : Option (Grid 11) := box36647_15_gram295_leftRows.map Grid.ofRows
private theorem box36647_15_gram295_left_eq : splitChild? row36647Orientation.signs box36647_15_gram295_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram295_left := by decide +kernel

private def box36647_15_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram295_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram295_right : Option (Grid 11) := box36647_15_gram295_rightRows.map Grid.ofRows
private theorem box36647_15_gram295_right_eq : splitChild? row36647Orientation.signs box36647_15_gram295_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram295_right := by decide +kernel

private def box36647_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram295_left.bind (run row36647Orientation.signs 8 0x21707120721072547154215470838742804181a982a642a67495a465a1658694a964986495646154))).map Grid.toRows)
private def box36647_15_gram296_run0 : Option (Grid 11) := box36647_15_gram296_run0Rows.map Grid.ofRows
private theorem box36647_15_gram296_run0_eq : (box36647_15_gram295_left.bind (run row36647Orientation.signs 8 0x21707120721072547154215470838742804181a982a642a67495a465a1658694a964986495646154)) = box36647_15_gram296_run0 := by decide +kernel

private def box36647_15_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram296_run0.bind (run row36647Orientation.signs 8 0x21707120721072547154215470838742804181a982a642a6))).map Grid.toRows)
private def box36647_15_gram296_run8 : Option (Grid 11) := box36647_15_gram296_run8Rows.map Grid.ofRows
private theorem box36647_15_gram296_run8_eq : (box36647_15_gram296_run0.bind (run row36647Orientation.signs 8 0x21707120721072547154215470838742804181a982a642a6)) = box36647_15_gram296_run8 := by decide +kernel

private def box36647_15_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram296_run8.bind (run row36647Orientation.signs 4 0x2170712072107254))).map Grid.toRows)
private def box36647_15_gram296_run16 : Option (Grid 11) := box36647_15_gram296_run16Rows.map Grid.ofRows
private theorem box36647_15_gram296_run16_eq : (box36647_15_gram296_run8.bind (run row36647Orientation.signs 4 0x2170712072107254)) = box36647_15_gram296_run16 := by decide +kernel

private theorem box36647_15_gram296_run : box36647_15_gram295_left.bind (run row36647Orientation.signs 20 0x21707120721072547154215470838742804181a982a642a67495a465a1658694a964986495646154) = box36647_15_gram296_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x21707120721072547154215470838742804181a982a642a67495a465a1658694a964986495646154 box36647_15_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x21707120721072547154215470838742804181a982a642a6 box36647_15_gram296_run8_eq (box36647_15_gram296_run16_eq))

def box36647_15_gram296 : Tree 11 := .close 20 0x21707120721072547154215470838742804181a982a642a67495a465a1658694a964986495646154
private theorem box36647_15_gram296_checked : box36647_15_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram295_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram296_run (by decide +kernel)

private def box36647_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram295_right.bind (run row36647Orientation.signs 8 0x72107254715470838742804181a982a642a67495a465a165a96498649564))).map Grid.toRows)
private def box36647_15_gram297_run0 : Option (Grid 11) := box36647_15_gram297_run0Rows.map Grid.ofRows
private theorem box36647_15_gram297_run0_eq : (box36647_15_gram295_right.bind (run row36647Orientation.signs 8 0x72107254715470838742804181a982a642a67495a465a165a96498649564)) = box36647_15_gram297_run0 := by decide +kernel

private def box36647_15_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram297_run0.bind (run row36647Orientation.signs 7 0x72107254715470838742804181a9))).map Grid.toRows)
private def box36647_15_gram297_run8 : Option (Grid 11) := box36647_15_gram297_run8Rows.map Grid.ofRows
private theorem box36647_15_gram297_run8_eq : (box36647_15_gram297_run0.bind (run row36647Orientation.signs 7 0x72107254715470838742804181a9)) = box36647_15_gram297_run8 := by decide +kernel

private theorem box36647_15_gram297_run : box36647_15_gram295_right.bind (run row36647Orientation.signs 15 0x72107254715470838742804181a982a642a67495a465a165a96498649564) = box36647_15_gram297_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x72107254715470838742804181a982a642a67495a465a165a96498649564 box36647_15_gram297_run0_eq (box36647_15_gram297_run8_eq)

def box36647_15_gram297 : Tree 11 := .close 15 0x72107254715470838742804181a982a642a67495a465a165a96498649564
private theorem box36647_15_gram297_checked : box36647_15_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram297_run (by decide +kernel)

def box36647_15_gram295 : Tree 11 := .split 12 0x86a4725491544051502142a67495a4652165956481546154 4 6 (-194956254764688) box36647_15_gram296 box36647_15_gram297
private theorem box36647_15_gram295_checked : box36647_15_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram295_run box36647_15_gram295_left_eq box36647_15_gram295_right_eq box36647_15_gram296_checked box36647_15_gram297_checked

private def box36647_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram294_right.bind (run row36647Orientation.signs 8 0x72a5a765a7614051504276914051502186a491547154215442a67495a465a1659564765461544251))).map Grid.toRows)
private def box36647_15_gram298_run0 : Option (Grid 11) := box36647_15_gram298_run0Rows.map Grid.ofRows
private theorem box36647_15_gram298_run0_eq : (box36647_15_gram294_right.bind (run row36647Orientation.signs 8 0x72a5a765a7614051504276914051502186a491547154215442a67495a465a1659564765461544251)) = box36647_15_gram298_run0 := by decide +kernel

private def box36647_15_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram298_run0.bind (run row36647Orientation.signs 8 0x72a5a765a7614051504276914051502186a4915471542154))).map Grid.toRows)
private def box36647_15_gram298_run8 : Option (Grid 11) := box36647_15_gram298_run8Rows.map Grid.ofRows
private theorem box36647_15_gram298_run8_eq : (box36647_15_gram298_run0.bind (run row36647Orientation.signs 8 0x72a5a765a7614051504276914051502186a4915471542154)) = box36647_15_gram298_run8 := by decide +kernel

private def box36647_15_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram298_run8.bind (run row36647Orientation.signs 4 0x72a5a765a7614051))).map Grid.toRows)
private def box36647_15_gram298_run16 : Option (Grid 11) := box36647_15_gram298_run16Rows.map Grid.ofRows
private theorem box36647_15_gram298_run16_eq : (box36647_15_gram298_run8.bind (run row36647Orientation.signs 4 0x72a5a765a7614051)) = box36647_15_gram298_run16 := by decide +kernel

private theorem box36647_15_gram298_run : box36647_15_gram294_right.bind (run row36647Orientation.signs 20 0x72a5a765a7614051504276914051502186a491547154215442a67495a465a1659564765461544251) = box36647_15_gram298_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x72a5a765a7614051504276914051502186a491547154215442a67495a465a1659564765461544251 box36647_15_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x72a5a765a7614051504276914051502186a4915471542154 box36647_15_gram298_run8_eq (box36647_15_gram298_run16_eq))

private def box36647_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram298_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram298_left : Option (Grid 11) := box36647_15_gram298_leftRows.map Grid.ofRows
private theorem box36647_15_gram298_left_eq : splitChild? row36647Orientation.signs box36647_15_gram298_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram298_left := by decide +kernel

private def box36647_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram298_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram298_right : Option (Grid 11) := box36647_15_gram298_rightRows.map Grid.ofRows
private theorem box36647_15_gram298_right_eq : splitChild? row36647Orientation.signs box36647_15_gram298_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram298_right := by decide +kernel

private def box36647_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram298_left.bind (run row36647Orientation.signs 8 0x2170712072107154708387427042804181a982a642a67495a4658694a96498649564))).map Grid.toRows)
private def box36647_15_gram299_run0 : Option (Grid 11) := box36647_15_gram299_run0Rows.map Grid.ofRows
private theorem box36647_15_gram299_run0_eq : (box36647_15_gram298_left.bind (run row36647Orientation.signs 8 0x2170712072107154708387427042804181a982a642a67495a4658694a96498649564)) = box36647_15_gram299_run0 := by decide +kernel

private def box36647_15_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram299_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708387427042804181a9))).map Grid.toRows)
private def box36647_15_gram299_run8 : Option (Grid 11) := box36647_15_gram299_run8Rows.map Grid.ofRows
private theorem box36647_15_gram299_run8_eq : (box36647_15_gram299_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708387427042804181a9)) = box36647_15_gram299_run8 := by decide +kernel

private def box36647_15_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram299_run8.bind (run row36647Orientation.signs 1 0x2170))).map Grid.toRows)
private def box36647_15_gram299_run16 : Option (Grid 11) := box36647_15_gram299_run16Rows.map Grid.ofRows
private theorem box36647_15_gram299_run16_eq : (box36647_15_gram299_run8.bind (run row36647Orientation.signs 1 0x2170)) = box36647_15_gram299_run16 := by decide +kernel

private theorem box36647_15_gram299_run : box36647_15_gram298_left.bind (run row36647Orientation.signs 17 0x2170712072107154708387427042804181a982a642a67495a4658694a96498649564) = box36647_15_gram299_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x2170712072107154708387427042804181a982a642a67495a4658694a96498649564 box36647_15_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x2170712072107154708387427042804181a9 box36647_15_gram299_run8_eq (box36647_15_gram299_run16_eq))

def box36647_15_gram299 : Tree 11 := .close 17 0x2170712072107154708387427042804181a982a642a67495a4658694a96498649564
private theorem box36647_15_gram299_checked : box36647_15_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram298_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram299_run (by decide +kernel)

private def box36647_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram298_right.bind (run row36647Orientation.signs 8 0x40a88073a062a0526052874270428041502181a982a642a67495a4652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram300_run0 : Option (Grid 11) := box36647_15_gram300_run0Rows.map Grid.ofRows
private theorem box36647_15_gram300_run0_eq : (box36647_15_gram298_right.bind (run row36647Orientation.signs 8 0x40a88073a062a0526052874270428041502181a982a642a67495a4652165a964986495646154)) = box36647_15_gram300_run0 := by decide +kernel

private def box36647_15_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram300_run0.bind (run row36647Orientation.signs 8 0x40a88073a062a0526052874270428041502181a982a6))).map Grid.toRows)
private def box36647_15_gram300_run8 : Option (Grid 11) := box36647_15_gram300_run8Rows.map Grid.ofRows
private theorem box36647_15_gram300_run8_eq : (box36647_15_gram300_run0.bind (run row36647Orientation.signs 8 0x40a88073a062a0526052874270428041502181a982a6)) = box36647_15_gram300_run8 := by decide +kernel

private def box36647_15_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram300_run8.bind (run row36647Orientation.signs 3 0x40a88073a062))).map Grid.toRows)
private def box36647_15_gram300_run16 : Option (Grid 11) := box36647_15_gram300_run16Rows.map Grid.ofRows
private theorem box36647_15_gram300_run16_eq : (box36647_15_gram300_run8.bind (run row36647Orientation.signs 3 0x40a88073a062)) = box36647_15_gram300_run16 := by decide +kernel

private theorem box36647_15_gram300_run : box36647_15_gram298_right.bind (run row36647Orientation.signs 19 0x40a88073a062a0526052874270428041502181a982a642a67495a4652165a964986495646154) = box36647_15_gram300_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a88073a062a0526052874270428041502181a982a642a67495a4652165a964986495646154 box36647_15_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a88073a062a0526052874270428041502181a982a6 box36647_15_gram300_run8_eq (box36647_15_gram300_run16_eq))

def box36647_15_gram300 : Tree 11 := .close 19 0x40a88073a062a0526052874270428041502181a982a642a67495a4652165a964986495646154
private theorem box36647_15_gram300_checked : box36647_15_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram300_run (by decide +kernel)

def box36647_15_gram298 : Tree 11 := .split 20 0x72a5a765a7614051504276914051502186a491547154215442a67495a465a1659564765461544251 4 6 (-194956254764688) box36647_15_gram299 box36647_15_gram300
private theorem box36647_15_gram298_checked : box36647_15_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram298_run box36647_15_gram298_left_eq box36647_15_gram298_right_eq box36647_15_gram299_checked box36647_15_gram300_checked

def box36647_15_gram294 : Tree 11 := .split 5 0x7495a265716595646152 4 5 (72169850332888) box36647_15_gram295 box36647_15_gram298
private theorem box36647_15_gram294_checked : box36647_15_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram294_run box36647_15_gram294_left_eq box36647_15_gram294_right_eq box36647_15_gram295_checked box36647_15_gram298_checked

private def box36647_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram293_right.bind (run row36647Orientation.signs 7 0x7495a2654265716595646152a052))).map Grid.toRows)
private def box36647_15_gram301_run0 : Option (Grid 11) := box36647_15_gram301_run0Rows.map Grid.ofRows
private theorem box36647_15_gram301_run0_eq : (box36647_15_gram293_right.bind (run row36647Orientation.signs 7 0x7495a2654265716595646152a052)) = box36647_15_gram301_run0 := by decide +kernel

private theorem box36647_15_gram301_run : box36647_15_gram293_right.bind (run row36647Orientation.signs 7 0x7495a2654265716595646152a052) = box36647_15_gram301_run0 :=
  box36647_15_gram301_run0_eq

private def box36647_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram301_run0 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram301_left : Option (Grid 11) := box36647_15_gram301_leftRows.map Grid.ofRows
private theorem box36647_15_gram301_left_eq : splitChild? row36647Orientation.signs box36647_15_gram301_run0 0 0 4 5 (72169850332888) false = box36647_15_gram301_left := by decide +kernel

private def box36647_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram301_run0 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram301_right : Option (Grid 11) := box36647_15_gram301_rightRows.map Grid.ofRows
private theorem box36647_15_gram301_right_eq : splitChild? row36647Orientation.signs box36647_15_gram301_run0 0 0 4 5 (72169850332888) true = box36647_15_gram301_right := by decide +kernel

private def box36647_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram301_left.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a67495a465a16595648254815461544251))).map Grid.toRows)
private def box36647_15_gram302_run0 : Option (Grid 11) := box36647_15_gram302_run0Rows.map Grid.ofRows
private theorem box36647_15_gram302_run0_eq : (box36647_15_gram301_left.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a67495a465a16595648254815461544251)) = box36647_15_gram302_run0 := by decide +kernel

private def box36647_15_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_run0.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a6))).map Grid.toRows)
private def box36647_15_gram302_run8 : Option (Grid 11) := box36647_15_gram302_run8Rows.map Grid.ofRows
private theorem box36647_15_gram302_run8_eq : (box36647_15_gram302_run0.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a6)) = box36647_15_gram302_run8 := by decide +kernel

private def box36647_15_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_run8.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452))).map Grid.toRows)
private def box36647_15_gram302_run16 : Option (Grid 11) := box36647_15_gram302_run16Rows.map Grid.ofRows
private theorem box36647_15_gram302_run16_eq : (box36647_15_gram302_run8.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452)) = box36647_15_gram302_run16 := by decide +kernel

private def box36647_15_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_run16.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a9))).map Grid.toRows)
private def box36647_15_gram302_run24 : Option (Grid 11) := box36647_15_gram302_run24Rows.map Grid.ofRows
private theorem box36647_15_gram302_run24_eq : (box36647_15_gram302_run16.bind (run row36647Orientation.signs 8 0x708350614051804150212154a452605287424051502181a9)) = box36647_15_gram302_run24 := by decide +kernel

private def box36647_15_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_run24.bind (run row36647Orientation.signs 4 0x7083506140518041))).map Grid.toRows)
private def box36647_15_gram302_run32 : Option (Grid 11) := box36647_15_gram302_run32Rows.map Grid.ofRows
private theorem box36647_15_gram302_run32_eq : (box36647_15_gram302_run24.bind (run row36647Orientation.signs 4 0x7083506140518041)) = box36647_15_gram302_run32 := by decide +kernel

private theorem box36647_15_gram302_run : box36647_15_gram301_left.bind (run row36647Orientation.signs 36 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a67495a465a16595648254815461544251) = box36647_15_gram302_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a67495a465a16595648254815461544251 box36647_15_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a6 box36647_15_gram302_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452 box36647_15_gram302_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x708350614051804150212154a452605287424051502181a9 box36647_15_gram302_run24_eq (box36647_15_gram302_run32_eq))))

private def box36647_15_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram302_run32 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram302_left : Option (Grid 11) := box36647_15_gram302_leftRows.map Grid.ofRows
private theorem box36647_15_gram302_left_eq : splitChild? row36647Orientation.signs box36647_15_gram302_run32 0 0 4 6 (-194956254764688) false = box36647_15_gram302_left := by decide +kernel

private def box36647_15_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram302_run32 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram302_right : Option (Grid 11) := box36647_15_gram302_rightRows.map Grid.ofRows
private theorem box36647_15_gram302_right_eq : splitChild? row36647Orientation.signs box36647_15_gram302_run32 0 0 4 6 (-194956254764688) true = box36647_15_gram302_right := by decide +kernel

private def box36647_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874282a6749586949564))).map Grid.toRows)
private def box36647_15_gram303_run0 : Option (Grid 11) := box36647_15_gram303_run0Rows.map Grid.ofRows
private theorem box36647_15_gram303_run0_eq : (box36647_15_gram302_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874282a6749586949564)) = box36647_15_gram303_run0 := by decide +kernel

private def box36647_15_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram303_run0.bind (run row36647Orientation.signs 2 0x721072a5))).map Grid.toRows)
private def box36647_15_gram303_run8 : Option (Grid 11) := box36647_15_gram303_run8Rows.map Grid.ofRows
private theorem box36647_15_gram303_run8_eq : (box36647_15_gram303_run0.bind (run row36647Orientation.signs 2 0x721072a5)) = box36647_15_gram303_run8 := by decide +kernel

private theorem box36647_15_gram303_run : box36647_15_gram302_left.bind (run row36647Orientation.signs 10 0x721072a571547083a742874282a6749586949564) = box36647_15_gram303_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x721072a571547083a742874282a6749586949564 box36647_15_gram303_run0_eq (box36647_15_gram303_run8_eq)

def box36647_15_gram303 : Tree 11 := .close 10 0x721072a571547083a742874282a6749586949564
private theorem box36647_15_gram303_checked : box36647_15_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram302_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram303_run (by decide +kernel)

private def box36647_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram302_right.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495a465a16586a4986495646154a7917120))).map Grid.toRows)
private def box36647_15_gram304_run0 : Option (Grid 11) := box36647_15_gram304_run0Rows.map Grid.ofRows
private theorem box36647_15_gram304_run0_eq : (box36647_15_gram302_right.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495a465a16586a4986495646154a7917120)) = box36647_15_gram304_run0 := by decide +kernel

private def box36647_15_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram304_run0.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495))).map Grid.toRows)
private def box36647_15_gram304_run8 : Option (Grid 11) := box36647_15_gram304_run8Rows.map Grid.ofRows
private theorem box36647_15_gram304_run8_eq : (box36647_15_gram304_run0.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495)) = box36647_15_gram304_run8 := by decide +kernel

private def box36647_15_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram304_run8.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a4526052874270424051))).map Grid.toRows)
private def box36647_15_gram304_run16 : Option (Grid 11) := box36647_15_gram304_run16Rows.map Grid.ofRows
private theorem box36647_15_gram304_run16_eq : (box36647_15_gram304_run8.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083807374924072a4526052874270424051)) = box36647_15_gram304_run16 := by decide +kernel

private def box36647_15_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram304_run16.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083))).map Grid.toRows)
private def box36647_15_gram304_run24 : Option (Grid 11) := box36647_15_gram304_run24Rows.map Grid.ofRows
private theorem box36647_15_gram304_run24_eq : (box36647_15_gram304_run16.bind (run row36647Orientation.signs 8 0x409660a59085408560754075a084507498647654905480547083)) = box36647_15_gram304_run24 := by decide +kernel

private def box36647_15_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram304_run24.bind (run row36647Orientation.signs 5 0x409660a5908540856075))).map Grid.toRows)
private def box36647_15_gram304_run32 : Option (Grid 11) := box36647_15_gram304_run32Rows.map Grid.ofRows
private theorem box36647_15_gram304_run32_eq : (box36647_15_gram304_run24.bind (run row36647Orientation.signs 5 0x409660a5908540856075)) = box36647_15_gram304_run32 := by decide +kernel

private theorem box36647_15_gram304_run : box36647_15_gram302_right.bind (run row36647Orientation.signs 37 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495a465a16586a4986495646154a7917120) = box36647_15_gram304_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495a465a16586a4986495646154a7917120 box36647_15_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495 box36647_15_gram304_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x409660a59085408560754075a084507498647654905480547083807374924072a4526052874270424051 box36647_15_gram304_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x409660a59085408560754075a084507498647654905480547083 box36647_15_gram304_run24_eq (box36647_15_gram304_run32_eq))))

def box36647_15_gram304 : Tree 11 := .close 37 0x409660a59085408560754075a084507498647654905480547083807374924072a45260528742704240518041502181a985a642a621a672a57495a465a16586a4986495646154a7917120
private theorem box36647_15_gram304_checked : box36647_15_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram304_run (by decide +kernel)

def box36647_15_gram302 : Tree 11 := .split 36 0x708350614051804150212154a452605287424051502181a982a642a672a586a4986492542154a452a791a96142a686a491547154a45242a67495a465a16595648254815461544251 4 6 (-194956254764688) box36647_15_gram303 box36647_15_gram304
private theorem box36647_15_gram302_checked : box36647_15_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram301_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram302_run box36647_15_gram302_left_eq box36647_15_gram302_right_eq box36647_15_gram303_checked box36647_15_gram304_checked

private def box36647_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram301_right.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a16595647654825491548154615421544251))).map Grid.toRows)
private def box36647_15_gram305_run0 : Option (Grid 11) := box36647_15_gram305_run0Rows.map Grid.ofRows
private theorem box36647_15_gram305_run0_eq : (box36647_15_gram301_right.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a16595647654825491548154615421544251)) = box36647_15_gram305_run0 := by decide +kernel

private def box36647_15_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run0.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a165))).map Grid.toRows)
private def box36647_15_gram305_run8 : Option (Grid 11) := box36647_15_gram305_run8Rows.map Grid.ofRows
private theorem box36647_15_gram305_run8_eq : (box36647_15_gram305_run0.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a165)) = box36647_15_gram305_run8 := by decide +kernel

private def box36647_15_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run8.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a961))).map Grid.toRows)
private def box36647_15_gram305_run16 : Option (Grid 11) := box36647_15_gram305_run16Rows.map Grid.ofRows
private theorem box36647_15_gram305_run16_eq : (box36647_15_gram305_run8.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a961)) = box36647_15_gram305_run16 := by decide +kernel

private def box36647_15_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run16.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a5))).map Grid.toRows)
private def box36647_15_gram305_run24 : Option (Grid 11) := box36647_15_gram305_run24Rows.map Grid.ofRows
private theorem box36647_15_gram305_run24_eq : (box36647_15_gram305_run16.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a5)) = box36647_15_gram305_run24 := by decide +kernel

private def box36647_15_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run24.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042))).map Grid.toRows)
private def box36647_15_gram305_run32 : Option (Grid 11) := box36647_15_gram305_run32Rows.map Grid.ofRows
private theorem box36647_15_gram305_run32_eq : (box36647_15_gram305_run24.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042)) = box36647_15_gram305_run32 := by decide +kernel

private def box36647_15_gram305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run32.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a36132703120708363724051))).map Grid.toRows)
private def box36647_15_gram305_run40 : Option (Grid 11) := box36647_15_gram305_run40Rows.map Grid.ofRows
private theorem box36647_15_gram305_run40_eq : (box36647_15_gram305_run32.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a36132703120708363724051)) = box36647_15_gram305_run40 := by decide +kernel

private def box36647_15_gram305_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run40.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240))).map Grid.toRows)
private def box36647_15_gram305_run48 : Option (Grid 11) := box36647_15_gram305_run48Rows.map Grid.ofRows
private theorem box36647_15_gram305_run48_eq : (box36647_15_gram305_run40.bind (run row36647Orientation.signs 8 0x32103254315443a853979354a342534243a85397a342934243a8a3423240)) = box36647_15_gram305_run48 := by decide +kernel

private def box36647_15_gram305_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram305_run48.bind (run row36647Orientation.signs 7 0x32103254315443a853979354a342))).map Grid.toRows)
private def box36647_15_gram305_run56 : Option (Grid 11) := box36647_15_gram305_run56Rows.map Grid.ofRows
private theorem box36647_15_gram305_run56_eq : (box36647_15_gram305_run48.bind (run row36647Orientation.signs 7 0x32103254315443a853979354a342)) = box36647_15_gram305_run56 := by decide +kernel

private theorem box36647_15_gram305_run : box36647_15_gram301_right.bind (run row36647Orientation.signs 63 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a16595647654825491548154615421544251) = box36647_15_gram305_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a16595647654825491548154615421544251 box36647_15_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a165 box36647_15_gram305_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a961 box36647_15_gram305_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a5 box36647_15_gram305_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042 box36647_15_gram305_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a36132703120708363724051 box36647_15_gram305_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x32103254315443a853979354a342534243a85397a342934243a8a3423240 box36647_15_gram305_run48_eq (box36647_15_gram305_run56_eq)))))))

def box36647_15_gram305 : Tree 11 := .close 63 0x32103254315443a853979354a342534243a85397a342934243a8a3423240312043a8a3613270312070836372405180413270927672a5a765708387425042a791769140518041502181a982a672a598649254915471542154a452a791a9614051502142a674957195a4657465a16595647654825491548154615421544251
private theorem box36647_15_gram305_checked : box36647_15_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram305_run (by decide +kernel)

def box36647_15_gram301 : Tree 11 := .split 7 0x7495a2654265716595646152a052 4 5 (72169850332888) box36647_15_gram302 box36647_15_gram305
private theorem box36647_15_gram301_checked : box36647_15_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram301_run box36647_15_gram301_left_eq box36647_15_gram301_right_eq box36647_15_gram302_checked box36647_15_gram305_checked

def box36647_15_gram293 : Tree 11 := .split 9 0x904150424051502142a6a465216586946154 5 6 (90587810997658) box36647_15_gram294 box36647_15_gram301
private theorem box36647_15_gram293_checked : box36647_15_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram292_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram293_run box36647_15_gram293_left_eq box36647_15_gram293_right_eq box36647_15_gram294_checked box36647_15_gram301_checked

private def box36647_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram292_right.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a465))).map Grid.toRows)
private def box36647_15_gram306_run0 : Option (Grid 11) := box36647_15_gram306_run0Rows.map Grid.ofRows
private theorem box36647_15_gram306_run0_eq : (box36647_15_gram292_right.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a465)) = box36647_15_gram306_run0 := by decide +kernel

private def box36647_15_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram306_run0.bind (run row36647Orientation.signs 2 0x42a6a452))).map Grid.toRows)
private def box36647_15_gram306_run8 : Option (Grid 11) := box36647_15_gram306_run8Rows.map Grid.ofRows
private theorem box36647_15_gram306_run8_eq : (box36647_15_gram306_run0.bind (run row36647Orientation.signs 2 0x42a6a452)) = box36647_15_gram306_run8 := by decide +kernel

private theorem box36647_15_gram306_run : box36647_15_gram292_right.bind (run row36647Orientation.signs 10 0x42a6a45242a6a45242a6a45242a6a45242a6a465) = box36647_15_gram306_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x42a6a45242a6a45242a6a45242a6a45242a6a465 box36647_15_gram306_run0_eq (box36647_15_gram306_run8_eq)

private def box36647_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram306_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram306_left : Option (Grid 11) := box36647_15_gram306_leftRows.map Grid.ofRows
private theorem box36647_15_gram306_left_eq : splitChild? row36647Orientation.signs box36647_15_gram306_run8 0 0 5 6 (90587810997658) false = box36647_15_gram306_left := by decide +kernel

private def box36647_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram306_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram306_right : Option (Grid 11) := box36647_15_gram306_rightRows.map Grid.ofRows
private theorem box36647_15_gram306_right_eq : splitChild? row36647Orientation.signs box36647_15_gram306_run8 0 0 5 6 (90587810997658) true = box36647_15_gram306_right := by decide +kernel

private def box36647_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram306_left.bind (run row36647Orientation.signs 8 0x42a686a4925472542154a45242a6a45282a642a67495a2659564))).map Grid.toRows)
private def box36647_15_gram307_run0 : Option (Grid 11) := box36647_15_gram307_run0Rows.map Grid.ofRows
private theorem box36647_15_gram307_run0_eq : (box36647_15_gram306_left.bind (run row36647Orientation.signs 8 0x42a686a4925472542154a45242a6a45282a642a67495a2659564)) = box36647_15_gram307_run0 := by decide +kernel

private def box36647_15_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram307_run0.bind (run row36647Orientation.signs 5 0x42a686a4925472542154))).map Grid.toRows)
private def box36647_15_gram307_run8 : Option (Grid 11) := box36647_15_gram307_run8Rows.map Grid.ofRows
private theorem box36647_15_gram307_run8_eq : (box36647_15_gram307_run0.bind (run row36647Orientation.signs 5 0x42a686a4925472542154)) = box36647_15_gram307_run8 := by decide +kernel

private theorem box36647_15_gram307_run : box36647_15_gram306_left.bind (run row36647Orientation.signs 13 0x42a686a4925472542154a45242a6a45282a642a67495a2659564) = box36647_15_gram307_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42a686a4925472542154a45242a6a45282a642a67495a2659564 box36647_15_gram307_run0_eq (box36647_15_gram307_run8_eq)

private def box36647_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram307_run8 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram307_left : Option (Grid 11) := box36647_15_gram307_leftRows.map Grid.ofRows
private theorem box36647_15_gram307_left_eq : splitChild? row36647Orientation.signs box36647_15_gram307_run8 0 0 4 5 (72169850332888) false = box36647_15_gram307_left := by decide +kernel

private def box36647_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram307_run8 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram307_right : Option (Grid 11) := box36647_15_gram307_rightRows.map Grid.ofRows
private theorem box36647_15_gram307_right_eq : splitChild? row36647Orientation.signs box36647_15_gram307_run8 0 0 4 5 (72169850332888) true = box36647_15_gram307_right := by decide +kernel

private def box36647_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram307_left.bind (run row36647Orientation.signs 8 0x40a880548073a05287428542704240518041502182a981a97495a964986495649254725491542154a452425140515021))).map Grid.toRows)
private def box36647_15_gram308_run0 : Option (Grid 11) := box36647_15_gram308_run0Rows.map Grid.ofRows
private theorem box36647_15_gram308_run0_eq : (box36647_15_gram307_left.bind (run row36647Orientation.signs 8 0x40a880548073a05287428542704240518041502182a981a97495a964986495649254725491542154a452425140515021)) = box36647_15_gram308_run0 := by decide +kernel

private def box36647_15_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram308_run0.bind (run row36647Orientation.signs 8 0x40a880548073a05287428542704240518041502182a981a97495a96498649564))).map Grid.toRows)
private def box36647_15_gram308_run8 : Option (Grid 11) := box36647_15_gram308_run8Rows.map Grid.ofRows
private theorem box36647_15_gram308_run8_eq : (box36647_15_gram308_run0.bind (run row36647Orientation.signs 8 0x40a880548073a05287428542704240518041502182a981a97495a96498649564)) = box36647_15_gram308_run8 := by decide +kernel

private def box36647_15_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram308_run8.bind (run row36647Orientation.signs 8 0x40a880548073a0528742854270424051))).map Grid.toRows)
private def box36647_15_gram308_run16 : Option (Grid 11) := box36647_15_gram308_run16Rows.map Grid.ofRows
private theorem box36647_15_gram308_run16_eq : (box36647_15_gram308_run8.bind (run row36647Orientation.signs 8 0x40a880548073a0528742854270424051)) = box36647_15_gram308_run16 := by decide +kernel

private theorem box36647_15_gram308_run : box36647_15_gram307_left.bind (run row36647Orientation.signs 24 0x40a880548073a05287428542704240518041502182a981a97495a964986495649254725491542154a452425140515021) = box36647_15_gram308_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a880548073a05287428542704240518041502182a981a97495a964986495649254725491542154a452425140515021 box36647_15_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a880548073a05287428542704240518041502182a981a97495a96498649564 box36647_15_gram308_run8_eq (box36647_15_gram308_run16_eq))

def box36647_15_gram308 : Tree 11 := .close 24 0x40a880548073a05287428542704240518041502182a981a97495a964986495649254725491542154a452425140515021
private theorem box36647_15_gram308_checked : box36647_15_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram307_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram308_run (by decide +kernel)

private def box36647_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram307_right.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a964986495647254915421547492a452425140515021))).map Grid.toRows)
private def box36647_15_gram309_run0 : Option (Grid 11) := box36647_15_gram309_run0Rows.map Grid.ofRows
private theorem box36647_15_gram309_run0_eq : (box36647_15_gram307_right.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a964986495647254915421547492a452425140515021)) = box36647_15_gram309_run0 := by decide +kernel

private def box36647_15_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram309_run0.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a96498649564))).map Grid.toRows)
private def box36647_15_gram309_run8 : Option (Grid 11) := box36647_15_gram309_run8Rows.map Grid.ofRows
private theorem box36647_15_gram309_run8_eq : (box36647_15_gram309_run0.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a96498649564)) = box36647_15_gram309_run8 := by decide +kernel

private def box36647_15_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram309_run8.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a4526052874285427042405180415021))).map Grid.toRows)
private def box36647_15_gram309_run16 : Option (Grid 11) := box36647_15_gram309_run16Rows.map Grid.ofRows
private theorem box36647_15_gram309_run16_eq : (box36647_15_gram309_run8.bind (run row36647Orientation.signs 8 0x20a660a5a084508480548073a062a4526052874285427042405180415021)) = box36647_15_gram309_run16 := by decide +kernel

private def box36647_15_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram309_run16.bind (run row36647Orientation.signs 7 0x20a660a5a084508480548073a062))).map Grid.toRows)
private def box36647_15_gram309_run24 : Option (Grid 11) := box36647_15_gram309_run24Rows.map Grid.ofRows
private theorem box36647_15_gram309_run24_eq : (box36647_15_gram309_run16.bind (run row36647Orientation.signs 7 0x20a660a5a084508480548073a062)) = box36647_15_gram309_run24 := by decide +kernel

private theorem box36647_15_gram309_run : box36647_15_gram307_right.bind (run row36647Orientation.signs 31 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a964986495647254915421547492a452425140515021) = box36647_15_gram309_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a964986495647254915421547492a452425140515021 box36647_15_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a96498649564 box36647_15_gram309_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x20a660a5a084508480548073a062a4526052874285427042405180415021 box36647_15_gram309_run16_eq (box36647_15_gram309_run24_eq)))

def box36647_15_gram309 : Tree 11 := .close 31 0x20a660a5a084508480548073a062a452605287428542704240518041502182a981a942a6749582a4a964986495647254915421547492a452425140515021
private theorem box36647_15_gram309_checked : box36647_15_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram309_run (by decide +kernel)

def box36647_15_gram307 : Tree 11 := .split 13 0x42a686a4925472542154a45242a6a45282a642a67495a2659564 4 5 (72169850332888) box36647_15_gram308 box36647_15_gram309
private theorem box36647_15_gram307_checked : box36647_15_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram306_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram307_run box36647_15_gram307_left_eq box36647_15_gram307_right_eq box36647_15_gram308_checked box36647_15_gram309_checked

private def box36647_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram306_right.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a62154a45282a642a67495a2659564a452))).map Grid.toRows)
private def box36647_15_gram310_run0 : Option (Grid 11) := box36647_15_gram310_run0Rows.map Grid.ofRows
private theorem box36647_15_gram310_run0_eq : (box36647_15_gram306_right.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a62154a45282a642a67495a2659564a452)) = box36647_15_gram310_run0 := by decide +kernel

private def box36647_15_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run0.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a6))).map Grid.toRows)
private def box36647_15_gram310_run8 : Option (Grid 11) := box36647_15_gram310_run8Rows.map Grid.ofRows
private theorem box36647_15_gram310_run8_eq : (box36647_15_gram310_run0.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a6)) = box36647_15_gram310_run8 := by decide +kernel

private def box36647_15_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run8.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a49254))).map Grid.toRows)
private def box36647_15_gram310_run16 : Option (Grid 11) := box36647_15_gram310_run16Rows.map Grid.ofRows
private theorem box36647_15_gram310_run16_eq : (box36647_15_gram310_run8.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a49254)) = box36647_15_gram310_run16 := by decide +kernel

private def box36647_15_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run16.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a342))).map Grid.toRows)
private def box36647_15_gram310_run24 : Option (Grid 11) := box36647_15_gram310_run24Rows.map Grid.ofRows
private theorem box36647_15_gram310_run24_eq : (box36647_15_gram310_run16.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a342)) = box36647_15_gram310_run24 := by decide +kernel

private def box36647_15_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run24.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a4))).map Grid.toRows)
private def box36647_15_gram310_run32 : Option (Grid 11) := box36647_15_gram310_run32Rows.map Grid.ofRows
private theorem box36647_15_gram310_run32_eq : (box36647_15_gram310_run24.bind (run row36647Orientation.signs 8 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a4)) = box36647_15_gram310_run32 := by decide +kernel

private def box36647_15_gram310_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run32.bind (run row36647Orientation.signs 8 0x7065769465949574765470838073749260528742804270427432))).map Grid.toRows)
private def box36647_15_gram310_run40 : Option (Grid 11) := box36647_15_gram310_run40Rows.map Grid.ofRows
private theorem box36647_15_gram310_run40_eq : (box36647_15_gram310_run32.bind (run row36647Orientation.signs 8 0x7065769465949574765470838073749260528742804270427432)) = box36647_15_gram310_run40 := by decide +kernel

private def box36647_15_gram310_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram310_run40.bind (run row36647Orientation.signs 5 0x70657694659495747654))).map Grid.toRows)
private def box36647_15_gram310_run48 : Option (Grid 11) := box36647_15_gram310_run48Rows.map Grid.ofRows
private theorem box36647_15_gram310_run48_eq : (box36647_15_gram310_run40.bind (run row36647Orientation.signs 5 0x70657694659495747654)) = box36647_15_gram310_run48 := by decide +kernel

private theorem box36647_15_gram310_run : box36647_15_gram306_right.bind (run row36647Orientation.signs 53 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a62154a45282a642a67495a2659564a452) = box36647_15_gram310_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a62154a45282a642a67495a2659564a452 box36647_15_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a6 box36647_15_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a49254 box36647_15_gram310_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a342 box36647_15_gram310_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a4 box36647_15_gram310_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x7065769465949574765470838073749260528742804270427432 box36647_15_gram310_run40_eq (box36647_15_gram310_run48_eq))))))

def box36647_15_gram310 : Tree 11 := .close 53 0x706576946594957476547083807374926052874280427042743240515021324043a842a672a5806586a482a421547492a4526052a7428542a34240515021324043a842a672a582a492542154a452a742a3424051502143a842a62154a45282a642a67495a2659564a452
private theorem box36647_15_gram310_checked : box36647_15_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram306_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram310_run (by decide +kernel)

def box36647_15_gram306 : Tree 11 := .split 10 0x42a6a45242a6a45242a6a45242a6a45242a6a465 5 6 (90587810997658) box36647_15_gram307 box36647_15_gram310
private theorem box36647_15_gram306_checked : box36647_15_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram292_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram306_run box36647_15_gram306_left_eq box36647_15_gram306_right_eq box36647_15_gram307_checked box36647_15_gram310_checked

def box36647_15_gram292 : Tree 11 := .split 6 0x8254425121a6619491549564 4 6 (-188816934543098) box36647_15_gram293 box36647_15_gram306
theorem box36647_15_gram292_checked : box36647_15_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram272_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram292_run box36647_15_gram292_left_eq box36647_15_gram292_right_eq box36647_15_gram293_checked box36647_15_gram306_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
