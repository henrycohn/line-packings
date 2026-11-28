module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram764_run : box36647_10_gram570_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram570_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram570_right

private def box36647_10_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_right 0 0 5 6 (98743659251047) false).map Grid.toRows)
private def box36647_10_gram764_left : Option (Grid 11) := box36647_10_gram764_leftRows.map Grid.ofRows
private theorem box36647_10_gram764_left_eq : splitChild? row36647Orientation.signs box36647_10_gram570_right 0 0 5 6 (98743659251047) false = box36647_10_gram764_left := by decide +kernel

private def box36647_10_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_right 0 0 5 6 (98743659251047) true).map Grid.toRows)
private def box36647_10_gram764_right : Option (Grid 11) := box36647_10_gram764_rightRows.map Grid.ofRows
private theorem box36647_10_gram764_right_eq : splitChild? row36647Orientation.signs box36647_10_gram570_right 0 0 5 6 (98743659251047) true = box36647_10_gram764_right := by decide +kernel

private def box36647_10_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram764_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_10_gram765_run0 : Option (Grid 11) := box36647_10_gram765_run0Rows.map Grid.ofRows
private theorem box36647_10_gram765_run0_eq : (box36647_10_gram764_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_10_gram765_run0 := by decide +kernel

private theorem box36647_10_gram765_run : box36647_10_gram764_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_10_gram765_run0 :=
  box36647_10_gram765_run0_eq

private def box36647_10_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram765_run0 0 0 4 5 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram765_left : Option (Grid 11) := box36647_10_gram765_leftRows.map Grid.ofRows
private theorem box36647_10_gram765_left_eq : splitChild? row36647Orientation.signs box36647_10_gram765_run0 0 0 4 5 (148844954453673) false = box36647_10_gram765_left := by decide +kernel

private def box36647_10_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram765_run0 0 0 4 5 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram765_right : Option (Grid 11) := box36647_10_gram765_rightRows.map Grid.ofRows
private theorem box36647_10_gram765_right_eq : splitChild? row36647Orientation.signs box36647_10_gram765_run0 0 0 4 5 (148844954453673) true = box36647_10_gram765_right := by decide +kernel

private def box36647_10_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram765_left.bind (run row36647Orientation.signs 3 0x21a661949154))).map Grid.toRows)
private def box36647_10_gram766_run0 : Option (Grid 11) := box36647_10_gram766_run0Rows.map Grid.ofRows
private theorem box36647_10_gram766_run0_eq : (box36647_10_gram765_left.bind (run row36647Orientation.signs 3 0x21a661949154)) = box36647_10_gram766_run0 := by decide +kernel

private theorem box36647_10_gram766_run : box36647_10_gram765_left.bind (run row36647Orientation.signs 3 0x21a661949154) = box36647_10_gram766_run0 :=
  box36647_10_gram766_run0_eq

private def box36647_10_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram766_run0 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram766_left : Option (Grid 11) := box36647_10_gram766_leftRows.map Grid.ofRows
private theorem box36647_10_gram766_left_eq : splitChild? row36647Orientation.signs box36647_10_gram766_run0 0 0 4 6 (-48642364048421) false = box36647_10_gram766_left := by decide +kernel

private def box36647_10_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram766_run0 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram766_right : Option (Grid 11) := box36647_10_gram766_rightRows.map Grid.ofRows
private theorem box36647_10_gram766_right_eq : splitChild? row36647Orientation.signs box36647_10_gram766_run0 0 0 4 6 (-48642364048421) true = box36647_10_gram766_right := by decide +kernel

private def box36647_10_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram766_left.bind (run row36647Orientation.signs 8 0xa054a46254624251654121a661a5a2656542425142a621a66194))).map Grid.toRows)
private def box36647_10_gram767_run0 : Option (Grid 11) := box36647_10_gram767_run0Rows.map Grid.ofRows
private theorem box36647_10_gram767_run0_eq : (box36647_10_gram766_left.bind (run row36647Orientation.signs 8 0xa054a46254624251654121a661a5a2656542425142a621a66194)) = box36647_10_gram767_run0 := by decide +kernel

private def box36647_10_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram767_run0.bind (run row36647Orientation.signs 5 0xa054a462546242516541))).map Grid.toRows)
private def box36647_10_gram767_run8 : Option (Grid 11) := box36647_10_gram767_run8Rows.map Grid.ofRows
private theorem box36647_10_gram767_run8_eq : (box36647_10_gram767_run0.bind (run row36647Orientation.signs 5 0xa054a462546242516541)) = box36647_10_gram767_run8 := by decide +kernel

private theorem box36647_10_gram767_run : box36647_10_gram766_left.bind (run row36647Orientation.signs 13 0xa054a46254624251654121a661a5a2656542425142a621a66194) = box36647_10_gram767_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa054a46254624251654121a661a5a2656542425142a621a66194 box36647_10_gram767_run0_eq (box36647_10_gram767_run8_eq)

def box36647_10_gram767 : Tree 11 := .close 13 0xa054a46254624251654121a661a5a2656542425142a621a66194
private theorem box36647_10_gram767_checked : box36647_10_gram767.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram766_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram767_run (by decide +kernel)

private def box36647_10_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram766_right.bind (run row36647Orientation.signs 5 0x65416194615461526541))).map Grid.toRows)
private def box36647_10_gram768_run0 : Option (Grid 11) := box36647_10_gram768_run0Rows.map Grid.ofRows
private theorem box36647_10_gram768_run0_eq : (box36647_10_gram766_right.bind (run row36647Orientation.signs 5 0x65416194615461526541)) = box36647_10_gram768_run0 := by decide +kernel

private theorem box36647_10_gram768_run : box36647_10_gram766_right.bind (run row36647Orientation.signs 5 0x65416194615461526541) = box36647_10_gram768_run0 :=
  box36647_10_gram768_run0_eq

def box36647_10_gram768 : Tree 11 := .close 5 0x65416194615461526541
private theorem box36647_10_gram768_checked : box36647_10_gram768.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram766_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram768_run (by decide +kernel)

def box36647_10_gram766 : Tree 11 := .split 3 0x21a661949154 4 6 (-48642364048421) box36647_10_gram767 box36647_10_gram768
private theorem box36647_10_gram766_checked : box36647_10_gram766.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram765_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram766_run box36647_10_gram766_left_eq box36647_10_gram766_right_eq box36647_10_gram767_checked box36647_10_gram768_checked

private def box36647_10_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram765_right.bind (run row36647Orientation.signs 8 0x915442512150504140519541504142a6a45140515041))).map Grid.toRows)
private def box36647_10_gram769_run0 : Option (Grid 11) := box36647_10_gram769_run0Rows.map Grid.ofRows
private theorem box36647_10_gram769_run0_eq : (box36647_10_gram765_right.bind (run row36647Orientation.signs 8 0x915442512150504140519541504142a6a45140515041)) = box36647_10_gram769_run0 := by decide +kernel

private def box36647_10_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram769_run0.bind (run row36647Orientation.signs 3 0x915442512150))).map Grid.toRows)
private def box36647_10_gram769_run8 : Option (Grid 11) := box36647_10_gram769_run8Rows.map Grid.ofRows
private theorem box36647_10_gram769_run8_eq : (box36647_10_gram769_run0.bind (run row36647Orientation.signs 3 0x915442512150)) = box36647_10_gram769_run8 := by decide +kernel

private theorem box36647_10_gram769_run : box36647_10_gram765_right.bind (run row36647Orientation.signs 11 0x915442512150504140519541504142a6a45140515041) = box36647_10_gram769_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x915442512150504140519541504142a6a45140515041 box36647_10_gram769_run0_eq (box36647_10_gram769_run8_eq)

private def box36647_10_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram769_run8 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram769_left : Option (Grid 11) := box36647_10_gram769_leftRows.map Grid.ofRows
private theorem box36647_10_gram769_left_eq : splitChild? row36647Orientation.signs box36647_10_gram769_run8 0 0 4 6 (-48642364048421) false = box36647_10_gram769_left := by decide +kernel

private def box36647_10_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram769_run8 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram769_right : Option (Grid 11) := box36647_10_gram769_rightRows.map Grid.ofRows
private theorem box36647_10_gram769_right_eq : splitChild? row36647Orientation.signs box36647_10_gram769_run8 0 0 4 6 (-48642364048421) true = box36647_10_gram769_right := by decide +kernel

private def box36647_10_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram769_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_10_gram770_run0 : Option (Grid 11) := box36647_10_gram770_run0Rows.map Grid.ofRows
private theorem box36647_10_gram770_run0_eq : (box36647_10_gram769_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_10_gram770_run0 := by decide +kernel

private theorem box36647_10_gram770_run : box36647_10_gram769_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_10_gram770_run0 :=
  box36647_10_gram770_run0_eq

private def box36647_10_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram770_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram770_left : Option (Grid 11) := box36647_10_gram770_leftRows.map Grid.ofRows
private theorem box36647_10_gram770_left_eq : splitChild? row36647Orientation.signs box36647_10_gram770_run0 0 0 5 6 (48642364048420) false = box36647_10_gram770_left := by decide +kernel

private def box36647_10_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram770_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram770_right : Option (Grid 11) := box36647_10_gram770_rightRows.map Grid.ofRows
private theorem box36647_10_gram770_right_eq : splitChild? row36647Orientation.signs box36647_10_gram770_run0 0 0 5 6 (48642364048420) true = box36647_10_gram770_right := by decide +kernel

private def box36647_10_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram770_left.bind (run row36647Orientation.signs 4 0x61949164615461a5))).map Grid.toRows)
private def box36647_10_gram771_run0 : Option (Grid 11) := box36647_10_gram771_run0Rows.map Grid.ofRows
private theorem box36647_10_gram771_run0_eq : (box36647_10_gram770_left.bind (run row36647Orientation.signs 4 0x61949164615461a5)) = box36647_10_gram771_run0 := by decide +kernel

private theorem box36647_10_gram771_run : box36647_10_gram770_left.bind (run row36647Orientation.signs 4 0x61949164615461a5) = box36647_10_gram771_run0 :=
  box36647_10_gram771_run0_eq

def box36647_10_gram771 : Tree 11 := .close 4 0x61949164615461a5
private theorem box36647_10_gram771_checked : box36647_10_gram771.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram770_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram771_run (by decide +kernel)

private def box36647_10_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram770_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_10_gram772_run0 : Option (Grid 11) := box36647_10_gram772_run0Rows.map Grid.ofRows
private theorem box36647_10_gram772_run0_eq : (box36647_10_gram770_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_10_gram772_run0 := by decide +kernel

private theorem box36647_10_gram772_run : box36647_10_gram770_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_10_gram772_run0 :=
  box36647_10_gram772_run0_eq

private def box36647_10_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram772_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram772_left : Option (Grid 11) := box36647_10_gram772_leftRows.map Grid.ofRows
private theorem box36647_10_gram772_left_eq : splitChild? row36647Orientation.signs box36647_10_gram772_run0 0 0 4 5 (173895602054986) false = box36647_10_gram772_left := by decide +kernel

private def box36647_10_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram772_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram772_right : Option (Grid 11) := box36647_10_gram772_rightRows.map Grid.ofRows
private theorem box36647_10_gram772_right_eq : splitChild? row36647Orientation.signs box36647_10_gram772_run0 0 0 4 5 (173895602054986) true = box36647_10_gram772_right := by decide +kernel

private def box36647_10_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram772_left.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_10_gram773_run0 : Option (Grid 11) := box36647_10_gram773_run0Rows.map Grid.ofRows
private theorem box36647_10_gram773_run0_eq : (box36647_10_gram772_left.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_10_gram773_run0 := by decide +kernel

private theorem box36647_10_gram773_run : box36647_10_gram772_left.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_10_gram773_run0 :=
  box36647_10_gram773_run0_eq

def box36647_10_gram773 : Tree 11 := .close 3 0x645265424251
private theorem box36647_10_gram773_checked : box36647_10_gram773.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram772_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram773_run (by decide +kernel)

private def box36647_10_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram772_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_10_gram774_run0 : Option (Grid 11) := box36647_10_gram774_run0Rows.map Grid.ofRows
private theorem box36647_10_gram774_run0_eq : (box36647_10_gram772_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_10_gram774_run0 := by decide +kernel

private theorem box36647_10_gram774_run : box36647_10_gram772_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_10_gram774_run0 :=
  box36647_10_gram774_run0_eq

def box36647_10_gram774 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_10_gram774_checked : box36647_10_gram774.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram772_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram774_run (by decide +kernel)

def box36647_10_gram772 : Tree 11 := .split 1 0x6152 4 5 (173895602054986) box36647_10_gram773 box36647_10_gram774
private theorem box36647_10_gram772_checked : box36647_10_gram772.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram770_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram772_run box36647_10_gram772_left_eq box36647_10_gram772_right_eq box36647_10_gram773_checked box36647_10_gram774_checked

def box36647_10_gram770 : Tree 11 := .split 2 0x42a66194 5 6 (48642364048420) box36647_10_gram771 box36647_10_gram772
private theorem box36647_10_gram770_checked : box36647_10_gram770.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram769_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram770_run box36647_10_gram770_left_eq box36647_10_gram770_right_eq box36647_10_gram771_checked box36647_10_gram772_checked

private def box36647_10_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram769_right.bind (run row36647Orientation.signs 7 0x64526542425154a642a665a4a462))).map Grid.toRows)
private def box36647_10_gram775_run0 : Option (Grid 11) := box36647_10_gram775_run0Rows.map Grid.ofRows
private theorem box36647_10_gram775_run0_eq : (box36647_10_gram769_right.bind (run row36647Orientation.signs 7 0x64526542425154a642a665a4a462)) = box36647_10_gram775_run0 := by decide +kernel

private theorem box36647_10_gram775_run : box36647_10_gram769_right.bind (run row36647Orientation.signs 7 0x64526542425154a642a665a4a462) = box36647_10_gram775_run0 :=
  box36647_10_gram775_run0_eq

def box36647_10_gram775 : Tree 11 := .close 7 0x64526542425154a642a665a4a462
private theorem box36647_10_gram775_checked : box36647_10_gram775.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram769_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram775_run (by decide +kernel)

def box36647_10_gram769 : Tree 11 := .split 11 0x915442512150504140519541504142a6a45140515041 4 6 (-48642364048421) box36647_10_gram770 box36647_10_gram775
private theorem box36647_10_gram769_checked : box36647_10_gram769.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram765_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram769_run box36647_10_gram769_left_eq box36647_10_gram769_right_eq box36647_10_gram770_checked box36647_10_gram775_checked

def box36647_10_gram765 : Tree 11 := .split 2 0x61a5a265 4 5 (148844954453673) box36647_10_gram766 box36647_10_gram769
private theorem box36647_10_gram765_checked : box36647_10_gram765.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram764_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram765_run box36647_10_gram765_left_eq box36647_10_gram765_right_eq box36647_10_gram766_checked box36647_10_gram769_checked

private theorem box36647_10_gram776_run : box36647_10_gram764_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram764_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram764_right

private def box36647_10_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram764_right 0 0 4 5 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram776_left : Option (Grid 11) := box36647_10_gram776_leftRows.map Grid.ofRows
private theorem box36647_10_gram776_left_eq : splitChild? row36647Orientation.signs box36647_10_gram764_right 0 0 4 5 (148844954453673) false = box36647_10_gram776_left := by decide +kernel

private def box36647_10_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram764_right 0 0 4 5 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram776_right : Option (Grid 11) := box36647_10_gram776_rightRows.map Grid.ofRows
private theorem box36647_10_gram776_right_eq : splitChild? row36647Orientation.signs box36647_10_gram764_right 0 0 4 5 (148844954453673) true = box36647_10_gram776_right := by decide +kernel

private theorem box36647_10_gram777_run : box36647_10_gram776_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram776_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram776_left

private def box36647_10_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram776_left 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram777_left : Option (Grid 11) := box36647_10_gram777_leftRows.map Grid.ofRows
private theorem box36647_10_gram777_left_eq : splitChild? row36647Orientation.signs box36647_10_gram776_left 0 0 4 6 (-48642364048421) false = box36647_10_gram777_left := by decide +kernel

private def box36647_10_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram776_left 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram777_right : Option (Grid 11) := box36647_10_gram777_rightRows.map Grid.ofRows
private theorem box36647_10_gram777_right_eq : splitChild? row36647Orientation.signs box36647_10_gram776_left 0 0 4 6 (-48642364048421) true = box36647_10_gram777_right := by decide +kernel

private def box36647_10_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram777_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_10_gram778_run0 : Option (Grid 11) := box36647_10_gram778_run0Rows.map Grid.ofRows
private theorem box36647_10_gram778_run0_eq : (box36647_10_gram777_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_10_gram778_run0 := by decide +kernel

private theorem box36647_10_gram778_run : box36647_10_gram777_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_10_gram778_run0 :=
  box36647_10_gram778_run0_eq

private def box36647_10_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram778_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram778_left : Option (Grid 11) := box36647_10_gram778_leftRows.map Grid.ofRows
private theorem box36647_10_gram778_left_eq : splitChild? row36647Orientation.signs box36647_10_gram778_run0 0 0 5 6 (148844954453673) false = box36647_10_gram778_left := by decide +kernel

private def box36647_10_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram778_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram778_right : Option (Grid 11) := box36647_10_gram778_rightRows.map Grid.ofRows
private theorem box36647_10_gram778_right_eq : splitChild? row36647Orientation.signs box36647_10_gram778_run0 0 0 5 6 (148844954453673) true = box36647_10_gram778_right := by decide +kernel

private def box36647_10_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram778_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_10_gram779_run0 : Option (Grid 11) := box36647_10_gram779_run0Rows.map Grid.ofRows
private theorem box36647_10_gram779_run0_eq : (box36647_10_gram778_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_10_gram779_run0 := by decide +kernel

private theorem box36647_10_gram779_run : box36647_10_gram778_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_10_gram779_run0 :=
  box36647_10_gram779_run0_eq

private def box36647_10_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram779_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram779_left : Option (Grid 11) := box36647_10_gram779_leftRows.map Grid.ofRows
private theorem box36647_10_gram779_left_eq : splitChild? row36647Orientation.signs box36647_10_gram779_run0 0 0 4 5 (123794306852360) false = box36647_10_gram779_left := by decide +kernel

private def box36647_10_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram779_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram779_right : Option (Grid 11) := box36647_10_gram779_rightRows.map Grid.ofRows
private theorem box36647_10_gram779_right_eq : splitChild? row36647Orientation.signs box36647_10_gram779_run0 0 0 4 5 (123794306852360) true = box36647_10_gram779_right := by decide +kernel

private def box36647_10_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram779_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251))).map Grid.toRows)
private def box36647_10_gram780_run0 : Option (Grid 11) := box36647_10_gram780_run0Rows.map Grid.ofRows
private theorem box36647_10_gram780_run0_eq : (box36647_10_gram779_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251)) = box36647_10_gram780_run0 := by decide +kernel

private theorem box36647_10_gram780_run : box36647_10_gram779_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464524251) = box36647_10_gram780_run0 :=
  box36647_10_gram780_run0_eq

def box36647_10_gram780 : Tree 11 := .close 8 0x6542425121a642656194915464524251
private theorem box36647_10_gram780_checked : box36647_10_gram780.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram779_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram780_run (by decide +kernel)

private def box36647_10_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram779_right.bind (run row36647Orientation.signs 8 0x6254546264526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_10_gram781_run0 : Option (Grid 11) := box36647_10_gram781_run0Rows.map Grid.ofRows
private theorem box36647_10_gram781_run0_eq : (box36647_10_gram779_right.bind (run row36647Orientation.signs 8 0x6254546264526542425142a621a661949154a451)) = box36647_10_gram781_run0 := by decide +kernel

private def box36647_10_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram781_run0.bind (run row36647Orientation.signs 2 0x62545462))).map Grid.toRows)
private def box36647_10_gram781_run8 : Option (Grid 11) := box36647_10_gram781_run8Rows.map Grid.ofRows
private theorem box36647_10_gram781_run8_eq : (box36647_10_gram781_run0.bind (run row36647Orientation.signs 2 0x62545462)) = box36647_10_gram781_run8 := by decide +kernel

private theorem box36647_10_gram781_run : box36647_10_gram779_right.bind (run row36647Orientation.signs 10 0x6254546264526542425142a621a661949154a451) = box36647_10_gram781_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6254546264526542425142a621a661949154a451 box36647_10_gram781_run0_eq (box36647_10_gram781_run8_eq)

def box36647_10_gram781 : Tree 11 := .close 10 0x6254546264526542425142a621a661949154a451
private theorem box36647_10_gram781_checked : box36647_10_gram781.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram779_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram781_run (by decide +kernel)

def box36647_10_gram779 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (123794306852360) box36647_10_gram780 box36647_10_gram781
private theorem box36647_10_gram779_checked : box36647_10_gram779.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram778_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram779_run box36647_10_gram779_left_eq box36647_10_gram779_right_eq box36647_10_gram780_checked box36647_10_gram781_checked

private def box36647_10_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram778_right.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a25062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_10_gram782_run0 : Option (Grid 11) := box36647_10_gram782_run0Rows.map Grid.ofRows
private theorem box36647_10_gram782_run0_eq : (box36647_10_gram778_right.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a25062605242514296927621a5a265506276526052)) = box36647_10_gram782_run0 := by decide +kernel

private def box36647_10_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run0.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a250626052))).map Grid.toRows)
private def box36647_10_gram782_run8 : Option (Grid 11) := box36647_10_gram782_run8Rows.map Grid.ofRows
private theorem box36647_10_gram782_run8_eq : (box36647_10_gram782_run0.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a250626052)) = box36647_10_gram782_run8 := by decide +kernel

private def box36647_10_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run8.bind (run row36647Orientation.signs 8 0x429692747264647274627642427676946472746242977694647274627694647274627694647242977694746276947462425121504297769474625062605242512150429774625062605242512150))).map Grid.toRows)
private def box36647_10_gram782_run16 : Option (Grid 11) := box36647_10_gram782_run16Rows.map Grid.ofRows
private theorem box36647_10_gram782_run16_eq : (box36647_10_gram782_run8.bind (run row36647Orientation.signs 8 0x429692747264647274627642427676946472746242977694647274627694647274627694647242977694746276947462425121504297769474625062605242512150429774625062605242512150)) = box36647_10_gram782_run16 := by decide +kernel

private def box36647_10_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run16.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052))).map Grid.toRows)
private def box36647_10_gram782_run24 : Option (Grid 11) := box36647_10_gram782_run24Rows.map Grid.ofRows
private theorem box36647_10_gram782_run24_eq : (box36647_10_gram782_run16.bind (run row36647Orientation.signs 8 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052)) = box36647_10_gram782_run24 := by decide +kernel

private def box36647_10_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run24.bind (run row36647Orientation.signs 8 0x42969274726464727462764242767694647274624297769464727462769464727462769464724297769474627694))).map Grid.toRows)
private def box36647_10_gram782_run32 : Option (Grid 11) := box36647_10_gram782_run32Rows.map Grid.ofRows
private theorem box36647_10_gram782_run32_eq : (box36647_10_gram782_run24.bind (run row36647Orientation.signs 8 0x42969274726464727462764242767694647274624297769464727462769464727462769464724297769474627694)) = box36647_10_gram782_run32 := by decide +kernel

private def box36647_10_gram782_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run32.bind (run row36647Orientation.signs 8 0x429692747264647274627642427676946472746242977694647274627694))).map Grid.toRows)
private def box36647_10_gram782_run40 : Option (Grid 11) := box36647_10_gram782_run40Rows.map Grid.ofRows
private theorem box36647_10_gram782_run40_eq : (box36647_10_gram782_run32.bind (run row36647Orientation.signs 8 0x429692747264647274627642427676946472746242977694647274627694)) = box36647_10_gram782_run40 := by decide +kernel

private def box36647_10_gram782_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram782_run40.bind (run row36647Orientation.signs 7 0x4296927472646472746276424276))).map Grid.toRows)
private def box36647_10_gram782_run48 : Option (Grid 11) := box36647_10_gram782_run48Rows.map Grid.ofRows
private theorem box36647_10_gram782_run48_eq : (box36647_10_gram782_run40.bind (run row36647Orientation.signs 7 0x4296927472646472746276424276)) = box36647_10_gram782_run48 := by decide +kernel

private theorem box36647_10_gram782_run : box36647_10_gram778_right.bind (run row36647Orientation.signs 55 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a25062605242514296927621a5a265506276526052) = box36647_10_gram782_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a25062605242514296927621a5a265506276526052 box36647_10_gram782_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a250626052 box36647_10_gram782_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x429692747264647274627642427676946472746242977694647274627694647274627694647242977694746276947462425121504297769474625062605242512150429774625062605242512150 box36647_10_gram782_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052 box36647_10_gram782_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x42969274726464727462764242767694647274624297769464727462769464727462769464724297769474627694 box36647_10_gram782_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x429692747264647274627642427676946472746242977694647274627694 box36647_10_gram782_run40_eq (box36647_10_gram782_run48_eq))))))

def box36647_10_gram782 : Tree 11 := .close 55 0x4296927472646472746276424276769464727462429776946472746276946472746276946472429776947462769474624251215042977694746250626052425121504297746250626052425121504297746250626052745171a25062605242514296927621a5a265506276526052
private theorem box36647_10_gram782_checked : box36647_10_gram782.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram778_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram782_run (by decide +kernel)

def box36647_10_gram778 : Tree 11 := .split 1 0x9564 5 6 (148844954453673) box36647_10_gram779 box36647_10_gram782
private theorem box36647_10_gram778_checked : box36647_10_gram778.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram777_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram778_run box36647_10_gram778_left_eq box36647_10_gram778_right_eq box36647_10_gram779_checked box36647_10_gram782_checked

private theorem box36647_10_gram783_run : box36647_10_gram777_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram777_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram777_right

private def box36647_10_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram777_right 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram783_left : Option (Grid 11) := box36647_10_gram783_leftRows.map Grid.ofRows
private theorem box36647_10_gram783_left_eq : splitChild? row36647Orientation.signs box36647_10_gram777_right 0 0 5 6 (148844954453673) false = box36647_10_gram783_left := by decide +kernel

private def box36647_10_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram777_right 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram783_right : Option (Grid 11) := box36647_10_gram783_rightRows.map Grid.ofRows
private theorem box36647_10_gram783_right_eq : splitChild? row36647Orientation.signs box36647_10_gram777_right 0 0 5 6 (148844954453673) true = box36647_10_gram783_right := by decide +kernel

private def box36647_10_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram783_left.bind (run row36647Orientation.signs 5 0x64526542425142a6a265))).map Grid.toRows)
private def box36647_10_gram784_run0 : Option (Grid 11) := box36647_10_gram784_run0Rows.map Grid.ofRows
private theorem box36647_10_gram784_run0_eq : (box36647_10_gram783_left.bind (run row36647Orientation.signs 5 0x64526542425142a6a265)) = box36647_10_gram784_run0 := by decide +kernel

private theorem box36647_10_gram784_run : box36647_10_gram783_left.bind (run row36647Orientation.signs 5 0x64526542425142a6a265) = box36647_10_gram784_run0 :=
  box36647_10_gram784_run0_eq

def box36647_10_gram784 : Tree 11 := .close 5 0x64526542425142a6a265
private theorem box36647_10_gram784_checked : box36647_10_gram784.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram783_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram784_run (by decide +kernel)

private def box36647_10_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram783_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_10_gram785_run0 : Option (Grid 11) := box36647_10_gram785_run0Rows.map Grid.ofRows
private theorem box36647_10_gram785_run0_eq : (box36647_10_gram783_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_10_gram785_run0 := by decide +kernel

private def box36647_10_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram785_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_10_gram785_run8 : Option (Grid 11) := box36647_10_gram785_run8Rows.map Grid.ofRows
private theorem box36647_10_gram785_run8_eq : (box36647_10_gram785_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_10_gram785_run8 := by decide +kernel

private theorem box36647_10_gram785_run : box36647_10_gram783_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_10_gram785_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_10_gram785_run0_eq (box36647_10_gram785_run8_eq)

def box36647_10_gram785 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_10_gram785_checked : box36647_10_gram785.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram783_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram785_run (by decide +kernel)

def box36647_10_gram783 : Tree 11 := .split 0 0x0 5 6 (148844954453673) box36647_10_gram784 box36647_10_gram785
private theorem box36647_10_gram783_checked : box36647_10_gram783.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram777_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram783_run box36647_10_gram783_left_eq box36647_10_gram783_right_eq box36647_10_gram784_checked box36647_10_gram785_checked

def box36647_10_gram777 : Tree 11 := .split 0 0x0 4 6 (-48642364048421) box36647_10_gram778 box36647_10_gram783
private theorem box36647_10_gram777_checked : box36647_10_gram777.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram776_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram777_run box36647_10_gram777_left_eq box36647_10_gram777_right_eq box36647_10_gram778_checked box36647_10_gram783_checked

private def box36647_10_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram776_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_10_gram786_run0 : Option (Grid 11) := box36647_10_gram786_run0Rows.map Grid.ofRows
private theorem box36647_10_gram786_run0_eq : (box36647_10_gram776_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051)) = box36647_10_gram786_run0 := by decide +kernel

private def box36647_10_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram786_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram786_run8 : Option (Grid 11) := box36647_10_gram786_run8Rows.map Grid.ofRows
private theorem box36647_10_gram786_run8_eq : (box36647_10_gram786_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram786_run8 := by decide +kernel

private theorem box36647_10_gram786_run : box36647_10_gram776_right.bind (run row36647Orientation.signs 9 0x4251215050414051504140515041a4514051) = box36647_10_gram786_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251215050414051504140515041a4514051 box36647_10_gram786_run0_eq (box36647_10_gram786_run8_eq)

private def box36647_10_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram786_run8 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram786_left : Option (Grid 11) := box36647_10_gram786_leftRows.map Grid.ofRows
private theorem box36647_10_gram786_left_eq : splitChild? row36647Orientation.signs box36647_10_gram786_run8 0 0 4 6 (-48642364048421) false = box36647_10_gram786_left := by decide +kernel

private def box36647_10_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram786_run8 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram786_right : Option (Grid 11) := box36647_10_gram786_rightRows.map Grid.ofRows
private theorem box36647_10_gram786_right_eq : splitChild? row36647Orientation.signs box36647_10_gram786_run8 0 0 4 6 (-48642364048421) true = box36647_10_gram786_right := by decide +kernel

private def box36647_10_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram786_left.bind (run row36647Orientation.signs 2 0x95419564))).map Grid.toRows)
private def box36647_10_gram787_run0 : Option (Grid 11) := box36647_10_gram787_run0Rows.map Grid.ofRows
private theorem box36647_10_gram787_run0_eq : (box36647_10_gram786_left.bind (run row36647Orientation.signs 2 0x95419564)) = box36647_10_gram787_run0 := by decide +kernel

private theorem box36647_10_gram787_run : box36647_10_gram786_left.bind (run row36647Orientation.signs 2 0x95419564) = box36647_10_gram787_run0 :=
  box36647_10_gram787_run0_eq

private def box36647_10_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram787_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram787_left : Option (Grid 11) := box36647_10_gram787_leftRows.map Grid.ofRows
private theorem box36647_10_gram787_left_eq : splitChild? row36647Orientation.signs box36647_10_gram787_run0 0 0 5 6 (148844954453673) false = box36647_10_gram787_left := by decide +kernel

private def box36647_10_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram787_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram787_right : Option (Grid 11) := box36647_10_gram787_rightRows.map Grid.ofRows
private theorem box36647_10_gram787_right_eq : splitChild? row36647Orientation.signs box36647_10_gram787_run0 0 0 5 6 (148844954453673) true = box36647_10_gram787_right := by decide +kernel

private def box36647_10_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram787_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_10_gram788_run0 : Option (Grid 11) := box36647_10_gram788_run0Rows.map Grid.ofRows
private theorem box36647_10_gram788_run0_eq : (box36647_10_gram787_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_10_gram788_run0 := by decide +kernel

private theorem box36647_10_gram788_run : box36647_10_gram787_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_10_gram788_run0 :=
  box36647_10_gram788_run0_eq

private def box36647_10_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram788_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram788_left : Option (Grid 11) := box36647_10_gram788_leftRows.map Grid.ofRows
private theorem box36647_10_gram788_left_eq : splitChild? row36647Orientation.signs box36647_10_gram788_run0 0 0 4 5 (173895602054986) false = box36647_10_gram788_left := by decide +kernel

private def box36647_10_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram788_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram788_right : Option (Grid 11) := box36647_10_gram788_rightRows.map Grid.ofRows
private theorem box36647_10_gram788_right_eq : splitChild? row36647Orientation.signs box36647_10_gram788_run0 0 0 4 5 (173895602054986) true = box36647_10_gram788_right := by decide +kernel

private def box36647_10_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram788_left.bind (run row36647Orientation.signs 8 0xa241a42121a521a4a264a1646152425121a661949154))).map Grid.toRows)
private def box36647_10_gram789_run0 : Option (Grid 11) := box36647_10_gram789_run0Rows.map Grid.ofRows
private theorem box36647_10_gram789_run0_eq : (box36647_10_gram788_left.bind (run row36647Orientation.signs 8 0xa241a42121a521a4a264a1646152425121a661949154)) = box36647_10_gram789_run0 := by decide +kernel

private def box36647_10_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram789_run0.bind (run row36647Orientation.signs 3 0xa241a42121a5))).map Grid.toRows)
private def box36647_10_gram789_run8 : Option (Grid 11) := box36647_10_gram789_run8Rows.map Grid.ofRows
private theorem box36647_10_gram789_run8_eq : (box36647_10_gram789_run0.bind (run row36647Orientation.signs 3 0xa241a42121a5)) = box36647_10_gram789_run8 := by decide +kernel

private theorem box36647_10_gram789_run : box36647_10_gram788_left.bind (run row36647Orientation.signs 11 0xa241a42121a521a4a264a1646152425121a661949154) = box36647_10_gram789_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa241a42121a521a4a264a1646152425121a661949154 box36647_10_gram789_run0_eq (box36647_10_gram789_run8_eq)

def box36647_10_gram789 : Tree 11 := .close 11 0xa241a42121a521a4a264a1646152425121a661949154
private theorem box36647_10_gram789_checked : box36647_10_gram789.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram788_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram789_run (by decide +kernel)

private def box36647_10_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram788_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_10_gram790_run0 : Option (Grid 11) := box36647_10_gram790_run0Rows.map Grid.ofRows
private theorem box36647_10_gram790_run0_eq : (box36647_10_gram788_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541)) = box36647_10_gram790_run0 := by decide +kernel

private theorem box36647_10_gram790_run : box36647_10_gram788_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541) = box36647_10_gram790_run0 :=
  box36647_10_gram790_run0_eq

def box36647_10_gram790 : Tree 11 := .close 7 0x615221a661a461949154a4519541
private theorem box36647_10_gram790_checked : box36647_10_gram790.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram788_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram790_run (by decide +kernel)

def box36647_10_gram788 : Tree 11 := .split 3 0x42a6a2656152 4 5 (173895602054986) box36647_10_gram789 box36647_10_gram790
private theorem box36647_10_gram788_checked : box36647_10_gram788.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram787_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram788_run box36647_10_gram788_left_eq box36647_10_gram788_right_eq box36647_10_gram789_checked box36647_10_gram790_checked

private def box36647_10_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram787_right.bind (run row36647Orientation.signs 4 0x427642a5a2657652))).map Grid.toRows)
private def box36647_10_gram791_run0 : Option (Grid 11) := box36647_10_gram791_run0Rows.map Grid.ofRows
private theorem box36647_10_gram791_run0_eq : (box36647_10_gram787_right.bind (run row36647Orientation.signs 4 0x427642a5a2657652)) = box36647_10_gram791_run0 := by decide +kernel

private theorem box36647_10_gram791_run : box36647_10_gram787_right.bind (run row36647Orientation.signs 4 0x427642a5a2657652) = box36647_10_gram791_run0 :=
  box36647_10_gram791_run0_eq

private def box36647_10_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram791_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram791_left : Option (Grid 11) := box36647_10_gram791_leftRows.map Grid.ofRows
private theorem box36647_10_gram791_left_eq : splitChild? row36647Orientation.signs box36647_10_gram791_run0 0 0 4 5 (173895602054986) false = box36647_10_gram791_left := by decide +kernel

private def box36647_10_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram791_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram791_right : Option (Grid 11) := box36647_10_gram791_rightRows.map Grid.ofRows
private theorem box36647_10_gram791_right_eq : splitChild? row36647Orientation.signs box36647_10_gram791_run0 0 0 4 5 (173895602054986) true = box36647_10_gram791_right := by decide +kernel

private def box36647_10_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram791_left.bind (run row36647Orientation.signs 7 0x647274627642425121a474514251))).map Grid.toRows)
private def box36647_10_gram792_run0 : Option (Grid 11) := box36647_10_gram792_run0Rows.map Grid.ofRows
private theorem box36647_10_gram792_run0_eq : (box36647_10_gram791_left.bind (run row36647Orientation.signs 7 0x647274627642425121a474514251)) = box36647_10_gram792_run0 := by decide +kernel

private theorem box36647_10_gram792_run : box36647_10_gram791_left.bind (run row36647Orientation.signs 7 0x647274627642425121a474514251) = box36647_10_gram792_run0 :=
  box36647_10_gram792_run0_eq

def box36647_10_gram792 : Tree 11 := .close 7 0x647274627642425121a474514251
private theorem box36647_10_gram792_checked : box36647_10_gram792.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram791_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram792_run (by decide +kernel)

private def box36647_10_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram791_right.bind (run row36647Orientation.signs 8 0xa264a25442a14251a24142a521a4a254a451))).map Grid.toRows)
private def box36647_10_gram793_run0 : Option (Grid 11) := box36647_10_gram793_run0Rows.map Grid.ofRows
private theorem box36647_10_gram793_run0_eq : (box36647_10_gram791_right.bind (run row36647Orientation.signs 8 0xa264a25442a14251a24142a521a4a254a451)) = box36647_10_gram793_run0 := by decide +kernel

private def box36647_10_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram793_run0.bind (run row36647Orientation.signs 1 0xa264))).map Grid.toRows)
private def box36647_10_gram793_run8 : Option (Grid 11) := box36647_10_gram793_run8Rows.map Grid.ofRows
private theorem box36647_10_gram793_run8_eq : (box36647_10_gram793_run0.bind (run row36647Orientation.signs 1 0xa264)) = box36647_10_gram793_run8 := by decide +kernel

private theorem box36647_10_gram793_run : box36647_10_gram791_right.bind (run row36647Orientation.signs 9 0xa264a25442a14251a24142a521a4a254a451) = box36647_10_gram793_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa264a25442a14251a24142a521a4a254a451 box36647_10_gram793_run0_eq (box36647_10_gram793_run8_eq)

def box36647_10_gram793 : Tree 11 := .close 9 0xa264a25442a14251a24142a521a4a254a451
private theorem box36647_10_gram793_checked : box36647_10_gram793.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram791_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram793_run (by decide +kernel)

def box36647_10_gram791 : Tree 11 := .split 4 0x427642a5a2657652 4 5 (173895602054986) box36647_10_gram792 box36647_10_gram793
private theorem box36647_10_gram791_checked : box36647_10_gram791.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram787_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram791_run box36647_10_gram791_left_eq box36647_10_gram791_right_eq box36647_10_gram792_checked box36647_10_gram793_checked

def box36647_10_gram787 : Tree 11 := .split 2 0x95419564 5 6 (148844954453673) box36647_10_gram788 box36647_10_gram791
private theorem box36647_10_gram787_checked : box36647_10_gram787.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram786_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram787_run box36647_10_gram787_left_eq box36647_10_gram787_right_eq box36647_10_gram788_checked box36647_10_gram791_checked

private def box36647_10_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram786_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_10_gram794_run0 : Option (Grid 11) := box36647_10_gram794_run0Rows.map Grid.ofRows
private theorem box36647_10_gram794_run0_eq : (box36647_10_gram786_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_10_gram794_run0 := by decide +kernel

private theorem box36647_10_gram794_run : box36647_10_gram786_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_10_gram794_run0 :=
  box36647_10_gram794_run0_eq

private def box36647_10_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram794_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram794_left : Option (Grid 11) := box36647_10_gram794_leftRows.map Grid.ofRows
private theorem box36647_10_gram794_left_eq : splitChild? row36647Orientation.signs box36647_10_gram794_run0 0 0 5 6 (148844954453673) false = box36647_10_gram794_left := by decide +kernel

private def box36647_10_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram794_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram794_right : Option (Grid 11) := box36647_10_gram794_rightRows.map Grid.ofRows
private theorem box36647_10_gram794_right_eq : splitChild? row36647Orientation.signs box36647_10_gram794_run0 0 0 5 6 (148844954453673) true = box36647_10_gram794_right := by decide +kernel

private def box36647_10_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram794_left.bind (run row36647Orientation.signs 8 0x6194916491546154546264526152654242a6a265))).map Grid.toRows)
private def box36647_10_gram795_run0 : Option (Grid 11) := box36647_10_gram795_run0Rows.map Grid.ofRows
private theorem box36647_10_gram795_run0_eq : (box36647_10_gram794_left.bind (run row36647Orientation.signs 8 0x6194916491546154546264526152654242a6a265)) = box36647_10_gram795_run0 := by decide +kernel

private def box36647_10_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram795_run0.bind (run row36647Orientation.signs 2 0x61949164))).map Grid.toRows)
private def box36647_10_gram795_run8 : Option (Grid 11) := box36647_10_gram795_run8Rows.map Grid.ofRows
private theorem box36647_10_gram795_run8_eq : (box36647_10_gram795_run0.bind (run row36647Orientation.signs 2 0x61949164)) = box36647_10_gram795_run8 := by decide +kernel

private theorem box36647_10_gram795_run : box36647_10_gram794_left.bind (run row36647Orientation.signs 10 0x6194916491546154546264526152654242a6a265) = box36647_10_gram795_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6194916491546154546264526152654242a6a265 box36647_10_gram795_run0_eq (box36647_10_gram795_run8_eq)

def box36647_10_gram795 : Tree 11 := .close 10 0x6194916491546154546264526152654242a6a265
private theorem box36647_10_gram795_checked : box36647_10_gram795.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram794_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram795_run (by decide +kernel)

private def box36647_10_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram794_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652))).map Grid.toRows)
private def box36647_10_gram796_run0 : Option (Grid 11) := box36647_10_gram796_run0Rows.map Grid.ofRows
private theorem box36647_10_gram796_run0_eq : (box36647_10_gram794_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652)) = box36647_10_gram796_run0 := by decide +kernel

private def box36647_10_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram796_run0.bind (run row36647Orientation.signs 2 0x64727462))).map Grid.toRows)
private def box36647_10_gram796_run8 : Option (Grid 11) := box36647_10_gram796_run8Rows.map Grid.ofRows
private theorem box36647_10_gram796_run8_eq : (box36647_10_gram796_run0.bind (run row36647Orientation.signs 2 0x64727462)) = box36647_10_gram796_run8 := by decide +kernel

private theorem box36647_10_gram796_run : box36647_10_gram794_right.bind (run row36647Orientation.signs 10 0x647274627642425142a521a4a26442a5a2657652) = box36647_10_gram796_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x647274627642425142a521a4a26442a5a2657652 box36647_10_gram796_run0_eq (box36647_10_gram796_run8_eq)

def box36647_10_gram796 : Tree 11 := .close 10 0x647274627642425142a521a4a26442a5a2657652
private theorem box36647_10_gram796_checked : box36647_10_gram796.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram794_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram796_run (by decide +kernel)

def box36647_10_gram794 : Tree 11 := .split 4 0x6194915495419564 5 6 (148844954453673) box36647_10_gram795 box36647_10_gram796
private theorem box36647_10_gram794_checked : box36647_10_gram794.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram786_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram794_run box36647_10_gram794_left_eq box36647_10_gram794_right_eq box36647_10_gram795_checked box36647_10_gram796_checked

def box36647_10_gram786 : Tree 11 := .split 9 0x4251215050414051504140515041a4514051 4 6 (-48642364048421) box36647_10_gram787 box36647_10_gram794
private theorem box36647_10_gram786_checked : box36647_10_gram786.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram776_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram786_run box36647_10_gram786_left_eq box36647_10_gram786_right_eq box36647_10_gram787_checked box36647_10_gram794_checked

def box36647_10_gram776 : Tree 11 := .split 0 0x0 4 5 (148844954453673) box36647_10_gram777 box36647_10_gram786
private theorem box36647_10_gram776_checked : box36647_10_gram776.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram764_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram776_run box36647_10_gram776_left_eq box36647_10_gram776_right_eq box36647_10_gram777_checked box36647_10_gram786_checked

def box36647_10_gram764 : Tree 11 := .split 0 0x0 5 6 (98743659251047) box36647_10_gram765 box36647_10_gram776
theorem box36647_10_gram764_checked : box36647_10_gram764.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram570_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram764_run box36647_10_gram764_left_eq box36647_10_gram764_right_eq box36647_10_gram765_checked box36647_10_gram776_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
