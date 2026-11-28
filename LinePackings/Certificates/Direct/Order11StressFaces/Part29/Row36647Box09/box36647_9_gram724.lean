module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram724_run : box36647_9_gram546_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram546_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram546_right

private def box36647_9_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_right 0 0 5 6 (97923039720421) false).map Grid.toRows)
private def box36647_9_gram724_left : Option (Grid 11) := box36647_9_gram724_leftRows.map Grid.ofRows
private theorem box36647_9_gram724_left_eq : splitChild? row36647Orientation.signs box36647_9_gram546_right 0 0 5 6 (97923039720421) false = box36647_9_gram724_left := by decide +kernel

private def box36647_9_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_right 0 0 5 6 (97923039720421) true).map Grid.toRows)
private def box36647_9_gram724_right : Option (Grid 11) := box36647_9_gram724_rightRows.map Grid.ofRows
private theorem box36647_9_gram724_right_eq : splitChild? row36647Orientation.signs box36647_9_gram546_right 0 0 5 6 (97923039720421) true = box36647_9_gram724_right := by decide +kernel

private def box36647_9_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram724_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_9_gram725_run0 : Option (Grid 11) := box36647_9_gram725_run0Rows.map Grid.ofRows
private theorem box36647_9_gram725_run0_eq : (box36647_9_gram724_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_9_gram725_run0 := by decide +kernel

private theorem box36647_9_gram725_run : box36647_9_gram724_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_9_gram725_run0 :=
  box36647_9_gram725_run0_eq

private def box36647_9_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram725_run0 0 0 4 5 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram725_left : Option (Grid 11) := box36647_9_gram725_leftRows.map Grid.ofRows
private theorem box36647_9_gram725_left_eq : splitChild? row36647Orientation.signs box36647_9_gram725_run0 0 0 4 5 (148219712155363) false = box36647_9_gram725_left := by decide +kernel

private def box36647_9_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram725_run0 0 0 4 5 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram725_right : Option (Grid 11) := box36647_9_gram725_rightRows.map Grid.ofRows
private theorem box36647_9_gram725_right_eq : splitChild? row36647Orientation.signs box36647_9_gram725_run0 0 0 4 5 (148219712155363) true = box36647_9_gram725_right := by decide +kernel

private def box36647_9_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram725_left.bind (run row36647Orientation.signs 3 0x21a661949154))).map Grid.toRows)
private def box36647_9_gram726_run0 : Option (Grid 11) := box36647_9_gram726_run0Rows.map Grid.ofRows
private theorem box36647_9_gram726_run0_eq : (box36647_9_gram725_left.bind (run row36647Orientation.signs 3 0x21a661949154)) = box36647_9_gram726_run0 := by decide +kernel

private theorem box36647_9_gram726_run : box36647_9_gram725_left.bind (run row36647Orientation.signs 3 0x21a661949154) = box36647_9_gram726_run0 :=
  box36647_9_gram726_run0_eq

private def box36647_9_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram726_run0 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram726_left : Option (Grid 11) := box36647_9_gram726_leftRows.map Grid.ofRows
private theorem box36647_9_gram726_left_eq : splitChild? row36647Orientation.signs box36647_9_gram726_run0 0 0 4 6 (-47626367285480) false = box36647_9_gram726_left := by decide +kernel

private def box36647_9_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram726_run0 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram726_right : Option (Grid 11) := box36647_9_gram726_rightRows.map Grid.ofRows
private theorem box36647_9_gram726_right_eq : splitChild? row36647Orientation.signs box36647_9_gram726_run0 0 0 4 6 (-47626367285480) true = box36647_9_gram726_right := by decide +kernel

private def box36647_9_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram726_left.bind (run row36647Orientation.signs 8 0x6542546164514251654121a661a5a2656542425142a621a66194))).map Grid.toRows)
private def box36647_9_gram727_run0 : Option (Grid 11) := box36647_9_gram727_run0Rows.map Grid.ofRows
private theorem box36647_9_gram727_run0_eq : (box36647_9_gram726_left.bind (run row36647Orientation.signs 8 0x6542546164514251654121a661a5a2656542425142a621a66194)) = box36647_9_gram727_run0 := by decide +kernel

private def box36647_9_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram727_run0.bind (run row36647Orientation.signs 5 0x65425461645142516541))).map Grid.toRows)
private def box36647_9_gram727_run8 : Option (Grid 11) := box36647_9_gram727_run8Rows.map Grid.ofRows
private theorem box36647_9_gram727_run8_eq : (box36647_9_gram727_run0.bind (run row36647Orientation.signs 5 0x65425461645142516541)) = box36647_9_gram727_run8 := by decide +kernel

private theorem box36647_9_gram727_run : box36647_9_gram726_left.bind (run row36647Orientation.signs 13 0x6542546164514251654121a661a5a2656542425142a621a66194) = box36647_9_gram727_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6542546164514251654121a661a5a2656542425142a621a66194 box36647_9_gram727_run0_eq (box36647_9_gram727_run8_eq)

def box36647_9_gram727 : Tree 11 := .close 13 0x6542546164514251654121a661a5a2656542425142a621a66194
private theorem box36647_9_gram727_checked : box36647_9_gram727.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram726_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram727_run (by decide +kernel)

private def box36647_9_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram726_right.bind (run row36647Orientation.signs 4 0x6541619461526541))).map Grid.toRows)
private def box36647_9_gram728_run0 : Option (Grid 11) := box36647_9_gram728_run0Rows.map Grid.ofRows
private theorem box36647_9_gram728_run0_eq : (box36647_9_gram726_right.bind (run row36647Orientation.signs 4 0x6541619461526541)) = box36647_9_gram728_run0 := by decide +kernel

private theorem box36647_9_gram728_run : box36647_9_gram726_right.bind (run row36647Orientation.signs 4 0x6541619461526541) = box36647_9_gram728_run0 :=
  box36647_9_gram728_run0_eq

def box36647_9_gram728 : Tree 11 := .close 4 0x6541619461526541
private theorem box36647_9_gram728_checked : box36647_9_gram728.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram726_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram728_run (by decide +kernel)

def box36647_9_gram726 : Tree 11 := .split 3 0x21a661949154 4 6 (-47626367285480) box36647_9_gram727 box36647_9_gram728
private theorem box36647_9_gram726_checked : box36647_9_gram726.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram725_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram726_run box36647_9_gram726_left_eq box36647_9_gram726_right_eq box36647_9_gram727_checked box36647_9_gram728_checked

private def box36647_9_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram725_right.bind (run row36647Orientation.signs 8 0x9154425195412150504191544051954150414051504142a6a4514051))).map Grid.toRows)
private def box36647_9_gram729_run0 : Option (Grid 11) := box36647_9_gram729_run0Rows.map Grid.ofRows
private theorem box36647_9_gram729_run0_eq : (box36647_9_gram725_right.bind (run row36647Orientation.signs 8 0x9154425195412150504191544051954150414051504142a6a4514051)) = box36647_9_gram729_run0 := by decide +kernel

private def box36647_9_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram729_run0.bind (run row36647Orientation.signs 6 0x915442519541215050419154))).map Grid.toRows)
private def box36647_9_gram729_run8 : Option (Grid 11) := box36647_9_gram729_run8Rows.map Grid.ofRows
private theorem box36647_9_gram729_run8_eq : (box36647_9_gram729_run0.bind (run row36647Orientation.signs 6 0x915442519541215050419154)) = box36647_9_gram729_run8 := by decide +kernel

private theorem box36647_9_gram729_run : box36647_9_gram725_right.bind (run row36647Orientation.signs 14 0x9154425195412150504191544051954150414051504142a6a4514051) = box36647_9_gram729_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9154425195412150504191544051954150414051504142a6a4514051 box36647_9_gram729_run0_eq (box36647_9_gram729_run8_eq)

private def box36647_9_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram729_run8 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram729_left : Option (Grid 11) := box36647_9_gram729_leftRows.map Grid.ofRows
private theorem box36647_9_gram729_left_eq : splitChild? row36647Orientation.signs box36647_9_gram729_run8 0 0 4 6 (-47626367285480) false = box36647_9_gram729_left := by decide +kernel

private def box36647_9_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram729_run8 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram729_right : Option (Grid 11) := box36647_9_gram729_rightRows.map Grid.ofRows
private theorem box36647_9_gram729_right_eq : splitChild? row36647Orientation.signs box36647_9_gram729_run8 0 0 4 6 (-47626367285480) true = box36647_9_gram729_right := by decide +kernel

private def box36647_9_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram729_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_9_gram730_run0 : Option (Grid 11) := box36647_9_gram730_run0Rows.map Grid.ofRows
private theorem box36647_9_gram730_run0_eq : (box36647_9_gram729_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_9_gram730_run0 := by decide +kernel

private theorem box36647_9_gram730_run : box36647_9_gram729_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_9_gram730_run0 :=
  box36647_9_gram730_run0_eq

private def box36647_9_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram730_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram730_left : Option (Grid 11) := box36647_9_gram730_leftRows.map Grid.ofRows
private theorem box36647_9_gram730_left_eq : splitChild? row36647Orientation.signs box36647_9_gram730_run0 0 0 5 6 (47626367285479) false = box36647_9_gram730_left := by decide +kernel

private def box36647_9_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram730_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram730_right : Option (Grid 11) := box36647_9_gram730_rightRows.map Grid.ofRows
private theorem box36647_9_gram730_right_eq : splitChild? row36647Orientation.signs box36647_9_gram730_run0 0 0 5 6 (47626367285479) true = box36647_9_gram730_right := by decide +kernel

private def box36647_9_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram730_left.bind (run row36647Orientation.signs 4 0x61949164615461a5))).map Grid.toRows)
private def box36647_9_gram731_run0 : Option (Grid 11) := box36647_9_gram731_run0Rows.map Grid.ofRows
private theorem box36647_9_gram731_run0_eq : (box36647_9_gram730_left.bind (run row36647Orientation.signs 4 0x61949164615461a5)) = box36647_9_gram731_run0 := by decide +kernel

private theorem box36647_9_gram731_run : box36647_9_gram730_left.bind (run row36647Orientation.signs 4 0x61949164615461a5) = box36647_9_gram731_run0 :=
  box36647_9_gram731_run0_eq

def box36647_9_gram731 : Tree 11 := .close 4 0x61949164615461a5
private theorem box36647_9_gram731_checked : box36647_9_gram731.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram730_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram731_run (by decide +kernel)

private def box36647_9_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram730_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_9_gram732_run0 : Option (Grid 11) := box36647_9_gram732_run0Rows.map Grid.ofRows
private theorem box36647_9_gram732_run0_eq : (box36647_9_gram730_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_9_gram732_run0 := by decide +kernel

private theorem box36647_9_gram732_run : box36647_9_gram730_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_9_gram732_run0 :=
  box36647_9_gram732_run0_eq

private def box36647_9_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram732_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram732_left : Option (Grid 11) := box36647_9_gram732_leftRows.map Grid.ofRows
private theorem box36647_9_gram732_left_eq : splitChild? row36647Orientation.signs box36647_9_gram732_run0 0 0 4 5 (173368048372834) false = box36647_9_gram732_left := by decide +kernel

private def box36647_9_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram732_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram732_right : Option (Grid 11) := box36647_9_gram732_rightRows.map Grid.ofRows
private theorem box36647_9_gram732_right_eq : splitChild? row36647Orientation.signs box36647_9_gram732_run0 0 0 4 5 (173368048372834) true = box36647_9_gram732_right := by decide +kernel

private def box36647_9_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram732_left.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_9_gram733_run0 : Option (Grid 11) := box36647_9_gram733_run0Rows.map Grid.ofRows
private theorem box36647_9_gram733_run0_eq : (box36647_9_gram732_left.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_9_gram733_run0 := by decide +kernel

private theorem box36647_9_gram733_run : box36647_9_gram732_left.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_9_gram733_run0 :=
  box36647_9_gram733_run0_eq

def box36647_9_gram733 : Tree 11 := .close 3 0x645265424251
private theorem box36647_9_gram733_checked : box36647_9_gram733.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram732_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram733_run (by decide +kernel)

private def box36647_9_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram732_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_9_gram734_run0 : Option (Grid 11) := box36647_9_gram734_run0Rows.map Grid.ofRows
private theorem box36647_9_gram734_run0_eq : (box36647_9_gram732_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_9_gram734_run0 := by decide +kernel

private theorem box36647_9_gram734_run : box36647_9_gram732_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_9_gram734_run0 :=
  box36647_9_gram734_run0_eq

def box36647_9_gram734 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_9_gram734_checked : box36647_9_gram734.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram732_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram734_run (by decide +kernel)

def box36647_9_gram732 : Tree 11 := .split 1 0x6152 4 5 (173368048372834) box36647_9_gram733 box36647_9_gram734
private theorem box36647_9_gram732_checked : box36647_9_gram732.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram730_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram732_run box36647_9_gram732_left_eq box36647_9_gram732_right_eq box36647_9_gram733_checked box36647_9_gram734_checked

def box36647_9_gram730 : Tree 11 := .split 2 0x42a66194 5 6 (47626367285479) box36647_9_gram731 box36647_9_gram732
private theorem box36647_9_gram730_checked : box36647_9_gram730.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram729_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram730_run box36647_9_gram730_left_eq box36647_9_gram730_right_eq box36647_9_gram731_checked box36647_9_gram732_checked

private def box36647_9_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram729_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462))).map Grid.toRows)
private def box36647_9_gram735_run0 : Option (Grid 11) := box36647_9_gram735_run0Rows.map Grid.ofRows
private theorem box36647_9_gram735_run0_eq : (box36647_9_gram729_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462)) = box36647_9_gram735_run0 := by decide +kernel

private theorem box36647_9_gram735_run : box36647_9_gram729_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462) = box36647_9_gram735_run0 :=
  box36647_9_gram735_run0_eq

def box36647_9_gram735 : Tree 11 := .close 8 0x65424251654154a642a621a66194a462
private theorem box36647_9_gram735_checked : box36647_9_gram735.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram729_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram735_run (by decide +kernel)

def box36647_9_gram729 : Tree 11 := .split 14 0x9154425195412150504191544051954150414051504142a6a4514051 4 6 (-47626367285480) box36647_9_gram730 box36647_9_gram735
private theorem box36647_9_gram729_checked : box36647_9_gram729.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram725_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram729_run box36647_9_gram729_left_eq box36647_9_gram729_right_eq box36647_9_gram730_checked box36647_9_gram735_checked

def box36647_9_gram725 : Tree 11 := .split 2 0x61a5a265 4 5 (148219712155363) box36647_9_gram726 box36647_9_gram729
private theorem box36647_9_gram725_checked : box36647_9_gram725.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram724_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram725_run box36647_9_gram725_left_eq box36647_9_gram725_right_eq box36647_9_gram726_checked box36647_9_gram729_checked

private theorem box36647_9_gram736_run : box36647_9_gram724_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram724_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram724_right

private def box36647_9_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram724_right 0 0 4 5 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram736_left : Option (Grid 11) := box36647_9_gram736_leftRows.map Grid.ofRows
private theorem box36647_9_gram736_left_eq : splitChild? row36647Orientation.signs box36647_9_gram724_right 0 0 4 5 (148219712155363) false = box36647_9_gram736_left := by decide +kernel

private def box36647_9_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram724_right 0 0 4 5 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram736_right : Option (Grid 11) := box36647_9_gram736_rightRows.map Grid.ofRows
private theorem box36647_9_gram736_right_eq : splitChild? row36647Orientation.signs box36647_9_gram724_right 0 0 4 5 (148219712155363) true = box36647_9_gram736_right := by decide +kernel

private theorem box36647_9_gram737_run : box36647_9_gram736_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram736_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram736_left

private def box36647_9_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram736_left 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram737_left : Option (Grid 11) := box36647_9_gram737_leftRows.map Grid.ofRows
private theorem box36647_9_gram737_left_eq : splitChild? row36647Orientation.signs box36647_9_gram736_left 0 0 4 6 (-47626367285480) false = box36647_9_gram737_left := by decide +kernel

private def box36647_9_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram736_left 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram737_right : Option (Grid 11) := box36647_9_gram737_rightRows.map Grid.ofRows
private theorem box36647_9_gram737_right_eq : splitChild? row36647Orientation.signs box36647_9_gram736_left 0 0 4 6 (-47626367285480) true = box36647_9_gram737_right := by decide +kernel

private def box36647_9_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram737_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_9_gram738_run0 : Option (Grid 11) := box36647_9_gram738_run0Rows.map Grid.ofRows
private theorem box36647_9_gram738_run0_eq : (box36647_9_gram737_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_9_gram738_run0 := by decide +kernel

private theorem box36647_9_gram738_run : box36647_9_gram737_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_9_gram738_run0 :=
  box36647_9_gram738_run0_eq

private def box36647_9_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram738_run0 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram738_left : Option (Grid 11) := box36647_9_gram738_leftRows.map Grid.ofRows
private theorem box36647_9_gram738_left_eq : splitChild? row36647Orientation.signs box36647_9_gram738_run0 0 0 5 6 (148219712155363) false = box36647_9_gram738_left := by decide +kernel

private def box36647_9_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram738_run0 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram738_right : Option (Grid 11) := box36647_9_gram738_rightRows.map Grid.ofRows
private theorem box36647_9_gram738_right_eq : splitChild? row36647Orientation.signs box36647_9_gram738_run0 0 0 5 6 (148219712155363) true = box36647_9_gram738_right := by decide +kernel

private def box36647_9_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram738_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a5a265))).map Grid.toRows)
private def box36647_9_gram739_run0 : Option (Grid 11) := box36647_9_gram739_run0Rows.map Grid.ofRows
private theorem box36647_9_gram739_run0_eq : (box36647_9_gram738_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a5a265)) = box36647_9_gram739_run0 := by decide +kernel

private theorem box36647_9_gram739_run : box36647_9_gram738_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a5a265) = box36647_9_gram739_run0 :=
  box36647_9_gram739_run0_eq

private def box36647_9_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram739_run0 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram739_left : Option (Grid 11) := box36647_9_gram739_leftRows.map Grid.ofRows
private theorem box36647_9_gram739_left_eq : splitChild? row36647Orientation.signs box36647_9_gram739_run0 0 0 4 5 (123071375937892) false = box36647_9_gram739_left := by decide +kernel

private def box36647_9_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram739_run0 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram739_right : Option (Grid 11) := box36647_9_gram739_rightRows.map Grid.ofRows
private theorem box36647_9_gram739_right_eq : splitChild? row36647Orientation.signs box36647_9_gram739_run0 0 0 4 5 (123071375937892) true = box36647_9_gram739_right := by decide +kernel

private def box36647_9_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram739_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251))).map Grid.toRows)
private def box36647_9_gram740_run0 : Option (Grid 11) := box36647_9_gram740_run0Rows.map Grid.ofRows
private theorem box36647_9_gram740_run0_eq : (box36647_9_gram739_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251)) = box36647_9_gram740_run0 := by decide +kernel

private theorem box36647_9_gram740_run : box36647_9_gram739_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251) = box36647_9_gram740_run0 :=
  box36647_9_gram740_run0_eq

def box36647_9_gram740 : Tree 11 := .close 6 0x425121a5a265426565424251
private theorem box36647_9_gram740_checked : box36647_9_gram740.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram739_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram740_run (by decide +kernel)

private def box36647_9_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram739_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451))).map Grid.toRows)
private def box36647_9_gram741_run0 : Option (Grid 11) := box36647_9_gram741_run0Rows.map Grid.ofRows
private theorem box36647_9_gram741_run0_eq : (box36647_9_gram739_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451)) = box36647_9_gram741_run0 := by decide +kernel

private theorem box36647_9_gram741_run : box36647_9_gram739_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451) = box36647_9_gram741_run0 :=
  box36647_9_gram741_run0_eq

def box36647_9_gram741 : Tree 11 := .close 7 0x6542425142a621a661949154a451
private theorem box36647_9_gram741_checked : box36647_9_gram741.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram739_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram741_run (by decide +kernel)

def box36647_9_gram739 : Tree 11 := .split 6 0x615221a6615242a621a5a265 4 5 (123071375937892) box36647_9_gram740 box36647_9_gram741
private theorem box36647_9_gram739_checked : box36647_9_gram739.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram738_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram739_run box36647_9_gram739_left_eq box36647_9_gram739_right_eq box36647_9_gram740_checked box36647_9_gram741_checked

private def box36647_9_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram738_right.bind (run row36647Orientation.signs 8 0x7294726464727462764242512150927642767694647274625062605242979276769464727462506260524251215042977694746250626052425121504297746250626052425121505062605242969276506276526052))).map Grid.toRows)
private def box36647_9_gram742_run0 : Option (Grid 11) := box36647_9_gram742_run0Rows.map Grid.ofRows
private theorem box36647_9_gram742_run0_eq : (box36647_9_gram738_right.bind (run row36647Orientation.signs 8 0x7294726464727462764242512150927642767694647274625062605242979276769464727462506260524251215042977694746250626052425121504297746250626052425121505062605242969276506276526052)) = box36647_9_gram742_run0 := by decide +kernel

private def box36647_9_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram742_run0.bind (run row36647Orientation.signs 8 0x72947264647274627642425121509276427676946472746250626052429792767694647274625062605242512150429776947462506260524251215042977462506260524251))).map Grid.toRows)
private def box36647_9_gram742_run8 : Option (Grid 11) := box36647_9_gram742_run8Rows.map Grid.ofRows
private theorem box36647_9_gram742_run8_eq : (box36647_9_gram742_run0.bind (run row36647Orientation.signs 8 0x72947264647274627642425121509276427676946472746250626052429792767694647274625062605242512150429776947462506260524251215042977462506260524251)) = box36647_9_gram742_run8 := by decide +kernel

private def box36647_9_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram742_run8.bind (run row36647Orientation.signs 8 0x729472646472746276424251215092764276769464727462506260524297927676946472746250626052425121504297769474625062))).map Grid.toRows)
private def box36647_9_gram742_run16 : Option (Grid 11) := box36647_9_gram742_run16Rows.map Grid.ofRows
private theorem box36647_9_gram742_run16_eq : (box36647_9_gram742_run8.bind (run row36647Orientation.signs 8 0x729472646472746276424251215092764276769464727462506260524297927676946472746250626052425121504297769474625062)) = box36647_9_gram742_run16 := by decide +kernel

private def box36647_9_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram742_run16.bind (run row36647Orientation.signs 8 0x7294726464727462764242512150927642767694647274625062605242979276769464727462))).map Grid.toRows)
private def box36647_9_gram742_run24 : Option (Grid 11) := box36647_9_gram742_run24Rows.map Grid.ofRows
private theorem box36647_9_gram742_run24_eq : (box36647_9_gram742_run16.bind (run row36647Orientation.signs 8 0x7294726464727462764242512150927642767694647274625062605242979276769464727462)) = box36647_9_gram742_run24 := by decide +kernel

private def box36647_9_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram742_run24.bind (run row36647Orientation.signs 8 0x72947264647274627642425121509276427676946472))).map Grid.toRows)
private def box36647_9_gram742_run32 : Option (Grid 11) := box36647_9_gram742_run32Rows.map Grid.ofRows
private theorem box36647_9_gram742_run32_eq : (box36647_9_gram742_run24.bind (run row36647Orientation.signs 8 0x72947264647274627642425121509276427676946472)) = box36647_9_gram742_run32 := by decide +kernel

private def box36647_9_gram742_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram742_run32.bind (run row36647Orientation.signs 3 0x729472646472))).map Grid.toRows)
private def box36647_9_gram742_run40 : Option (Grid 11) := box36647_9_gram742_run40Rows.map Grid.ofRows
private theorem box36647_9_gram742_run40_eq : (box36647_9_gram742_run32.bind (run row36647Orientation.signs 3 0x729472646472)) = box36647_9_gram742_run40 := by decide +kernel

private theorem box36647_9_gram742_run : box36647_9_gram738_right.bind (run row36647Orientation.signs 43 0x7294726464727462764242512150927642767694647274625062605242979276769464727462506260524251215042977694746250626052425121504297746250626052425121505062605242969276506276526052) = box36647_9_gram742_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7294726464727462764242512150927642767694647274625062605242979276769464727462506260524251215042977694746250626052425121504297746250626052425121505062605242969276506276526052 box36647_9_gram742_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x72947264647274627642425121509276427676946472746250626052429792767694647274625062605242512150429776947462506260524251215042977462506260524251 box36647_9_gram742_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x729472646472746276424251215092764276769464727462506260524297927676946472746250626052425121504297769474625062 box36647_9_gram742_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7294726464727462764242512150927642767694647274625062605242979276769464727462 box36647_9_gram742_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x72947264647274627642425121509276427676946472 box36647_9_gram742_run32_eq (box36647_9_gram742_run40_eq)))))

def box36647_9_gram742 : Tree 11 := .close 43 0x7294726464727462764242512150927642767694647274625062605242979276769464727462506260524251215042977694746250626052425121504297746250626052425121505062605242969276506276526052
private theorem box36647_9_gram742_checked : box36647_9_gram742.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram738_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram742_run (by decide +kernel)

def box36647_9_gram738 : Tree 11 := .split 3 0x619491549564 5 6 (148219712155363) box36647_9_gram739 box36647_9_gram742
private theorem box36647_9_gram738_checked : box36647_9_gram738.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram737_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram738_run box36647_9_gram738_left_eq box36647_9_gram738_right_eq box36647_9_gram739_checked box36647_9_gram742_checked

private theorem box36647_9_gram743_run : box36647_9_gram737_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram737_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram737_right

private def box36647_9_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram737_right 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram743_left : Option (Grid 11) := box36647_9_gram743_leftRows.map Grid.ofRows
private theorem box36647_9_gram743_left_eq : splitChild? row36647Orientation.signs box36647_9_gram737_right 0 0 5 6 (148219712155363) false = box36647_9_gram743_left := by decide +kernel

private def box36647_9_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram737_right 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram743_right : Option (Grid 11) := box36647_9_gram743_rightRows.map Grid.ofRows
private theorem box36647_9_gram743_right_eq : splitChild? row36647Orientation.signs box36647_9_gram737_right 0 0 5 6 (148219712155363) true = box36647_9_gram743_right := by decide +kernel

private def box36647_9_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram743_left.bind (run row36647Orientation.signs 5 0x6452425142a621a5a265))).map Grid.toRows)
private def box36647_9_gram744_run0 : Option (Grid 11) := box36647_9_gram744_run0Rows.map Grid.ofRows
private theorem box36647_9_gram744_run0_eq : (box36647_9_gram743_left.bind (run row36647Orientation.signs 5 0x6452425142a621a5a265)) = box36647_9_gram744_run0 := by decide +kernel

private theorem box36647_9_gram744_run : box36647_9_gram743_left.bind (run row36647Orientation.signs 5 0x6452425142a621a5a265) = box36647_9_gram744_run0 :=
  box36647_9_gram744_run0_eq

def box36647_9_gram744 : Tree 11 := .close 5 0x6452425142a621a5a265
private theorem box36647_9_gram744_checked : box36647_9_gram744.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram743_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram744_run (by decide +kernel)

private def box36647_9_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram743_right.bind (run row36647Orientation.signs 8 0x4296927642767462764242514296927621a5a2657652))).map Grid.toRows)
private def box36647_9_gram745_run0 : Option (Grid 11) := box36647_9_gram745_run0Rows.map Grid.ofRows
private theorem box36647_9_gram745_run0_eq : (box36647_9_gram743_right.bind (run row36647Orientation.signs 8 0x4296927642767462764242514296927621a5a2657652)) = box36647_9_gram745_run0 := by decide +kernel

private def box36647_9_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram745_run0.bind (run row36647Orientation.signs 3 0x429692764276))).map Grid.toRows)
private def box36647_9_gram745_run8 : Option (Grid 11) := box36647_9_gram745_run8Rows.map Grid.ofRows
private theorem box36647_9_gram745_run8_eq : (box36647_9_gram745_run0.bind (run row36647Orientation.signs 3 0x429692764276)) = box36647_9_gram745_run8 := by decide +kernel

private theorem box36647_9_gram745_run : box36647_9_gram743_right.bind (run row36647Orientation.signs 11 0x4296927642767462764242514296927621a5a2657652) = box36647_9_gram745_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x4296927642767462764242514296927621a5a2657652 box36647_9_gram745_run0_eq (box36647_9_gram745_run8_eq)

def box36647_9_gram745 : Tree 11 := .close 11 0x4296927642767462764242514296927621a5a2657652
private theorem box36647_9_gram745_checked : box36647_9_gram745.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram743_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram745_run (by decide +kernel)

def box36647_9_gram743 : Tree 11 := .split 0 0x0 5 6 (148219712155363) box36647_9_gram744 box36647_9_gram745
private theorem box36647_9_gram743_checked : box36647_9_gram743.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram737_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram743_run box36647_9_gram743_left_eq box36647_9_gram743_right_eq box36647_9_gram744_checked box36647_9_gram745_checked

def box36647_9_gram737 : Tree 11 := .split 0 0x0 4 6 (-47626367285480) box36647_9_gram738 box36647_9_gram743
private theorem box36647_9_gram737_checked : box36647_9_gram737.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram736_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram737_run box36647_9_gram737_left_eq box36647_9_gram737_right_eq box36647_9_gram738_checked box36647_9_gram743_checked

private def box36647_9_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram736_right.bind (run row36647Orientation.signs 7 0x42512150504140515041a4514051))).map Grid.toRows)
private def box36647_9_gram746_run0 : Option (Grid 11) := box36647_9_gram746_run0Rows.map Grid.ofRows
private theorem box36647_9_gram746_run0_eq : (box36647_9_gram736_right.bind (run row36647Orientation.signs 7 0x42512150504140515041a4514051)) = box36647_9_gram746_run0 := by decide +kernel

private theorem box36647_9_gram746_run : box36647_9_gram736_right.bind (run row36647Orientation.signs 7 0x42512150504140515041a4514051) = box36647_9_gram746_run0 :=
  box36647_9_gram746_run0_eq

private def box36647_9_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram746_run0 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram746_left : Option (Grid 11) := box36647_9_gram746_leftRows.map Grid.ofRows
private theorem box36647_9_gram746_left_eq : splitChild? row36647Orientation.signs box36647_9_gram746_run0 0 0 4 6 (-47626367285480) false = box36647_9_gram746_left := by decide +kernel

private def box36647_9_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram746_run0 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram746_right : Option (Grid 11) := box36647_9_gram746_rightRows.map Grid.ofRows
private theorem box36647_9_gram746_right_eq : splitChild? row36647Orientation.signs box36647_9_gram746_run0 0 0 4 6 (-47626367285480) true = box36647_9_gram746_right := by decide +kernel

private def box36647_9_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram746_left.bind (run row36647Orientation.signs 4 0x9541915495419564))).map Grid.toRows)
private def box36647_9_gram747_run0 : Option (Grid 11) := box36647_9_gram747_run0Rows.map Grid.ofRows
private theorem box36647_9_gram747_run0_eq : (box36647_9_gram746_left.bind (run row36647Orientation.signs 4 0x9541915495419564)) = box36647_9_gram747_run0 := by decide +kernel

private theorem box36647_9_gram747_run : box36647_9_gram746_left.bind (run row36647Orientation.signs 4 0x9541915495419564) = box36647_9_gram747_run0 :=
  box36647_9_gram747_run0_eq

private def box36647_9_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram747_run0 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram747_left : Option (Grid 11) := box36647_9_gram747_leftRows.map Grid.ofRows
private theorem box36647_9_gram747_left_eq : splitChild? row36647Orientation.signs box36647_9_gram747_run0 0 0 5 6 (148219712155363) false = box36647_9_gram747_left := by decide +kernel

private def box36647_9_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram747_run0 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram747_right : Option (Grid 11) := box36647_9_gram747_rightRows.map Grid.ofRows
private theorem box36647_9_gram747_right_eq : splitChild? row36647Orientation.signs box36647_9_gram747_run0 0 0 5 6 (148219712155363) true = box36647_9_gram747_right := by decide +kernel

private def box36647_9_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram747_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_9_gram748_run0 : Option (Grid 11) := box36647_9_gram748_run0Rows.map Grid.ofRows
private theorem box36647_9_gram748_run0_eq : (box36647_9_gram747_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_9_gram748_run0 := by decide +kernel

private theorem box36647_9_gram748_run : box36647_9_gram747_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_9_gram748_run0 :=
  box36647_9_gram748_run0_eq

private def box36647_9_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram748_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram748_left : Option (Grid 11) := box36647_9_gram748_leftRows.map Grid.ofRows
private theorem box36647_9_gram748_left_eq : splitChild? row36647Orientation.signs box36647_9_gram748_run0 0 0 4 5 (173368048372834) false = box36647_9_gram748_left := by decide +kernel

private def box36647_9_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram748_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram748_right : Option (Grid 11) := box36647_9_gram748_rightRows.map Grid.ofRows
private theorem box36647_9_gram748_right_eq : splitChild? row36647Orientation.signs box36647_9_gram748_run0 0 0 4 5 (173368048372834) true = box36647_9_gram748_right := by decide +kernel

private def box36647_9_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram748_left.bind (run row36647Orientation.signs 8 0x21a5a265216561a421a46194a264a1649164645261526542425121a661949154))).map Grid.toRows)
private def box36647_9_gram749_run0 : Option (Grid 11) := box36647_9_gram749_run0Rows.map Grid.ofRows
private theorem box36647_9_gram749_run0_eq : (box36647_9_gram748_left.bind (run row36647Orientation.signs 8 0x21a5a265216561a421a46194a264a1649164645261526542425121a661949154)) = box36647_9_gram749_run0 := by decide +kernel

private def box36647_9_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram749_run0.bind (run row36647Orientation.signs 8 0x21a5a265216561a421a46194a264a164))).map Grid.toRows)
private def box36647_9_gram749_run8 : Option (Grid 11) := box36647_9_gram749_run8Rows.map Grid.ofRows
private theorem box36647_9_gram749_run8_eq : (box36647_9_gram749_run0.bind (run row36647Orientation.signs 8 0x21a5a265216561a421a46194a264a164)) = box36647_9_gram749_run8 := by decide +kernel

private theorem box36647_9_gram749_run : box36647_9_gram748_left.bind (run row36647Orientation.signs 16 0x21a5a265216561a421a46194a264a1649164645261526542425121a661949154) = box36647_9_gram749_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x21a5a265216561a421a46194a264a1649164645261526542425121a661949154 box36647_9_gram749_run0_eq (box36647_9_gram749_run8_eq)

def box36647_9_gram749 : Tree 11 := .close 16 0x21a5a265216561a421a46194a264a1649164645261526542425121a661949154
private theorem box36647_9_gram749_checked : box36647_9_gram749.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram748_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram749_run (by decide +kernel)

private def box36647_9_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram748_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_9_gram750_run0 : Option (Grid 11) := box36647_9_gram750_run0Rows.map Grid.ofRows
private theorem box36647_9_gram750_run0_eq : (box36647_9_gram748_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541)) = box36647_9_gram750_run0 := by decide +kernel

private theorem box36647_9_gram750_run : box36647_9_gram748_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541) = box36647_9_gram750_run0 :=
  box36647_9_gram750_run0_eq

def box36647_9_gram750 : Tree 11 := .close 7 0x615221a661a461949154a4519541
private theorem box36647_9_gram750_checked : box36647_9_gram750.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram748_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram750_run (by decide +kernel)

def box36647_9_gram748 : Tree 11 := .split 3 0x42a6a2656152 4 5 (173368048372834) box36647_9_gram749 box36647_9_gram750
private theorem box36647_9_gram748_checked : box36647_9_gram748.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram747_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram748_run box36647_9_gram748_left_eq box36647_9_gram748_right_eq box36647_9_gram749_checked box36647_9_gram750_checked

private def box36647_9_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram747_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652))).map Grid.toRows)
private def box36647_9_gram751_run0 : Option (Grid 11) := box36647_9_gram751_run0Rows.map Grid.ofRows
private theorem box36647_9_gram751_run0_eq : (box36647_9_gram747_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652)) = box36647_9_gram751_run0 := by decide +kernel

private theorem box36647_9_gram751_run : box36647_9_gram747_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652) = box36647_9_gram751_run0 :=
  box36647_9_gram751_run0_eq

private def box36647_9_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram751_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram751_left : Option (Grid 11) := box36647_9_gram751_leftRows.map Grid.ofRows
private theorem box36647_9_gram751_left_eq : splitChild? row36647Orientation.signs box36647_9_gram751_run0 0 0 4 5 (173368048372834) false = box36647_9_gram751_left := by decide +kernel

private def box36647_9_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram751_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram751_right : Option (Grid 11) := box36647_9_gram751_rightRows.map Grid.ofRows
private theorem box36647_9_gram751_right_eq : splitChild? row36647Orientation.signs box36647_9_gram751_run0 0 0 4 5 (173368048372834) true = box36647_9_gram751_right := by decide +kernel

private def box36647_9_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram751_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251))).map Grid.toRows)
private def box36647_9_gram752_run0 : Option (Grid 11) := box36647_9_gram752_run0Rows.map Grid.ofRows
private theorem box36647_9_gram752_run0_eq : (box36647_9_gram751_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251)) = box36647_9_gram752_run0 := by decide +kernel

private theorem box36647_9_gram752_run : box36647_9_gram751_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251) = box36647_9_gram752_run0 :=
  box36647_9_gram752_run0_eq

def box36647_9_gram752 : Tree 11 := .close 7 0x647274627642425121a4a2644251
private theorem box36647_9_gram752_checked : box36647_9_gram752.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram751_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram752_run (by decide +kernel)

private def box36647_9_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram751_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a271425121a47154a4517451))).map Grid.toRows)
private def box36647_9_gram753_run0 : Option (Grid 11) := box36647_9_gram753_run0Rows.map Grid.ofRows
private theorem box36647_9_gram753_run0_eq : (box36647_9_gram751_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a271425121a47154a4517451)) = box36647_9_gram753_run0 := by decide +kernel

private def box36647_9_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram753_run0.bind (run row36647Orientation.signs 2 0xa264a254))).map Grid.toRows)
private def box36647_9_gram753_run8 : Option (Grid 11) := box36647_9_gram753_run8Rows.map Grid.ofRows
private theorem box36647_9_gram753_run8_eq : (box36647_9_gram753_run0.bind (run row36647Orientation.signs 2 0xa264a254)) = box36647_9_gram753_run8 := by decide +kernel

private theorem box36647_9_gram753_run : box36647_9_gram751_right.bind (run row36647Orientation.signs 10 0xa264a254a45242a1a271425121a47154a4517451) = box36647_9_gram753_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa264a254a45242a1a271425121a47154a4517451 box36647_9_gram753_run0_eq (box36647_9_gram753_run8_eq)

def box36647_9_gram753 : Tree 11 := .close 10 0xa264a254a45242a1a271425121a47154a4517451
private theorem box36647_9_gram753_checked : box36647_9_gram753.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram751_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram753_run (by decide +kernel)

def box36647_9_gram751 : Tree 11 := .split 5 0x71a2427642a5a2657652 4 5 (173368048372834) box36647_9_gram752 box36647_9_gram753
private theorem box36647_9_gram751_checked : box36647_9_gram751.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram747_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram751_run box36647_9_gram751_left_eq box36647_9_gram751_right_eq box36647_9_gram752_checked box36647_9_gram753_checked

def box36647_9_gram747 : Tree 11 := .split 4 0x9541915495419564 5 6 (148219712155363) box36647_9_gram748 box36647_9_gram751
private theorem box36647_9_gram747_checked : box36647_9_gram747.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram746_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram747_run box36647_9_gram747_left_eq box36647_9_gram747_right_eq box36647_9_gram748_checked box36647_9_gram751_checked

private def box36647_9_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram746_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564))).map Grid.toRows)
private def box36647_9_gram754_run0 : Option (Grid 11) := box36647_9_gram754_run0Rows.map Grid.ofRows
private theorem box36647_9_gram754_run0_eq : (box36647_9_gram746_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564)) = box36647_9_gram754_run0 := by decide +kernel

private theorem box36647_9_gram754_run : box36647_9_gram746_right.bind (run row36647Orientation.signs 8 0x61949154954191549541915495419564) = box36647_9_gram754_run0 :=
  box36647_9_gram754_run0_eq

private def box36647_9_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram754_run0 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram754_left : Option (Grid 11) := box36647_9_gram754_leftRows.map Grid.ofRows
private theorem box36647_9_gram754_left_eq : splitChild? row36647Orientation.signs box36647_9_gram754_run0 0 0 5 6 (148219712155363) false = box36647_9_gram754_left := by decide +kernel

private def box36647_9_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram754_run0 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram754_right : Option (Grid 11) := box36647_9_gram754_rightRows.map Grid.ofRows
private theorem box36647_9_gram754_right_eq : splitChild? row36647Orientation.signs box36647_9_gram754_run0 0 0 5 6 (148219712155363) true = box36647_9_gram754_right := by decide +kernel

private def box36647_9_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram754_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152))).map Grid.toRows)
private def box36647_9_gram755_run0 : Option (Grid 11) := box36647_9_gram755_run0Rows.map Grid.ofRows
private theorem box36647_9_gram755_run0_eq : (box36647_9_gram754_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152)) = box36647_9_gram755_run0 := by decide +kernel

private theorem box36647_9_gram755_run : box36647_9_gram754_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152) = box36647_9_gram755_run0 :=
  box36647_9_gram755_run0_eq

def box36647_9_gram755 : Tree 11 := .close 7 0xa054a4625462a46142a6a2656152
private theorem box36647_9_gram755_checked : box36647_9_gram755.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram754_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram755_run (by decide +kernel)

private def box36647_9_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram754_right.bind (run row36647Orientation.signs 8 0x6472746276527642425142a521a4a26442a5a265))).map Grid.toRows)
private def box36647_9_gram756_run0 : Option (Grid 11) := box36647_9_gram756_run0Rows.map Grid.ofRows
private theorem box36647_9_gram756_run0_eq : (box36647_9_gram754_right.bind (run row36647Orientation.signs 8 0x6472746276527642425142a521a4a26442a5a265)) = box36647_9_gram756_run0 := by decide +kernel

private def box36647_9_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram756_run0.bind (run row36647Orientation.signs 2 0x64727462))).map Grid.toRows)
private def box36647_9_gram756_run8 : Option (Grid 11) := box36647_9_gram756_run8Rows.map Grid.ofRows
private theorem box36647_9_gram756_run8_eq : (box36647_9_gram756_run0.bind (run row36647Orientation.signs 2 0x64727462)) = box36647_9_gram756_run8 := by decide +kernel

private theorem box36647_9_gram756_run : box36647_9_gram754_right.bind (run row36647Orientation.signs 10 0x6472746276527642425142a521a4a26442a5a265) = box36647_9_gram756_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6472746276527642425142a521a4a26442a5a265 box36647_9_gram756_run0_eq (box36647_9_gram756_run8_eq)

def box36647_9_gram756 : Tree 11 := .close 10 0x6472746276527642425142a521a4a26442a5a265
private theorem box36647_9_gram756_checked : box36647_9_gram756.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram754_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram756_run (by decide +kernel)

def box36647_9_gram754 : Tree 11 := .split 8 0x61949154954191549541915495419564 5 6 (148219712155363) box36647_9_gram755 box36647_9_gram756
private theorem box36647_9_gram754_checked : box36647_9_gram754.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram746_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram754_run box36647_9_gram754_left_eq box36647_9_gram754_right_eq box36647_9_gram755_checked box36647_9_gram756_checked

def box36647_9_gram746 : Tree 11 := .split 7 0x42512150504140515041a4514051 4 6 (-47626367285480) box36647_9_gram747 box36647_9_gram754
private theorem box36647_9_gram746_checked : box36647_9_gram746.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram736_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram746_run box36647_9_gram746_left_eq box36647_9_gram746_right_eq box36647_9_gram747_checked box36647_9_gram754_checked

def box36647_9_gram736 : Tree 11 := .split 0 0x0 4 5 (148219712155363) box36647_9_gram737 box36647_9_gram746
private theorem box36647_9_gram736_checked : box36647_9_gram736.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram724_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram736_run box36647_9_gram736_left_eq box36647_9_gram736_right_eq box36647_9_gram737_checked box36647_9_gram746_checked

def box36647_9_gram724 : Tree 11 := .split 0 0x0 5 6 (97923039720421) box36647_9_gram725 box36647_9_gram736
theorem box36647_9_gram724_checked : box36647_9_gram724.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram546_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram724_run box36647_9_gram724_left_eq box36647_9_gram724_right_eq box36647_9_gram725_checked box36647_9_gram736_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
