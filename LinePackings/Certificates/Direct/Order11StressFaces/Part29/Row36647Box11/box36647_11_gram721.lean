module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram721_run : box36647_11_gram635_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram635_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram635_right

private def box36647_11_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram635_right 0 0 5 6 (49660330265026) false).map Grid.toRows)
private def box36647_11_gram721_left : Option (Grid 11) := box36647_11_gram721_leftRows.map Grid.ofRows
private theorem box36647_11_gram721_left_eq : splitChild? row36647Orientation.signs box36647_11_gram635_right 0 0 5 6 (49660330265026) false = box36647_11_gram721_left := by decide +kernel

private def box36647_11_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram635_right 0 0 5 6 (49660330265026) true).map Grid.toRows)
private def box36647_11_gram721_right : Option (Grid 11) := box36647_11_gram721_rightRows.map Grid.ofRows
private theorem box36647_11_gram721_right_eq : splitChild? row36647Orientation.signs box36647_11_gram635_right 0 0 5 6 (49660330265026) true = box36647_11_gram721_right := by decide +kernel

private def box36647_11_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram721_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_11_gram722_run0 : Option (Grid 11) := box36647_11_gram722_run0Rows.map Grid.ofRows
private theorem box36647_11_gram722_run0_eq : (box36647_11_gram721_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_11_gram722_run0 := by decide +kernel

private theorem box36647_11_gram722_run : box36647_11_gram721_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_11_gram722_run0 :=
  box36647_11_gram722_run0_eq

private def box36647_11_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram722_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram722_left : Option (Grid 11) := box36647_11_gram722_leftRows.map Grid.ofRows
private theorem box36647_11_gram722_left_eq : splitChild? row36647Orientation.signs box36647_11_gram722_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram722_left := by decide +kernel

private def box36647_11_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram722_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram722_right : Option (Grid 11) := box36647_11_gram722_rightRows.map Grid.ofRows
private theorem box36647_11_gram722_right_eq : splitChild? row36647Orientation.signs box36647_11_gram722_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram722_right := by decide +kernel

private theorem box36647_11_gram723_run : box36647_11_gram722_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram722_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram722_left

private def box36647_11_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram722_left 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram723_left : Option (Grid 11) := box36647_11_gram723_leftRows.map Grid.ofRows
private theorem box36647_11_gram723_left_eq : splitChild? row36647Orientation.signs box36647_11_gram722_left 0 0 4 5 (124518222493661) false = box36647_11_gram723_left := by decide +kernel

private def box36647_11_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram722_left 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram723_right : Option (Grid 11) := box36647_11_gram723_rightRows.map Grid.ofRows
private theorem box36647_11_gram723_right_eq : splitChild? row36647Orientation.signs box36647_11_gram722_left 0 0 4 5 (124518222493661) true = box36647_11_gram723_right := by decide +kernel

private def box36647_11_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram723_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_11_gram724_run0 : Option (Grid 11) := box36647_11_gram724_run0Rows.map Grid.ofRows
private theorem box36647_11_gram724_run0_eq : (box36647_11_gram723_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_11_gram724_run0 := by decide +kernel

private theorem box36647_11_gram724_run : box36647_11_gram723_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_11_gram724_run0 :=
  box36647_11_gram724_run0_eq

def box36647_11_gram724 : Tree 11 := .close 3 0x619491646154
private theorem box36647_11_gram724_checked : box36647_11_gram724.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram723_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram724_run (by decide +kernel)

private def box36647_11_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram723_right.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_11_gram725_run0 : Option (Grid 11) := box36647_11_gram725_run0Rows.map Grid.ofRows
private theorem box36647_11_gram725_run0_eq : (box36647_11_gram723_right.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_11_gram725_run0 := by decide +kernel

private theorem box36647_11_gram725_run : box36647_11_gram723_right.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_11_gram725_run0 :=
  box36647_11_gram725_run0_eq

def box36647_11_gram725 : Tree 11 := .close 3 0x619491646154
private theorem box36647_11_gram725_checked : box36647_11_gram725.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram723_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram725_run (by decide +kernel)

def box36647_11_gram723 : Tree 11 := .split 0 0x0 4 5 (124518222493661) box36647_11_gram724 box36647_11_gram725
private theorem box36647_11_gram723_checked : box36647_11_gram723.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram722_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram723_run box36647_11_gram723_left_eq box36647_11_gram723_right_eq box36647_11_gram724_checked box36647_11_gram725_checked

private def box36647_11_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram722_right.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_11_gram726_run0 : Option (Grid 11) := box36647_11_gram726_run0Rows.map Grid.ofRows
private theorem box36647_11_gram726_run0_eq : (box36647_11_gram722_right.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_11_gram726_run0 := by decide +kernel

private theorem box36647_11_gram726_run : box36647_11_gram722_right.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_11_gram726_run0 :=
  box36647_11_gram726_run0_eq

def box36647_11_gram726 : Tree 11 := .close 3 0x619491646154
private theorem box36647_11_gram726_checked : box36647_11_gram726.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram722_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram726_run (by decide +kernel)

def box36647_11_gram722 : Tree 11 := .split 3 0x65a261a5a265 4 6 (-124518222493662) box36647_11_gram723 box36647_11_gram726
private theorem box36647_11_gram722_checked : box36647_11_gram722.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram721_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram722_run box36647_11_gram722_left_eq box36647_11_gram722_right_eq box36647_11_gram723_checked box36647_11_gram726_checked

private def box36647_11_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram721_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram727_run0 : Option (Grid 11) := box36647_11_gram727_run0Rows.map Grid.ofRows
private theorem box36647_11_gram727_run0_eq : (box36647_11_gram721_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram727_run0 := by decide +kernel

private theorem box36647_11_gram727_run : box36647_11_gram721_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram727_run0 :=
  box36647_11_gram727_run0_eq

private def box36647_11_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram727_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram727_left : Option (Grid 11) := box36647_11_gram727_leftRows.map Grid.ofRows
private theorem box36647_11_gram727_left_eq : splitChild? row36647Orientation.signs box36647_11_gram727_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram727_left := by decide +kernel

private def box36647_11_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram727_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram727_right : Option (Grid 11) := box36647_11_gram727_rightRows.map Grid.ofRows
private theorem box36647_11_gram727_right_eq : splitChild? row36647Orientation.signs box36647_11_gram727_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram727_right := by decide +kernel

private theorem box36647_11_gram728_run : box36647_11_gram727_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram727_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram727_left

private def box36647_11_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram727_left 0 0 5 6 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram728_left : Option (Grid 11) := box36647_11_gram728_leftRows.map Grid.ofRows
private theorem box36647_11_gram728_left_eq : splitChild? row36647Orientation.signs box36647_11_gram727_left 0 0 5 6 (74612961007904) false = box36647_11_gram728_left := by decide +kernel

private def box36647_11_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram727_left 0 0 5 6 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram728_right : Option (Grid 11) := box36647_11_gram728_rightRows.map Grid.ofRows
private theorem box36647_11_gram728_right_eq : splitChild? row36647Orientation.signs box36647_11_gram727_left 0 0 5 6 (74612961007904) true = box36647_11_gram728_right := by decide +kernel

private def box36647_11_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram728_left.bind (run row36647Orientation.signs 5 0x42a661a5a465a2659564))).map Grid.toRows)
private def box36647_11_gram729_run0 : Option (Grid 11) := box36647_11_gram729_run0Rows.map Grid.ofRows
private theorem box36647_11_gram729_run0_eq : (box36647_11_gram728_left.bind (run row36647Orientation.signs 5 0x42a661a5a465a2659564)) = box36647_11_gram729_run0 := by decide +kernel

private theorem box36647_11_gram729_run : box36647_11_gram728_left.bind (run row36647Orientation.signs 5 0x42a661a5a465a2659564) = box36647_11_gram729_run0 :=
  box36647_11_gram729_run0_eq

private def box36647_11_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram729_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram729_left : Option (Grid 11) := box36647_11_gram729_leftRows.map Grid.ofRows
private theorem box36647_11_gram729_left_eq : splitChild? row36647Orientation.signs box36647_11_gram729_run0 0 0 4 5 (124518222493661) false = box36647_11_gram729_left := by decide +kernel

private def box36647_11_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram729_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram729_right : Option (Grid 11) := box36647_11_gram729_rightRows.map Grid.ofRows
private theorem box36647_11_gram729_right_eq : splitChild? row36647Orientation.signs box36647_11_gram729_run0 0 0 4 5 (124518222493661) true = box36647_11_gram729_right := by decide +kernel

private def box36647_11_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram729_left.bind (run row36647Orientation.signs 5 0x6542425121a661949154))).map Grid.toRows)
private def box36647_11_gram730_run0 : Option (Grid 11) := box36647_11_gram730_run0Rows.map Grid.ofRows
private theorem box36647_11_gram730_run0_eq : (box36647_11_gram729_left.bind (run row36647Orientation.signs 5 0x6542425121a661949154)) = box36647_11_gram730_run0 := by decide +kernel

private theorem box36647_11_gram730_run : box36647_11_gram729_left.bind (run row36647Orientation.signs 5 0x6542425121a661949154) = box36647_11_gram730_run0 :=
  box36647_11_gram730_run0_eq

def box36647_11_gram730 : Tree 11 := .close 5 0x6542425121a661949154
private theorem box36647_11_gram730_checked : box36647_11_gram730.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram729_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram730_run (by decide +kernel)

private def box36647_11_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram729_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a6426561949154))).map Grid.toRows)
private def box36647_11_gram731_run0 : Option (Grid 11) := box36647_11_gram731_run0Rows.map Grid.ofRows
private theorem box36647_11_gram731_run0_eq : (box36647_11_gram729_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a6426561949154)) = box36647_11_gram731_run0 := by decide +kernel

private def box36647_11_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram731_run0.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_11_gram731_run8 : Option (Grid 11) := box36647_11_gram731_run8Rows.map Grid.ofRows
private theorem box36647_11_gram731_run8_eq : (box36647_11_gram731_run0.bind (run row36647Orientation.signs 1 0x6154)) = box36647_11_gram731_run8 := by decide +kernel

private theorem box36647_11_gram731_run : box36647_11_gram729_right.bind (run row36647Orientation.signs 9 0x6154546261526542425121a6426561949154) = box36647_11_gram731_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6154546261526542425121a6426561949154 box36647_11_gram731_run0_eq (box36647_11_gram731_run8_eq)

def box36647_11_gram731 : Tree 11 := .close 9 0x6154546261526542425121a6426561949154
private theorem box36647_11_gram731_checked : box36647_11_gram731.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram729_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram731_run (by decide +kernel)

def box36647_11_gram729 : Tree 11 := .split 5 0x42a661a5a465a2659564 4 5 (124518222493661) box36647_11_gram730 box36647_11_gram731
private theorem box36647_11_gram729_checked : box36647_11_gram729.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram728_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram729_run box36647_11_gram729_left_eq box36647_11_gram729_right_eq box36647_11_gram730_checked box36647_11_gram731_checked

private def box36647_11_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram728_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram732_run0 : Option (Grid 11) := box36647_11_gram732_run0Rows.map Grid.ofRows
private theorem box36647_11_gram732_run0_eq : (box36647_11_gram728_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram732_run0 := by decide +kernel

private theorem box36647_11_gram732_run : box36647_11_gram728_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram732_run0 :=
  box36647_11_gram732_run0_eq

private def box36647_11_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram732_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram732_left : Option (Grid 11) := box36647_11_gram732_leftRows.map Grid.ofRows
private theorem box36647_11_gram732_left_eq : splitChild? row36647Orientation.signs box36647_11_gram732_run0 0 0 4 5 (124518222493661) false = box36647_11_gram732_left := by decide +kernel

private def box36647_11_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram732_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram732_right : Option (Grid 11) := box36647_11_gram732_rightRows.map Grid.ofRows
private theorem box36647_11_gram732_right_eq : splitChild? row36647Orientation.signs box36647_11_gram732_run0 0 0 4 5 (124518222493661) true = box36647_11_gram732_right := by decide +kernel

private def box36647_11_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram732_left.bind (run row36647Orientation.signs 7 0x425142a621a6a465619491549564))).map Grid.toRows)
private def box36647_11_gram733_run0 : Option (Grid 11) := box36647_11_gram733_run0Rows.map Grid.ofRows
private theorem box36647_11_gram733_run0_eq : (box36647_11_gram732_left.bind (run row36647Orientation.signs 7 0x425142a621a6a465619491549564)) = box36647_11_gram733_run0 := by decide +kernel

private theorem box36647_11_gram733_run : box36647_11_gram732_left.bind (run row36647Orientation.signs 7 0x425142a621a6a465619491549564) = box36647_11_gram733_run0 :=
  box36647_11_gram733_run0_eq

def box36647_11_gram733 : Tree 11 := .close 7 0x425142a621a6a465619491549564
private theorem box36647_11_gram733_checked : box36647_11_gram733.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram732_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram733_run (by decide +kernel)

private def box36647_11_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram732_right.bind (run row36647Orientation.signs 8 0x42a6a465a265546264526542425142a621a6a46561949154a451))).map Grid.toRows)
private def box36647_11_gram734_run0 : Option (Grid 11) := box36647_11_gram734_run0Rows.map Grid.ofRows
private theorem box36647_11_gram734_run0_eq : (box36647_11_gram732_right.bind (run row36647Orientation.signs 8 0x42a6a465a265546264526542425142a621a6a46561949154a451)) = box36647_11_gram734_run0 := by decide +kernel

private def box36647_11_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram734_run0.bind (run row36647Orientation.signs 5 0x42a6a465a26554626452))).map Grid.toRows)
private def box36647_11_gram734_run8 : Option (Grid 11) := box36647_11_gram734_run8Rows.map Grid.ofRows
private theorem box36647_11_gram734_run8_eq : (box36647_11_gram734_run0.bind (run row36647Orientation.signs 5 0x42a6a465a26554626452)) = box36647_11_gram734_run8 := by decide +kernel

private theorem box36647_11_gram734_run : box36647_11_gram732_right.bind (run row36647Orientation.signs 13 0x42a6a465a265546264526542425142a621a6a46561949154a451) = box36647_11_gram734_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42a6a465a265546264526542425142a621a6a46561949154a451 box36647_11_gram734_run0_eq (box36647_11_gram734_run8_eq)

def box36647_11_gram734 : Tree 11 := .close 13 0x42a6a465a265546264526542425142a621a6a46561949154a451
private theorem box36647_11_gram734_checked : box36647_11_gram734.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram732_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram734_run (by decide +kernel)

def box36647_11_gram732 : Tree 11 := .split 1 0xa265 4 5 (124518222493661) box36647_11_gram733 box36647_11_gram734
private theorem box36647_11_gram732_checked : box36647_11_gram732.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram728_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram732_run box36647_11_gram732_left_eq box36647_11_gram732_right_eq box36647_11_gram733_checked box36647_11_gram734_checked

def box36647_11_gram728 : Tree 11 := .split 0 0x0 5 6 (74612961007904) box36647_11_gram729 box36647_11_gram732
private theorem box36647_11_gram728_checked : box36647_11_gram728.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram727_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram728_run box36647_11_gram728_left_eq box36647_11_gram728_right_eq box36647_11_gram729_checked box36647_11_gram732_checked

private def box36647_11_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram727_right.bind (run row36647Orientation.signs 3 0x21a642a66194))).map Grid.toRows)
private def box36647_11_gram735_run0 : Option (Grid 11) := box36647_11_gram735_run0Rows.map Grid.ofRows
private theorem box36647_11_gram735_run0_eq : (box36647_11_gram727_right.bind (run row36647Orientation.signs 3 0x21a642a66194)) = box36647_11_gram735_run0 := by decide +kernel

private theorem box36647_11_gram735_run : box36647_11_gram727_right.bind (run row36647Orientation.signs 3 0x21a642a66194) = box36647_11_gram735_run0 :=
  box36647_11_gram735_run0_eq

private def box36647_11_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram735_run0 0 0 5 6 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram735_left : Option (Grid 11) := box36647_11_gram735_leftRows.map Grid.ofRows
private theorem box36647_11_gram735_left_eq : splitChild? row36647Orientation.signs box36647_11_gram735_run0 0 0 5 6 (74612961007904) false = box36647_11_gram735_left := by decide +kernel

private def box36647_11_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram735_run0 0 0 5 6 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram735_right : Option (Grid 11) := box36647_11_gram735_rightRows.map Grid.ofRows
private theorem box36647_11_gram735_right_eq : splitChild? row36647Orientation.signs box36647_11_gram735_run0 0 0 5 6 (74612961007904) true = box36647_11_gram735_right := by decide +kernel

private def box36647_11_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram735_left.bind (run row36647Orientation.signs 3 0x21a661a5a265))).map Grid.toRows)
private def box36647_11_gram736_run0 : Option (Grid 11) := box36647_11_gram736_run0Rows.map Grid.ofRows
private theorem box36647_11_gram736_run0_eq : (box36647_11_gram735_left.bind (run row36647Orientation.signs 3 0x21a661a5a265)) = box36647_11_gram736_run0 := by decide +kernel

private theorem box36647_11_gram736_run : box36647_11_gram735_left.bind (run row36647Orientation.signs 3 0x21a661a5a265) = box36647_11_gram736_run0 :=
  box36647_11_gram736_run0_eq

private def box36647_11_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram736_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram736_left : Option (Grid 11) := box36647_11_gram736_leftRows.map Grid.ofRows
private theorem box36647_11_gram736_left_eq : splitChild? row36647Orientation.signs box36647_11_gram736_run0 0 0 4 5 (124518222493661) false = box36647_11_gram736_left := by decide +kernel

private def box36647_11_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram736_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram736_right : Option (Grid 11) := box36647_11_gram736_rightRows.map Grid.ofRows
private theorem box36647_11_gram736_right_eq : splitChild? row36647Orientation.signs box36647_11_gram736_run0 0 0 4 5 (124518222493661) true = box36647_11_gram736_right := by decide +kernel

private def box36647_11_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram736_left.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_11_gram737_run0 : Option (Grid 11) := box36647_11_gram737_run0Rows.map Grid.ofRows
private theorem box36647_11_gram737_run0_eq : (box36647_11_gram736_left.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_11_gram737_run0 := by decide +kernel

private theorem box36647_11_gram737_run : box36647_11_gram736_left.bind (run row36647Orientation.signs 2 0x54624251) = box36647_11_gram737_run0 :=
  box36647_11_gram737_run0_eq

def box36647_11_gram737 : Tree 11 := .close 2 0x54624251
private theorem box36647_11_gram737_checked : box36647_11_gram737.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram736_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram737_run (by decide +kernel)

private def box36647_11_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram736_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154))).map Grid.toRows)
private def box36647_11_gram738_run0 : Option (Grid 11) := box36647_11_gram738_run0Rows.map Grid.ofRows
private theorem box36647_11_gram738_run0_eq : (box36647_11_gram736_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154)) = box36647_11_gram738_run0 := by decide +kernel

private theorem box36647_11_gram738_run : box36647_11_gram736_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154) = box36647_11_gram738_run0 :=
  box36647_11_gram738_run0_eq

def box36647_11_gram738 : Tree 11 := .close 5 0x425121a6426561949154
private theorem box36647_11_gram738_checked : box36647_11_gram738.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram736_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram738_run (by decide +kernel)

def box36647_11_gram736 : Tree 11 := .split 3 0x21a661a5a265 4 5 (124518222493661) box36647_11_gram737 box36647_11_gram738
private theorem box36647_11_gram736_checked : box36647_11_gram736.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram735_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram736_run box36647_11_gram736_left_eq box36647_11_gram736_right_eq box36647_11_gram737_checked box36647_11_gram738_checked

private def box36647_11_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram735_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a465a2656152))).map Grid.toRows)
private def box36647_11_gram739_run0 : Option (Grid 11) := box36647_11_gram739_run0Rows.map Grid.ofRows
private theorem box36647_11_gram739_run0_eq : (box36647_11_gram735_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a465a2656152)) = box36647_11_gram739_run0 := by decide +kernel

private theorem box36647_11_gram739_run : box36647_11_gram735_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a465a2656152) = box36647_11_gram739_run0 :=
  box36647_11_gram739_run0_eq

def box36647_11_gram739 : Tree 11 := .close 7 0x6542425142a621a6a465a2656152
private theorem box36647_11_gram739_checked : box36647_11_gram739.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram735_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram739_run (by decide +kernel)

def box36647_11_gram735 : Tree 11 := .split 3 0x21a642a66194 5 6 (74612961007904) box36647_11_gram736 box36647_11_gram739
private theorem box36647_11_gram735_checked : box36647_11_gram735.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram727_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram735_run box36647_11_gram735_left_eq box36647_11_gram735_right_eq box36647_11_gram736_checked box36647_11_gram739_checked

def box36647_11_gram727 : Tree 11 := .split 1 0xa265 4 6 (-124518222493662) box36647_11_gram728 box36647_11_gram735
private theorem box36647_11_gram727_checked : box36647_11_gram727.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram721_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram727_run box36647_11_gram727_left_eq box36647_11_gram727_right_eq box36647_11_gram728_checked box36647_11_gram735_checked

def box36647_11_gram721 : Tree 11 := .split 0 0x0 5 6 (49660330265026) box36647_11_gram722 box36647_11_gram727
theorem box36647_11_gram721_checked : box36647_11_gram721.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram635_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram721_run box36647_11_gram721_left_eq box36647_11_gram721_right_eq box36647_11_gram722_checked box36647_11_gram727_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
