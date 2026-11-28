module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7))).map Grid.toRows)
private def box30328_28_gram134_run0 : Option (Grid 12) := box30328_28_gram134_run0Rows.map Grid.ofRows
private theorem box30328_28_gram134_run0_eq : (box30328_28_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7)) = box30328_28_gram134_run0 := by decide +kernel

private theorem box30328_28_gram134_run : box30328_28_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7) = box30328_28_gram134_run0 :=
  box30328_28_gram134_run0_eq

private def box30328_28_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram134_run0 0 0 0 5 (73869947641292) false).map Grid.toRows)
private def box30328_28_gram134_left : Option (Grid 12) := box30328_28_gram134_leftRows.map Grid.ofRows
private theorem box30328_28_gram134_left_eq : splitChild? row30328Orientation.signs box30328_28_gram134_run0 0 0 0 5 (73869947641292) false = box30328_28_gram134_left := by decide +kernel

private def box30328_28_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram134_run0 0 0 0 5 (73869947641292) true).map Grid.toRows)
private def box30328_28_gram134_right : Option (Grid 12) := box30328_28_gram134_rightRows.map Grid.ofRows
private theorem box30328_28_gram134_right_eq : splitChild? row30328Orientation.signs box30328_28_gram134_run0 0 0 0 5 (73869947641292) true = box30328_28_gram134_right := by decide +kernel

private def box30328_28_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram134_left.bind (run row30328Orientation.signs 7 0x1052205121505021215050212150))).map Grid.toRows)
private def box30328_28_gram135_run0 : Option (Grid 12) := box30328_28_gram135_run0Rows.map Grid.ofRows
private theorem box30328_28_gram135_run0_eq : (box30328_28_gram134_left.bind (run row30328Orientation.signs 7 0x1052205121505021215050212150)) = box30328_28_gram135_run0 := by decide +kernel

private theorem box30328_28_gram135_run : box30328_28_gram134_left.bind (run row30328Orientation.signs 7 0x1052205121505021215050212150) = box30328_28_gram135_run0 :=
  box30328_28_gram135_run0_eq

def box30328_28_gram135 : Tree 12 := .close 7 0x1052205121505021215050212150
private theorem box30328_28_gram135_checked : box30328_28_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram135_run (by decide +kernel)

private def box30328_28_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram134_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_28_gram136_run0 : Option (Grid 12) := box30328_28_gram136_run0Rows.map Grid.ofRows
private theorem box30328_28_gram136_run0_eq : (box30328_28_gram134_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_28_gram136_run0 := by decide +kernel

private theorem box30328_28_gram136_run : box30328_28_gram134_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_28_gram136_run0 :=
  box30328_28_gram136_run0_eq

private def box30328_28_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram136_run0 0 0 0 7 (73869947641292) false).map Grid.toRows)
private def box30328_28_gram136_left : Option (Grid 12) := box30328_28_gram136_leftRows.map Grid.ofRows
private theorem box30328_28_gram136_left_eq : splitChild? row30328Orientation.signs box30328_28_gram136_run0 0 0 0 7 (73869947641292) false = box30328_28_gram136_left := by decide +kernel

private def box30328_28_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram136_run0 0 0 0 7 (73869947641292) true).map Grid.toRows)
private def box30328_28_gram136_right : Option (Grid 12) := box30328_28_gram136_rightRows.map Grid.ofRows
private theorem box30328_28_gram136_right_eq : splitChild? row30328Orientation.signs box30328_28_gram136_run0 0 0 0 7 (73869947641292) true = box30328_28_gram136_right := by decide +kernel

private def box30328_28_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram136_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_28_gram137_run0 : Option (Grid 12) := box30328_28_gram137_run0Rows.map Grid.ofRows
private theorem box30328_28_gram137_run0_eq : (box30328_28_gram136_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_28_gram137_run0 := by decide +kernel

private theorem box30328_28_gram137_run : box30328_28_gram136_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_28_gram137_run0 :=
  box30328_28_gram137_run0_eq

def box30328_28_gram137 : Tree 12 := .close 2 0x60526570
private theorem box30328_28_gram137_checked : box30328_28_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram137_run (by decide +kernel)

private def box30328_28_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram136_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_28_gram138_run0 : Option (Grid 12) := box30328_28_gram138_run0Rows.map Grid.ofRows
private theorem box30328_28_gram138_run0_eq : (box30328_28_gram136_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_28_gram138_run0 := by decide +kernel

private theorem box30328_28_gram138_run : box30328_28_gram136_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_28_gram138_run0 :=
  box30328_28_gram138_run0_eq

private def box30328_28_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram138_run0 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram138_left : Option (Grid 12) := box30328_28_gram138_leftRows.map Grid.ofRows
private theorem box30328_28_gram138_left_eq : splitChild? row30328Orientation.signs box30328_28_gram138_run0 0 0 5 7 (-91432236094843) false = box30328_28_gram138_left := by decide +kernel

private def box30328_28_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram138_run0 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram138_right : Option (Grid 12) := box30328_28_gram138_rightRows.map Grid.ofRows
private theorem box30328_28_gram138_right_eq : splitChild? row30328Orientation.signs box30328_28_gram138_run0 0 0 5 7 (-91432236094843) true = box30328_28_gram138_right := by decide +kernel

private def box30328_28_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram138_left.bind (run row30328Orientation.signs 12 0x6570765065206075607272a672b5a6b765b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_28_gram139_run0 : Option (Grid 12) := box30328_28_gram139_run0Rows.map Grid.ofRows
private theorem box30328_28_gram139_run0_eq : (box30328_28_gram138_left.bind (run row30328Orientation.signs 12 0x6570765065206075607272a672b5a6b765b7b2a6a6b5ba75)) = box30328_28_gram139_run0 := by decide +kernel

private theorem box30328_28_gram139_run : box30328_28_gram138_left.bind (run row30328Orientation.signs 12 0x6570765065206075607272a672b5a6b765b7b2a6a6b5ba75) = box30328_28_gram139_run0 :=
  box30328_28_gram139_run0_eq

def box30328_28_gram139 : Tree 12 := .close 12 0x6570765065206075607272a672b5a6b765b7b2a6a6b5ba75
private theorem box30328_28_gram139_checked : box30328_28_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram139_run (by decide +kernel)

private def box30328_28_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram138_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_28_gram140_run0 : Option (Grid 12) := box30328_28_gram140_run0Rows.map Grid.ofRows
private theorem box30328_28_gram140_run0_eq : (box30328_28_gram138_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_28_gram140_run0 := by decide +kernel

private theorem box30328_28_gram140_run : box30328_28_gram138_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_28_gram140_run0 :=
  box30328_28_gram140_run0_eq

def box30328_28_gram140 : Tree 12 := .close 3 0x807580738750
private theorem box30328_28_gram140_checked : box30328_28_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram140_run (by decide +kernel)

def box30328_28_gram138 : Tree 12 := .split 1 0x8073 5 7 (-91432236094843) box30328_28_gram139 box30328_28_gram140
private theorem box30328_28_gram138_checked : box30328_28_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram138_run box30328_28_gram138_left_eq box30328_28_gram138_right_eq box30328_28_gram139_checked box30328_28_gram140_checked

def box30328_28_gram136 : Tree 12 := .split 2 0x60756052 0 7 (73869947641292) box30328_28_gram137 box30328_28_gram138
private theorem box30328_28_gram136_checked : box30328_28_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram136_run box30328_28_gram136_left_eq box30328_28_gram136_right_eq box30328_28_gram137_checked box30328_28_gram138_checked

def box30328_28_gram134 : Tree 12 := .split 4 0x876565b775a665a7 0 5 (73869947641292) box30328_28_gram135 box30328_28_gram136
theorem box30328_28_gram134_checked : box30328_28_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram134_run box30328_28_gram134_left_eq box30328_28_gram134_right_eq box30328_28_gram135_checked box30328_28_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
