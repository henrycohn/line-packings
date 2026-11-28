module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram727_left.bind (run row30328Orientation.signs 16 0x6372327072b571a5a1b0b2a08230a0b5b0a5ba75b07580738753537032707250))).map Grid.toRows)
private def box30328_31_gram728_run0 : Option (Grid 12) := box30328_31_gram728_run0Rows.map Grid.ofRows
private theorem box30328_31_gram728_run0_eq : (box30328_31_gram727_left.bind (run row30328Orientation.signs 16 0x6372327072b571a5a1b0b2a08230a0b5b0a5ba75b07580738753537032707250)) = box30328_31_gram728_run0 := by decide +kernel

private theorem box30328_31_gram728_run : box30328_31_gram727_left.bind (run row30328Orientation.signs 16 0x6372327072b571a5a1b0b2a08230a0b5b0a5ba75b07580738753537032707250) = box30328_31_gram728_run0 :=
  box30328_31_gram728_run0_eq

private def box30328_31_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram728_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram728_left : Option (Grid 12) := box30328_31_gram728_leftRows.map Grid.ofRows
private theorem box30328_31_gram728_left_eq : splitChild? row30328Orientation.signs box30328_31_gram728_run0 0 0 0 5 (198494310554348) false = box30328_31_gram728_left := by decide +kernel

private def box30328_31_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram728_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram728_right : Option (Grid 12) := box30328_31_gram728_rightRows.map Grid.ofRows
private theorem box30328_31_gram728_right_eq : splitChild? row30328Orientation.signs box30328_31_gram728_run0 0 0 0 5 (198494310554348) true = box30328_31_gram728_right := by decide +kernel

private def box30328_31_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram728_left.bind (run row30328Orientation.signs 4 0x82a0a8b7a8532150))).map Grid.toRows)
private def box30328_31_gram729_run0 : Option (Grid 12) := box30328_31_gram729_run0Rows.map Grid.ofRows
private theorem box30328_31_gram729_run0_eq : (box30328_31_gram728_left.bind (run row30328Orientation.signs 4 0x82a0a8b7a8532150)) = box30328_31_gram729_run0 := by decide +kernel

private theorem box30328_31_gram729_run : box30328_31_gram728_left.bind (run row30328Orientation.signs 4 0x82a0a8b7a8532150) = box30328_31_gram729_run0 :=
  box30328_31_gram729_run0_eq

private def box30328_31_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram729_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram729_left : Option (Grid 12) := box30328_31_gram729_leftRows.map Grid.ofRows
private theorem box30328_31_gram729_left_eq : splitChild? row30328Orientation.signs box30328_31_gram729_run0 0 0 0 7 (86448839603442) false = box30328_31_gram729_left := by decide +kernel

private def box30328_31_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram729_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram729_right : Option (Grid 12) := box30328_31_gram729_rightRows.map Grid.ofRows
private theorem box30328_31_gram729_right_eq : splitChild? row30328Orientation.signs box30328_31_gram729_run0 0 0 0 7 (86448839603442) true = box30328_31_gram729_right := by decide +kernel

private def box30328_31_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram729_left.bind (run row30328Orientation.signs 31 0x706360526532763063b86587b38786708730805282b6b3a58673807387538253531063b88673637031703120b3a587536072b352b2715370327072507150))).map Grid.toRows)
private def box30328_31_gram730_run0 : Option (Grid 12) := box30328_31_gram730_run0Rows.map Grid.ofRows
private theorem box30328_31_gram730_run0_eq : (box30328_31_gram729_left.bind (run row30328Orientation.signs 31 0x706360526532763063b86587b38786708730805282b6b3a58673807387538253531063b88673637031703120b3a587536072b352b2715370327072507150)) = box30328_31_gram730_run0 := by decide +kernel

private theorem box30328_31_gram730_run : box30328_31_gram729_left.bind (run row30328Orientation.signs 31 0x706360526532763063b86587b38786708730805282b6b3a58673807387538253531063b88673637031703120b3a587536072b352b2715370327072507150) = box30328_31_gram730_run0 :=
  box30328_31_gram730_run0_eq

def box30328_31_gram730 : Tree 12 := .close 31 0x706360526532763063b86587b38786708730805282b6b3a58673807387538253531063b88673637031703120b3a587536072b352b2715370327072507150
private theorem box30328_31_gram730_checked : box30328_31_gram730.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram729_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram730_run (by decide +kernel)

private def box30328_31_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram729_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram731_run0 : Option (Grid 12) := box30328_31_gram731_run0Rows.map Grid.ofRows
private theorem box30328_31_gram731_run0_eq : (box30328_31_gram729_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram731_run0 := by decide +kernel

private theorem box30328_31_gram731_run : box30328_31_gram729_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram731_run0 :=
  box30328_31_gram731_run0_eq

def box30328_31_gram731 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram731_checked : box30328_31_gram731.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram729_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram731_run (by decide +kernel)

def box30328_31_gram729 : Tree 12 := .split 4 0x82a0a8b7a8532150 0 7 (86448839603442) box30328_31_gram730 box30328_31_gram731
private theorem box30328_31_gram729_checked : box30328_31_gram729.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram728_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram729_run box30328_31_gram729_left_eq box30328_31_gram729_right_eq box30328_31_gram730_checked box30328_31_gram731_checked

private def box30328_31_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram728_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram732_run0 : Option (Grid 12) := box30328_31_gram732_run0Rows.map Grid.ofRows
private theorem box30328_31_gram732_run0_eq : (box30328_31_gram728_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram732_run0 := by decide +kernel

private theorem box30328_31_gram732_run : box30328_31_gram728_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram732_run0 :=
  box30328_31_gram732_run0_eq

def box30328_31_gram732 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram732_checked : box30328_31_gram732.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram728_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram732_run (by decide +kernel)

def box30328_31_gram728 : Tree 12 := .split 16 0x6372327072b571a5a1b0b2a08230a0b5b0a5ba75b07580738753537032707250 0 5 (198494310554348) box30328_31_gram729 box30328_31_gram732
theorem box30328_31_gram728_checked : box30328_31_gram728.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram727_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram728_run box30328_31_gram728_left_eq box30328_31_gram728_right_eq box30328_31_gram729_checked box30328_31_gram732_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
