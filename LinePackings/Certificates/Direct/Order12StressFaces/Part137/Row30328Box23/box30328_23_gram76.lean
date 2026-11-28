module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram2_right.bind (run row30328Orientation.signs 10 0xa07265b775a6b2a672a6a6b765b765a772a5ba75))).map Grid.toRows)
private def box30328_23_gram76_run0 : Option (Grid 12) := box30328_23_gram76_run0Rows.map Grid.ofRows
private theorem box30328_23_gram76_run0_eq : (box30328_23_gram2_right.bind (run row30328Orientation.signs 10 0xa07265b775a6b2a672a6a6b765b765a772a5ba75)) = box30328_23_gram76_run0 := by decide +kernel

private theorem box30328_23_gram76_run : box30328_23_gram2_right.bind (run row30328Orientation.signs 10 0xa07265b775a6b2a672a6a6b765b765a772a5ba75) = box30328_23_gram76_run0 :=
  box30328_23_gram76_run0_eq

private def box30328_23_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram76_run0 0 0 0 5 (71586646132273) false).map Grid.toRows)
private def box30328_23_gram76_left : Option (Grid 12) := box30328_23_gram76_leftRows.map Grid.ofRows
private theorem box30328_23_gram76_left_eq : splitChild? row30328Orientation.signs box30328_23_gram76_run0 0 0 0 5 (71586646132273) false = box30328_23_gram76_left := by decide +kernel

private def box30328_23_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram76_run0 0 0 0 5 (71586646132273) true).map Grid.toRows)
private def box30328_23_gram76_right : Option (Grid 12) := box30328_23_gram76_rightRows.map Grid.ofRows
private theorem box30328_23_gram76_right_eq : splitChild? row30328Orientation.signs box30328_23_gram76_run0 0 0 0 5 (71586646132273) true = box30328_23_gram76_right := by decide +kernel

private def box30328_23_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram76_left.bind (run row30328Orientation.signs 18 0xa230a3b7a0b7a0b5ba7570656052502121506520b0a760757065a0526052b05150212150))).map Grid.toRows)
private def box30328_23_gram77_run0 : Option (Grid 12) := box30328_23_gram77_run0Rows.map Grid.ofRows
private theorem box30328_23_gram77_run0_eq : (box30328_23_gram76_left.bind (run row30328Orientation.signs 18 0xa230a3b7a0b7a0b5ba7570656052502121506520b0a760757065a0526052b05150212150)) = box30328_23_gram77_run0 := by decide +kernel

private theorem box30328_23_gram77_run : box30328_23_gram76_left.bind (run row30328Orientation.signs 18 0xa230a3b7a0b7a0b5ba7570656052502121506520b0a760757065a0526052b05150212150) = box30328_23_gram77_run0 :=
  box30328_23_gram77_run0_eq

def box30328_23_gram77 : Tree 12 := .close 18 0xa230a3b7a0b7a0b5ba7570656052502121506520b0a760757065a0526052b05150212150
private theorem box30328_23_gram77_checked : box30328_23_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram76_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram77_run (by decide +kernel)

private def box30328_23_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram76_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_23_gram78_run0 : Option (Grid 12) := box30328_23_gram78_run0Rows.map Grid.ofRows
private theorem box30328_23_gram78_run0_eq : (box30328_23_gram76_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_23_gram78_run0 := by decide +kernel

private theorem box30328_23_gram78_run : box30328_23_gram76_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_23_gram78_run0 :=
  box30328_23_gram78_run0_eq

private def box30328_23_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram78_run0 0 0 0 7 (71586646132273) false).map Grid.toRows)
private def box30328_23_gram78_left : Option (Grid 12) := box30328_23_gram78_leftRows.map Grid.ofRows
private theorem box30328_23_gram78_left_eq : splitChild? row30328Orientation.signs box30328_23_gram78_run0 0 0 0 7 (71586646132273) false = box30328_23_gram78_left := by decide +kernel

private def box30328_23_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram78_run0 0 0 0 7 (71586646132273) true).map Grid.toRows)
private def box30328_23_gram78_right : Option (Grid 12) := box30328_23_gram78_rightRows.map Grid.ofRows
private theorem box30328_23_gram78_right_eq : splitChild? row30328Orientation.signs box30328_23_gram78_run0 0 0 0 7 (71586646132273) true = box30328_23_gram78_right := by decide +kernel

private def box30328_23_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram78_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_23_gram79_run0 : Option (Grid 12) := box30328_23_gram79_run0Rows.map Grid.ofRows
private theorem box30328_23_gram79_run0_eq : (box30328_23_gram78_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_23_gram79_run0 := by decide +kernel

private theorem box30328_23_gram79_run : box30328_23_gram78_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_23_gram79_run0 :=
  box30328_23_gram79_run0_eq

def box30328_23_gram79 : Tree 12 := .close 2 0x60526570
private theorem box30328_23_gram79_checked : box30328_23_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram78_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram79_run (by decide +kernel)

private theorem box30328_23_gram80_run : box30328_23_gram78_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram78_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram78_right

private def box30328_23_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram78_right 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram80_left : Option (Grid 12) := box30328_23_gram80_leftRows.map Grid.ofRows
private theorem box30328_23_gram80_left_eq : splitChild? row30328Orientation.signs box30328_23_gram78_right 0 0 5 7 (-86948049968411) false = box30328_23_gram80_left := by decide +kernel

private def box30328_23_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram78_right 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram80_right : Option (Grid 12) := box30328_23_gram80_rightRows.map Grid.ofRows
private theorem box30328_23_gram80_right_eq : splitChild? row30328Orientation.signs box30328_23_gram78_right 0 0 5 7 (-86948049968411) true = box30328_23_gram80_right := by decide +kernel

private def box30328_23_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram80_left.bind (run row30328Orientation.signs 12 0x65707620652072b5607560726520b2a6a6b572b5ba756075))).map Grid.toRows)
private def box30328_23_gram81_run0 : Option (Grid 12) := box30328_23_gram81_run0Rows.map Grid.ofRows
private theorem box30328_23_gram81_run0_eq : (box30328_23_gram80_left.bind (run row30328Orientation.signs 12 0x65707620652072b5607560726520b2a6a6b572b5ba756075)) = box30328_23_gram81_run0 := by decide +kernel

private theorem box30328_23_gram81_run : box30328_23_gram80_left.bind (run row30328Orientation.signs 12 0x65707620652072b5607560726520b2a6a6b572b5ba756075) = box30328_23_gram81_run0 :=
  box30328_23_gram81_run0_eq

def box30328_23_gram81 : Tree 12 := .close 12 0x65707620652072b5607560726520b2a6a6b572b5ba756075
private theorem box30328_23_gram81_checked : box30328_23_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram81_run (by decide +kernel)

private def box30328_23_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram80_right.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_23_gram82_run0 : Option (Grid 12) := box30328_23_gram82_run0Rows.map Grid.ofRows
private theorem box30328_23_gram82_run0_eq : (box30328_23_gram80_right.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_23_gram82_run0 := by decide +kernel

private theorem box30328_23_gram82_run : box30328_23_gram80_right.bind (run row30328Orientation.signs 2 0x60526570) = box30328_23_gram82_run0 :=
  box30328_23_gram82_run0_eq

def box30328_23_gram82 : Tree 12 := .close 2 0x60526570
private theorem box30328_23_gram82_checked : box30328_23_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram80_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram82_run (by decide +kernel)

def box30328_23_gram80 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram81 box30328_23_gram82
private theorem box30328_23_gram80_checked : box30328_23_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram80_run box30328_23_gram80_left_eq box30328_23_gram80_right_eq box30328_23_gram81_checked box30328_23_gram82_checked

def box30328_23_gram78 : Tree 12 := .split 2 0x60756052 0 7 (71586646132273) box30328_23_gram79 box30328_23_gram80
private theorem box30328_23_gram78_checked : box30328_23_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram76_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram78_run box30328_23_gram78_left_eq box30328_23_gram78_right_eq box30328_23_gram79_checked box30328_23_gram80_checked

def box30328_23_gram76 : Tree 12 := .split 10 0xa07265b775a6b2a672a6a6b765b765a772a5ba75 0 5 (71586646132273) box30328_23_gram77 box30328_23_gram78
theorem box30328_23_gram76_checked : box30328_23_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram76_run box30328_23_gram76_left_eq box30328_23_gram76_right_eq box30328_23_gram77_checked box30328_23_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
