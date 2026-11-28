module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram2_right.bind (run row30328Orientation.signs 9 0xb2a6ba75a6b775a6ba75876565b775a665a7))).map Grid.toRows)
private def box30328_25_gram86_run0 : Option (Grid 12) := box30328_25_gram86_run0Rows.map Grid.ofRows
private theorem box30328_25_gram86_run0_eq : (box30328_25_gram2_right.bind (run row30328Orientation.signs 9 0xb2a6ba75a6b775a6ba75876565b775a665a7)) = box30328_25_gram86_run0 := by decide +kernel

private theorem box30328_25_gram86_run : box30328_25_gram2_right.bind (run row30328Orientation.signs 9 0xb2a6ba75a6b775a6ba75876565b775a665a7) = box30328_25_gram86_run0 :=
  box30328_25_gram86_run0_eq

private def box30328_25_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram86_run0 0 0 0 5 (72498875745468) false).map Grid.toRows)
private def box30328_25_gram86_left : Option (Grid 12) := box30328_25_gram86_leftRows.map Grid.ofRows
private theorem box30328_25_gram86_left_eq : splitChild? row30328Orientation.signs box30328_25_gram86_run0 0 0 0 5 (72498875745468) false = box30328_25_gram86_left := by decide +kernel

private def box30328_25_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram86_run0 0 0 0 5 (72498875745468) true).map Grid.toRows)
private def box30328_25_gram86_right : Option (Grid 12) := box30328_25_gram86_rightRows.map Grid.ofRows
private theorem box30328_25_gram86_right_eq : splitChild? row30328Orientation.signs box30328_25_gram86_run0 0 0 0 5 (72498875745468) true = box30328_25_gram86_right := by decide +kernel

private def box30328_25_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram86_left.bind (run row30328Orientation.signs 8 0x65706520607560525021215050212150))).map Grid.toRows)
private def box30328_25_gram87_run0 : Option (Grid 12) := box30328_25_gram87_run0Rows.map Grid.ofRows
private theorem box30328_25_gram87_run0_eq : (box30328_25_gram86_left.bind (run row30328Orientation.signs 8 0x65706520607560525021215050212150)) = box30328_25_gram87_run0 := by decide +kernel

private theorem box30328_25_gram87_run : box30328_25_gram86_left.bind (run row30328Orientation.signs 8 0x65706520607560525021215050212150) = box30328_25_gram87_run0 :=
  box30328_25_gram87_run0_eq

def box30328_25_gram87 : Tree 12 := .close 8 0x65706520607560525021215050212150
private theorem box30328_25_gram87_checked : box30328_25_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram87_run (by decide +kernel)

private def box30328_25_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram86_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_25_gram88_run0 : Option (Grid 12) := box30328_25_gram88_run0Rows.map Grid.ofRows
private theorem box30328_25_gram88_run0_eq : (box30328_25_gram86_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_25_gram88_run0 := by decide +kernel

private theorem box30328_25_gram88_run : box30328_25_gram86_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_25_gram88_run0 :=
  box30328_25_gram88_run0_eq

private def box30328_25_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram88_run0 0 0 0 7 (72498875745468) false).map Grid.toRows)
private def box30328_25_gram88_left : Option (Grid 12) := box30328_25_gram88_leftRows.map Grid.ofRows
private theorem box30328_25_gram88_left_eq : splitChild? row30328Orientation.signs box30328_25_gram88_run0 0 0 0 7 (72498875745468) false = box30328_25_gram88_left := by decide +kernel

private def box30328_25_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram88_run0 0 0 0 7 (72498875745468) true).map Grid.toRows)
private def box30328_25_gram88_right : Option (Grid 12) := box30328_25_gram88_rightRows.map Grid.ofRows
private theorem box30328_25_gram88_right_eq : splitChild? row30328Orientation.signs box30328_25_gram88_run0 0 0 0 7 (72498875745468) true = box30328_25_gram88_right := by decide +kernel

private def box30328_25_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram88_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_25_gram89_run0 : Option (Grid 12) := box30328_25_gram89_run0Rows.map Grid.ofRows
private theorem box30328_25_gram89_run0_eq : (box30328_25_gram88_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_25_gram89_run0 := by decide +kernel

private theorem box30328_25_gram89_run : box30328_25_gram88_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_25_gram89_run0 :=
  box30328_25_gram89_run0_eq

def box30328_25_gram89 : Tree 12 := .close 2 0x60526570
private theorem box30328_25_gram89_checked : box30328_25_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram89_run (by decide +kernel)

private def box30328_25_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram88_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_25_gram90_run0 : Option (Grid 12) := box30328_25_gram90_run0Rows.map Grid.ofRows
private theorem box30328_25_gram90_run0_eq : (box30328_25_gram88_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_25_gram90_run0 := by decide +kernel

private theorem box30328_25_gram90_run : box30328_25_gram88_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_25_gram90_run0 :=
  box30328_25_gram90_run0_eq

private def box30328_25_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram90_run0 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram90_left : Option (Grid 12) := box30328_25_gram90_leftRows.map Grid.ofRows
private theorem box30328_25_gram90_left_eq : splitChild? row30328Orientation.signs box30328_25_gram90_run0 0 0 5 7 (-88720647377406) false = box30328_25_gram90_left := by decide +kernel

private def box30328_25_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram90_run0 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram90_right : Option (Grid 12) := box30328_25_gram90_rightRows.map Grid.ofRows
private theorem box30328_25_gram90_right_eq : splitChild? row30328Orientation.signs box30328_25_gram90_run0 0 0 5 7 (-88720647377406) true = box30328_25_gram90_right := by decide +kernel

private def box30328_25_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram90_left.bind (run row30328Orientation.signs 15 0x657076507620652072b560756072652065b7b2a672a6a6b572b5ba756075))).map Grid.toRows)
private def box30328_25_gram91_run0 : Option (Grid 12) := box30328_25_gram91_run0Rows.map Grid.ofRows
private theorem box30328_25_gram91_run0_eq : (box30328_25_gram90_left.bind (run row30328Orientation.signs 15 0x657076507620652072b560756072652065b7b2a672a6a6b572b5ba756075)) = box30328_25_gram91_run0 := by decide +kernel

private theorem box30328_25_gram91_run : box30328_25_gram90_left.bind (run row30328Orientation.signs 15 0x657076507620652072b560756072652065b7b2a672a6a6b572b5ba756075) = box30328_25_gram91_run0 :=
  box30328_25_gram91_run0_eq

def box30328_25_gram91 : Tree 12 := .close 15 0x657076507620652072b560756072652065b7b2a672a6a6b572b5ba756075
private theorem box30328_25_gram91_checked : box30328_25_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram91_run (by decide +kernel)

private def box30328_25_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram90_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_25_gram92_run0 : Option (Grid 12) := box30328_25_gram92_run0Rows.map Grid.ofRows
private theorem box30328_25_gram92_run0_eq : (box30328_25_gram90_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_25_gram92_run0 := by decide +kernel

private theorem box30328_25_gram92_run : box30328_25_gram90_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_25_gram92_run0 :=
  box30328_25_gram92_run0_eq

def box30328_25_gram92 : Tree 12 := .close 3 0x807580738750
private theorem box30328_25_gram92_checked : box30328_25_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram92_run (by decide +kernel)

def box30328_25_gram90 : Tree 12 := .split 1 0x8073 5 7 (-88720647377406) box30328_25_gram91 box30328_25_gram92
private theorem box30328_25_gram90_checked : box30328_25_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram90_run box30328_25_gram90_left_eq box30328_25_gram90_right_eq box30328_25_gram91_checked box30328_25_gram92_checked

def box30328_25_gram88 : Tree 12 := .split 2 0x60756052 0 7 (72498875745468) box30328_25_gram89 box30328_25_gram90
private theorem box30328_25_gram88_checked : box30328_25_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram88_run box30328_25_gram88_left_eq box30328_25_gram88_right_eq box30328_25_gram89_checked box30328_25_gram90_checked

def box30328_25_gram86 : Tree 12 := .split 9 0xb2a6ba75a6b775a6ba75876565b775a665a7 0 5 (72498875745468) box30328_25_gram87 box30328_25_gram88
theorem box30328_25_gram86_checked : box30328_25_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram86_run box30328_25_gram86_left_eq box30328_25_gram86_right_eq box30328_25_gram87_checked box30328_25_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
