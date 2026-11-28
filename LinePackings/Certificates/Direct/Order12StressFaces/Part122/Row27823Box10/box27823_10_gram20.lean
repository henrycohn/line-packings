module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.Bounds

/-! # Gram checks for row 27823 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27823_10_gram20_run0 : Option (Grid 12) := box27823_10_gram20_run0Rows.map Grid.ofRows
private theorem box27823_10_gram20_run0_eq : (box27823_10_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8)) = box27823_10_gram20_run0 := by decide +kernel

private theorem box27823_10_gram20_run : box27823_10_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8) = box27823_10_gram20_run0 :=
  box27823_10_gram20_run0_eq

private def box27823_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram20_run0 0 0 1 11 (105069561530745) false).map Grid.toRows)
private def box27823_10_gram20_left : Option (Grid 12) := box27823_10_gram20_leftRows.map Grid.ofRows
private theorem box27823_10_gram20_left_eq : splitChild? row27823Orientation.signs box27823_10_gram20_run0 0 0 1 11 (105069561530745) false = box27823_10_gram20_left := by decide +kernel

private def box27823_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram20_run0 0 0 1 11 (105069561530745) true).map Grid.toRows)
private def box27823_10_gram20_right : Option (Grid 12) := box27823_10_gram20_rightRows.map Grid.ofRows
private theorem box27823_10_gram20_right_eq : splitChild? row27823Orientation.signs box27823_10_gram20_run0 0 0 1 11 (105069561530745) true = box27823_10_gram20_right := by decide +kernel

private theorem box27823_10_gram21_run : box27823_10_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_10_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_10_gram20_left

private def box27823_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram20_left 0 0 3 11 (-61277304184871) false).map Grid.toRows)
private def box27823_10_gram21_left : Option (Grid 12) := box27823_10_gram21_leftRows.map Grid.ofRows
private theorem box27823_10_gram21_left_eq : splitChild? row27823Orientation.signs box27823_10_gram20_left 0 0 3 11 (-61277304184871) false = box27823_10_gram21_left := by decide +kernel

private def box27823_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram20_left 0 0 3 11 (-61277304184871) true).map Grid.toRows)
private def box27823_10_gram21_right : Option (Grid 12) := box27823_10_gram21_rightRows.map Grid.ofRows
private theorem box27823_10_gram21_right_eq : splitChild? row27823Orientation.signs box27823_10_gram20_left 0 0 3 11 (-61277304184871) true = box27823_10_gram21_right := by decide +kernel

private theorem box27823_10_gram22_run : box27823_10_gram21_left.bind (run row27823Orientation.signs 0 0x0) = box27823_10_gram21_left :=
  run_from_zero row27823Orientation.signs 0 box27823_10_gram21_left

private def box27823_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram21_left 0 0 1 11 (71171667929762) false).map Grid.toRows)
private def box27823_10_gram22_left : Option (Grid 12) := box27823_10_gram22_leftRows.map Grid.ofRows
private theorem box27823_10_gram22_left_eq : splitChild? row27823Orientation.signs box27823_10_gram21_left 0 0 1 11 (71171667929762) false = box27823_10_gram22_left := by decide +kernel

private def box27823_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram21_left 0 0 1 11 (71171667929762) true).map Grid.toRows)
private def box27823_10_gram22_right : Option (Grid 12) := box27823_10_gram22_rightRows.map Grid.ofRows
private theorem box27823_10_gram22_right_eq : splitChild? row27823Orientation.signs box27823_10_gram21_left 0 0 1 11 (71171667929762) true = box27823_10_gram22_right := by decide +kernel

private def box27823_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram22_left.bind (run row27823Orientation.signs 17 0x2130321032b1b251213032b1b2512130321032b1b25121b0b251b051502121b5b031))).map Grid.toRows)
private def box27823_10_gram23_run0 : Option (Grid 12) := box27823_10_gram23_run0Rows.map Grid.ofRows
private theorem box27823_10_gram23_run0_eq : (box27823_10_gram22_left.bind (run row27823Orientation.signs 17 0x2130321032b1b251213032b1b2512130321032b1b25121b0b251b051502121b5b031)) = box27823_10_gram23_run0 := by decide +kernel

private theorem box27823_10_gram23_run : box27823_10_gram22_left.bind (run row27823Orientation.signs 17 0x2130321032b1b251213032b1b2512130321032b1b25121b0b251b051502121b5b031) = box27823_10_gram23_run0 :=
  box27823_10_gram23_run0_eq

private def box27823_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram23_run0 0 0 3 11 (-79713096845182) false).map Grid.toRows)
private def box27823_10_gram23_left : Option (Grid 12) := box27823_10_gram23_leftRows.map Grid.ofRows
private theorem box27823_10_gram23_left_eq : splitChild? row27823Orientation.signs box27823_10_gram23_run0 0 0 3 11 (-79713096845182) false = box27823_10_gram23_left := by decide +kernel

private def box27823_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram23_run0 0 0 3 11 (-79713096845182) true).map Grid.toRows)
private def box27823_10_gram23_right : Option (Grid 12) := box27823_10_gram23_rightRows.map Grid.ofRows
private theorem box27823_10_gram23_right_eq : splitChild? row27823Orientation.signs box27823_10_gram23_run0 0 0 3 11 (-79713096845182) true = box27823_10_gram23_right := by decide +kernel

private def box27823_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram23_left.bind (run row27823Orientation.signs 1 0x5021))).map Grid.toRows)
private def box27823_10_gram24_run0 : Option (Grid 12) := box27823_10_gram24_run0Rows.map Grid.ofRows
private theorem box27823_10_gram24_run0_eq : (box27823_10_gram23_left.bind (run row27823Orientation.signs 1 0x5021)) = box27823_10_gram24_run0 := by decide +kernel

private theorem box27823_10_gram24_run : box27823_10_gram23_left.bind (run row27823Orientation.signs 1 0x5021) = box27823_10_gram24_run0 :=
  box27823_10_gram24_run0_eq

private def box27823_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram24_run0 0 0 1 11 (54222721129270) false).map Grid.toRows)
private def box27823_10_gram24_left : Option (Grid 12) := box27823_10_gram24_leftRows.map Grid.ofRows
private theorem box27823_10_gram24_left_eq : splitChild? row27823Orientation.signs box27823_10_gram24_run0 0 0 1 11 (54222721129270) false = box27823_10_gram24_left := by decide +kernel

private def box27823_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram24_run0 0 0 1 11 (54222721129270) true).map Grid.toRows)
private def box27823_10_gram24_right : Option (Grid 12) := box27823_10_gram24_rightRows.map Grid.ofRows
private theorem box27823_10_gram24_right_eq : splitChild? row27823Orientation.signs box27823_10_gram24_run0 0 0 1 11 (54222721129270) true = box27823_10_gram24_right := by decide +kernel

private def box27823_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_10_gram25_run0 : Option (Grid 12) := box27823_10_gram25_run0Rows.map Grid.ofRows
private theorem box27823_10_gram25_run0_eq : (box27823_10_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_10_gram25_run0 := by decide +kernel

private theorem box27823_10_gram25_run : box27823_10_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_10_gram25_run0 :=
  box27823_10_gram25_run0_eq

def box27823_10_gram25 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_10_gram25_checked : box27823_10_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram25_run (by decide +kernel)

private def box27823_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram24_right.bind (run row27823Orientation.signs 10 0x3210b25121b0b051502121b0b210849343b1b031))).map Grid.toRows)
private def box27823_10_gram26_run0 : Option (Grid 12) := box27823_10_gram26_run0Rows.map Grid.ofRows
private theorem box27823_10_gram26_run0_eq : (box27823_10_gram24_right.bind (run row27823Orientation.signs 10 0x3210b25121b0b051502121b0b210849343b1b031)) = box27823_10_gram26_run0 := by decide +kernel

private theorem box27823_10_gram26_run : box27823_10_gram24_right.bind (run row27823Orientation.signs 10 0x3210b25121b0b051502121b0b210849343b1b031) = box27823_10_gram26_run0 :=
  box27823_10_gram26_run0_eq

private def box27823_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram26_run0 0 0 3 11 (-88930993175337) false).map Grid.toRows)
private def box27823_10_gram26_left : Option (Grid 12) := box27823_10_gram26_leftRows.map Grid.ofRows
private theorem box27823_10_gram26_left_eq : splitChild? row27823Orientation.signs box27823_10_gram26_run0 0 0 3 11 (-88930993175337) false = box27823_10_gram26_left := by decide +kernel

private def box27823_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram26_run0 0 0 3 11 (-88930993175337) true).map Grid.toRows)
private def box27823_10_gram26_right : Option (Grid 12) := box27823_10_gram26_rightRows.map Grid.ofRows
private theorem box27823_10_gram26_right_eq : splitChild? row27823Orientation.signs box27823_10_gram26_run0 0 0 3 11 (-88930993175337) true = box27823_10_gram26_right := by decide +kernel

private def box27823_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram26_left.bind (run row27823Orientation.signs 20 0xa06260b1a281a081a821a02161a8a18461b38493819382b180b1439163b9a19498b391b381b380b3))).map Grid.toRows)
private def box27823_10_gram27_run0 : Option (Grid 12) := box27823_10_gram27_run0Rows.map Grid.ofRows
private theorem box27823_10_gram27_run0_eq : (box27823_10_gram26_left.bind (run row27823Orientation.signs 20 0xa06260b1a281a081a821a02161a8a18461b38493819382b180b1439163b9a19498b391b381b380b3)) = box27823_10_gram27_run0 := by decide +kernel

private theorem box27823_10_gram27_run : box27823_10_gram26_left.bind (run row27823Orientation.signs 20 0xa06260b1a281a081a821a02161a8a18461b38493819382b180b1439163b9a19498b391b381b380b3) = box27823_10_gram27_run0 :=
  box27823_10_gram27_run0_eq

def box27823_10_gram27 : Tree 12 := .close 20 0xa06260b1a281a081a821a02161a8a18461b38493819382b180b1439163b9a19498b391b381b380b3
private theorem box27823_10_gram27_checked : box27823_10_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram27_run (by decide +kernel)

private def box27823_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram26_right.bind (run row27823Orientation.signs 30 0x21a661a4a184819361b2a18282b184916481a2818261b25161b084902130b21061b8a19498b382b391b381b380b3905360b253b132b150b1b231b031))).map Grid.toRows)
private def box27823_10_gram28_run0 : Option (Grid 12) := box27823_10_gram28_run0Rows.map Grid.ofRows
private theorem box27823_10_gram28_run0_eq : (box27823_10_gram26_right.bind (run row27823Orientation.signs 30 0x21a661a4a184819361b2a18282b184916481a2818261b25161b084902130b21061b8a19498b382b391b381b380b3905360b253b132b150b1b231b031)) = box27823_10_gram28_run0 := by decide +kernel

private theorem box27823_10_gram28_run : box27823_10_gram26_right.bind (run row27823Orientation.signs 30 0x21a661a4a184819361b2a18282b184916481a2818261b25161b084902130b21061b8a19498b382b391b381b380b3905360b253b132b150b1b231b031) = box27823_10_gram28_run0 :=
  box27823_10_gram28_run0_eq

def box27823_10_gram28 : Tree 12 := .close 30 0x21a661a4a184819361b2a18282b184916481a2818261b25161b084902130b21061b8a19498b382b391b381b380b3905360b253b132b150b1b231b031
private theorem box27823_10_gram28_checked : box27823_10_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram28_run (by decide +kernel)

def box27823_10_gram26 : Tree 12 := .split 10 0x3210b25121b0b051502121b0b210849343b1b031 3 11 (-88930993175337) box27823_10_gram27 box27823_10_gram28
private theorem box27823_10_gram26_checked : box27823_10_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram26_run box27823_10_gram26_left_eq box27823_10_gram26_right_eq box27823_10_gram27_checked box27823_10_gram28_checked

def box27823_10_gram24 : Tree 12 := .split 1 0x5021 1 11 (54222721129270) box27823_10_gram25 box27823_10_gram26
private theorem box27823_10_gram24_checked : box27823_10_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram24_run box27823_10_gram24_left_eq box27823_10_gram24_right_eq box27823_10_gram25_checked box27823_10_gram26_checked

private def box27823_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210))).map Grid.toRows)
private def box27823_10_gram29_run0 : Option (Grid 12) := box27823_10_gram29_run0Rows.map Grid.ofRows
private theorem box27823_10_gram29_run0_eq : (box27823_10_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210)) = box27823_10_gram29_run0 := by decide +kernel

private theorem box27823_10_gram29_run : box27823_10_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210) = box27823_10_gram29_run0 :=
  box27823_10_gram29_run0_eq

def box27823_10_gram29 : Tree 12 := .close 23 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210
private theorem box27823_10_gram29_checked : box27823_10_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram29_run (by decide +kernel)

def box27823_10_gram23 : Tree 12 := .split 17 0x2130321032b1b251213032b1b2512130321032b1b25121b0b251b051502121b5b031 3 11 (-79713096845182) box27823_10_gram24 box27823_10_gram29
private theorem box27823_10_gram23_checked : box27823_10_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram23_run box27823_10_gram23_left_eq box27823_10_gram23_right_eq box27823_10_gram24_checked box27823_10_gram29_checked

private def box27823_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_10_gram30_run0 : Option (Grid 12) := box27823_10_gram30_run0Rows.map Grid.ofRows
private theorem box27823_10_gram30_run0_eq : (box27823_10_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_10_gram30_run0 := by decide +kernel

private theorem box27823_10_gram30_run : box27823_10_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_10_gram30_run0 :=
  box27823_10_gram30_run0_eq

private def box27823_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram30_run0 0 0 3 11 (-79713096845182) false).map Grid.toRows)
private def box27823_10_gram30_left : Option (Grid 12) := box27823_10_gram30_leftRows.map Grid.ofRows
private theorem box27823_10_gram30_left_eq : splitChild? row27823Orientation.signs box27823_10_gram30_run0 0 0 3 11 (-79713096845182) false = box27823_10_gram30_left := by decide +kernel

private def box27823_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram30_run0 0 0 3 11 (-79713096845182) true).map Grid.toRows)
private def box27823_10_gram30_right : Option (Grid 12) := box27823_10_gram30_rightRows.map Grid.ofRows
private theorem box27823_10_gram30_right_eq : splitChild? row27823Orientation.signs box27823_10_gram30_run0 0 0 3 11 (-79713096845182) true = box27823_10_gram30_right := by decide +kernel

private def box27823_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram30_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_10_gram31_run0 : Option (Grid 12) := box27823_10_gram31_run0Rows.map Grid.ofRows
private theorem box27823_10_gram31_run0_eq : (box27823_10_gram30_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_10_gram31_run0 := by decide +kernel

private theorem box27823_10_gram31_run : box27823_10_gram30_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_10_gram31_run0 :=
  box27823_10_gram31_run0_eq

private def box27823_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram31_run0 0 0 1 11 (88120614730253) false).map Grid.toRows)
private def box27823_10_gram31_left : Option (Grid 12) := box27823_10_gram31_leftRows.map Grid.ofRows
private theorem box27823_10_gram31_left_eq : splitChild? row27823Orientation.signs box27823_10_gram31_run0 0 0 1 11 (88120614730253) false = box27823_10_gram31_left := by decide +kernel

private def box27823_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram31_run0 0 0 1 11 (88120614730253) true).map Grid.toRows)
private def box27823_10_gram31_right : Option (Grid 12) := box27823_10_gram31_rightRows.map Grid.ofRows
private theorem box27823_10_gram31_right_eq : splitChild? row27823Orientation.signs box27823_10_gram31_run0 0 0 1 11 (88120614730253) true = box27823_10_gram31_right := by decide +kernel

private def box27823_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram31_left.bind (run row27823Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27823_10_gram32_run0 : Option (Grid 12) := box27823_10_gram32_run0Rows.map Grid.ofRows
private theorem box27823_10_gram32_run0_eq : (box27823_10_gram31_left.bind (run row27823Orientation.signs 1 0x84b1)) = box27823_10_gram32_run0 := by decide +kernel

private theorem box27823_10_gram32_run : box27823_10_gram31_left.bind (run row27823Orientation.signs 1 0x84b1) = box27823_10_gram32_run0 :=
  box27823_10_gram32_run0_eq

private def box27823_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram32_run0 0 0 3 11 (-88930993175337) false).map Grid.toRows)
private def box27823_10_gram32_left : Option (Grid 12) := box27823_10_gram32_leftRows.map Grid.ofRows
private theorem box27823_10_gram32_left_eq : splitChild? row27823Orientation.signs box27823_10_gram32_run0 0 0 3 11 (-88930993175337) false = box27823_10_gram32_left := by decide +kernel

private def box27823_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram32_run0 0 0 3 11 (-88930993175337) true).map Grid.toRows)
private def box27823_10_gram32_right : Option (Grid 12) := box27823_10_gram32_rightRows.map Grid.ofRows
private theorem box27823_10_gram32_right_eq : splitChild? row27823Orientation.signs box27823_10_gram32_run0 0 0 3 11 (-88930993175337) true = box27823_10_gram32_right := by decide +kernel

private def box27823_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram32_left.bind (run row27823Orientation.signs 26 0x90a4a06260b1a981a281403161a8a184849381934391903161b0a19491b382b1a98121b091b898b391b381b3b25353b143b1b031))).map Grid.toRows)
private def box27823_10_gram33_run0 : Option (Grid 12) := box27823_10_gram33_run0Rows.map Grid.ofRows
private theorem box27823_10_gram33_run0_eq : (box27823_10_gram32_left.bind (run row27823Orientation.signs 26 0x90a4a06260b1a981a281403161a8a184849381934391903161b0a19491b382b1a98121b091b898b391b381b3b25353b143b1b031)) = box27823_10_gram33_run0 := by decide +kernel

private theorem box27823_10_gram33_run : box27823_10_gram32_left.bind (run row27823Orientation.signs 26 0x90a4a06260b1a981a281403161a8a184849381934391903161b0a19491b382b1a98121b091b898b391b381b3b25353b143b1b031) = box27823_10_gram33_run0 :=
  box27823_10_gram33_run0_eq

def box27823_10_gram33 : Tree 12 := .close 26 0x90a4a06260b1a981a281403161a8a184849381934391903161b0a19491b382b1a98121b091b898b391b381b3b25353b143b1b031
private theorem box27823_10_gram33_checked : box27823_10_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram33_run (by decide +kernel)

private def box27823_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram32_right.bind (run row27823Orientation.signs 12 0x63b9819343919681b25161b021b098b391b381b3b253b031))).map Grid.toRows)
private def box27823_10_gram34_run0 : Option (Grid 12) := box27823_10_gram34_run0Rows.map Grid.ofRows
private theorem box27823_10_gram34_run0_eq : (box27823_10_gram32_right.bind (run row27823Orientation.signs 12 0x63b9819343919681b25161b021b098b391b381b3b253b031)) = box27823_10_gram34_run0 := by decide +kernel

private theorem box27823_10_gram34_run : box27823_10_gram32_right.bind (run row27823Orientation.signs 12 0x63b9819343919681b25161b021b098b391b381b3b253b031) = box27823_10_gram34_run0 :=
  box27823_10_gram34_run0_eq

private def box27823_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram34_run0 0 0 1 11 (79646141330007) false).map Grid.toRows)
private def box27823_10_gram34_left : Option (Grid 12) := box27823_10_gram34_leftRows.map Grid.ofRows
private theorem box27823_10_gram34_left_eq : splitChild? row27823Orientation.signs box27823_10_gram34_run0 0 0 1 11 (79646141330007) false = box27823_10_gram34_left := by decide +kernel

private def box27823_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram34_run0 0 0 1 11 (79646141330007) true).map Grid.toRows)
private def box27823_10_gram34_right : Option (Grid 12) := box27823_10_gram34_rightRows.map Grid.ofRows
private theorem box27823_10_gram34_right_eq : splitChild? row27823Orientation.signs box27823_10_gram34_run0 0 0 1 11 (79646141330007) true = box27823_10_gram34_right := by decide +kernel

private def box27823_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram34_left.bind (run row27823Orientation.signs 16 0x81a4a1848493a18282b14391a281826161b021b0b21091b381b361b3b251b031))).map Grid.toRows)
private def box27823_10_gram35_run0 : Option (Grid 12) := box27823_10_gram35_run0Rows.map Grid.ofRows
private theorem box27823_10_gram35_run0_eq : (box27823_10_gram34_left.bind (run row27823Orientation.signs 16 0x81a4a1848493a18282b14391a281826161b021b0b21091b381b361b3b251b031)) = box27823_10_gram35_run0 := by decide +kernel

private theorem box27823_10_gram35_run : box27823_10_gram34_left.bind (run row27823Orientation.signs 16 0x81a4a1848493a18282b14391a281826161b021b0b21091b381b361b3b251b031) = box27823_10_gram35_run0 :=
  box27823_10_gram35_run0_eq

def box27823_10_gram35 : Tree 12 := .close 16 0x81a4a1848493a18282b14391a281826161b021b0b21091b381b361b3b251b031
private theorem box27823_10_gram35_checked : box27823_10_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram35_run (by decide +kernel)

private def box27823_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram34_right.bind (run row27823Orientation.signs 29 0xa084849380a2a06282b160b182a14391a281a0818261a0414031a82161b021b0b21061a8a18491b381b361b380b3849384b143b182b180b1b031))).map Grid.toRows)
private def box27823_10_gram36_run0 : Option (Grid 12) := box27823_10_gram36_run0Rows.map Grid.ofRows
private theorem box27823_10_gram36_run0_eq : (box27823_10_gram34_right.bind (run row27823Orientation.signs 29 0xa084849380a2a06282b160b182a14391a281a0818261a0414031a82161b021b0b21061a8a18491b381b361b380b3849384b143b182b180b1b031)) = box27823_10_gram36_run0 := by decide +kernel

private theorem box27823_10_gram36_run : box27823_10_gram34_right.bind (run row27823Orientation.signs 29 0xa084849380a2a06282b160b182a14391a281a0818261a0414031a82161b021b0b21061a8a18491b381b361b380b3849384b143b182b180b1b031) = box27823_10_gram36_run0 :=
  box27823_10_gram36_run0_eq

def box27823_10_gram36 : Tree 12 := .close 29 0xa084849380a2a06282b160b182a14391a281a0818261a0414031a82161b021b0b21061a8a18491b381b361b380b3849384b143b182b180b1b031
private theorem box27823_10_gram36_checked : box27823_10_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram36_run (by decide +kernel)

def box27823_10_gram34 : Tree 12 := .split 12 0x63b9819343919681b25161b021b098b391b381b3b253b031 1 11 (79646141330007) box27823_10_gram35 box27823_10_gram36
private theorem box27823_10_gram34_checked : box27823_10_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram34_run box27823_10_gram34_left_eq box27823_10_gram34_right_eq box27823_10_gram35_checked box27823_10_gram36_checked

def box27823_10_gram32 : Tree 12 := .split 1 0x84b1 3 11 (-88930993175337) box27823_10_gram33 box27823_10_gram34
private theorem box27823_10_gram32_checked : box27823_10_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram32_run box27823_10_gram32_left_eq box27823_10_gram32_right_eq box27823_10_gram33_checked box27823_10_gram34_checked

private def box27823_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram31_right.bind (run row27823Orientation.signs 7 0x4031a1b861b8849384b143b1ba81))).map Grid.toRows)
private def box27823_10_gram37_run0 : Option (Grid 12) := box27823_10_gram37_run0Rows.map Grid.ofRows
private theorem box27823_10_gram37_run0_eq : (box27823_10_gram31_right.bind (run row27823Orientation.signs 7 0x4031a1b861b8849384b143b1ba81)) = box27823_10_gram37_run0 := by decide +kernel

private theorem box27823_10_gram37_run : box27823_10_gram31_right.bind (run row27823Orientation.signs 7 0x4031a1b861b8849384b143b1ba81) = box27823_10_gram37_run0 :=
  box27823_10_gram37_run0_eq

private def box27823_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram37_run0 0 0 3 11 (-88930993175337) false).map Grid.toRows)
private def box27823_10_gram37_left : Option (Grid 12) := box27823_10_gram37_leftRows.map Grid.ofRows
private theorem box27823_10_gram37_left_eq : splitChild? row27823Orientation.signs box27823_10_gram37_run0 0 0 3 11 (-88930993175337) false = box27823_10_gram37_left := by decide +kernel

private def box27823_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram37_run0 0 0 3 11 (-88930993175337) true).map Grid.toRows)
private def box27823_10_gram37_right : Option (Grid 12) := box27823_10_gram37_rightRows.map Grid.ofRows
private theorem box27823_10_gram37_right_eq : splitChild? row27823Orientation.signs box27823_10_gram37_run0 0 0 3 11 (-88930993175337) true = box27823_10_gram37_right := by decide +kernel

private def box27823_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram37_left.bind (run row27823Orientation.signs 20 0xa062a981914060b4a2b164a861a8a086a184849390838091215098b391b3b493b25343b150b1b031))).map Grid.toRows)
private def box27823_10_gram38_run0 : Option (Grid 12) := box27823_10_gram38_run0Rows.map Grid.ofRows
private theorem box27823_10_gram38_run0_eq : (box27823_10_gram37_left.bind (run row27823Orientation.signs 20 0xa062a981914060b4a2b164a861a8a086a184849390838091215098b391b3b493b25343b150b1b031)) = box27823_10_gram38_run0 := by decide +kernel

private theorem box27823_10_gram38_run : box27823_10_gram37_left.bind (run row27823Orientation.signs 20 0xa062a981914060b4a2b164a861a8a086a184849390838091215098b391b3b493b25343b150b1b031) = box27823_10_gram38_run0 :=
  box27823_10_gram38_run0_eq

private def box27823_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram38_run0 0 0 1 11 (96595088130499) false).map Grid.toRows)
private def box27823_10_gram38_left : Option (Grid 12) := box27823_10_gram38_leftRows.map Grid.ofRows
private theorem box27823_10_gram38_left_eq : splitChild? row27823Orientation.signs box27823_10_gram38_run0 0 0 1 11 (96595088130499) false = box27823_10_gram38_left := by decide +kernel

private def box27823_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram38_run0 0 0 1 11 (96595088130499) true).map Grid.toRows)
private def box27823_10_gram38_right : Option (Grid 12) := box27823_10_gram38_rightRows.map Grid.ofRows
private theorem box27823_10_gram38_right_eq : splitChild? row27823Orientation.signs box27823_10_gram38_run0 0 0 1 11 (96595088130499) true = box27823_10_gram38_right := by decide +kernel

private def box27823_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram38_left.bind (run row27823Orientation.signs 11 0xa062a2b060b4a094b2539053a06253b160b150b1b031))).map Grid.toRows)
private def box27823_10_gram39_run0 : Option (Grid 12) := box27823_10_gram39_run0Rows.map Grid.ofRows
private theorem box27823_10_gram39_run0_eq : (box27823_10_gram38_left.bind (run row27823Orientation.signs 11 0xa062a2b060b4a094b2539053a06253b160b150b1b031)) = box27823_10_gram39_run0 := by decide +kernel

private theorem box27823_10_gram39_run : box27823_10_gram38_left.bind (run row27823Orientation.signs 11 0xa062a2b060b4a094b2539053a06253b160b150b1b031) = box27823_10_gram39_run0 :=
  box27823_10_gram39_run0_eq

def box27823_10_gram39 : Tree 12 := .close 11 0xa062a2b060b4a094b2539053a06253b160b150b1b031
private theorem box27823_10_gram39_checked : box27823_10_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram39_run (by decide +kernel)

private def box27823_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram38_right.bind (run row27823Orientation.signs 15 0xa0949083a062a981a2b060b4a09491b380b3b49343b140b1ba81b041b031))).map Grid.toRows)
private def box27823_10_gram40_run0 : Option (Grid 12) := box27823_10_gram40_run0Rows.map Grid.ofRows
private theorem box27823_10_gram40_run0_eq : (box27823_10_gram38_right.bind (run row27823Orientation.signs 15 0xa0949083a062a981a2b060b4a09491b380b3b49343b140b1ba81b041b031)) = box27823_10_gram40_run0 := by decide +kernel

private theorem box27823_10_gram40_run : box27823_10_gram38_right.bind (run row27823Orientation.signs 15 0xa0949083a062a981a2b060b4a09491b380b3b49343b140b1ba81b041b031) = box27823_10_gram40_run0 :=
  box27823_10_gram40_run0_eq

def box27823_10_gram40 : Tree 12 := .close 15 0xa0949083a062a981a2b060b4a09491b380b3b49343b140b1ba81b041b031
private theorem box27823_10_gram40_checked : box27823_10_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram40_run (by decide +kernel)

def box27823_10_gram38 : Tree 12 := .split 20 0xa062a981914060b4a2b164a861a8a086a184849390838091215098b391b3b493b25343b150b1b031 1 11 (96595088130499) box27823_10_gram39 box27823_10_gram40
private theorem box27823_10_gram38_checked : box27823_10_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram38_run box27823_10_gram38_left_eq box27823_10_gram38_right_eq box27823_10_gram39_checked box27823_10_gram40_checked

private def box27823_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram37_right.bind (run row27823Orientation.signs 25 0xa062a2b0a062a2b0a094a06260b1a981914061a8a18484939053ba81a28121b0a18498b395b391b381b3b25353b150b1b031))).map Grid.toRows)
private def box27823_10_gram41_run0 : Option (Grid 12) := box27823_10_gram41_run0Rows.map Grid.ofRows
private theorem box27823_10_gram41_run0_eq : (box27823_10_gram37_right.bind (run row27823Orientation.signs 25 0xa062a2b0a062a2b0a094a06260b1a981914061a8a18484939053ba81a28121b0a18498b395b391b381b3b25353b150b1b031)) = box27823_10_gram41_run0 := by decide +kernel

private theorem box27823_10_gram41_run : box27823_10_gram37_right.bind (run row27823Orientation.signs 25 0xa062a2b0a062a2b0a094a06260b1a981914061a8a18484939053ba81a28121b0a18498b395b391b381b3b25353b150b1b031) = box27823_10_gram41_run0 :=
  box27823_10_gram41_run0_eq

private def box27823_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram41_run0 0 0 1 11 (96595088130499) false).map Grid.toRows)
private def box27823_10_gram41_left : Option (Grid 12) := box27823_10_gram41_leftRows.map Grid.ofRows
private theorem box27823_10_gram41_left_eq : splitChild? row27823Orientation.signs box27823_10_gram41_run0 0 0 1 11 (96595088130499) false = box27823_10_gram41_left := by decide +kernel

private def box27823_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram41_run0 0 0 1 11 (96595088130499) true).map Grid.toRows)
private def box27823_10_gram41_right : Option (Grid 12) := box27823_10_gram41_rightRows.map Grid.ofRows
private theorem box27823_10_gram41_right_eq : splitChild? row27823Orientation.signs box27823_10_gram41_run0 0 0 1 11 (96595088130499) true = box27823_10_gram41_right := by decide +kernel

private def box27823_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram41_left.bind (run row27823Orientation.signs 10 0xb4a0ba40ba20ba10a19491b3b493a06260b1b031))).map Grid.toRows)
private def box27823_10_gram42_run0 : Option (Grid 12) := box27823_10_gram42_run0Rows.map Grid.ofRows
private theorem box27823_10_gram42_run0_eq : (box27823_10_gram41_left.bind (run row27823Orientation.signs 10 0xb4a0ba40ba20ba10a19491b3b493a06260b1b031)) = box27823_10_gram42_run0 := by decide +kernel

private theorem box27823_10_gram42_run : box27823_10_gram41_left.bind (run row27823Orientation.signs 10 0xb4a0ba40ba20ba10a19491b3b493a06260b1b031) = box27823_10_gram42_run0 :=
  box27823_10_gram42_run0_eq

def box27823_10_gram42 : Tree 12 := .close 10 0xb4a0ba40ba20ba10a19491b3b493a06260b1b031
private theorem box27823_10_gram42_checked : box27823_10_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram42_run (by decide +kernel)

private def box27823_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram41_right.bind (run row27823Orientation.signs 23 0xb2a0ba40ba20b21021a771b5b0a4a094a18481b3b49384939053a06284b153b143b160b150b1ba81b781b031a2b0))).map Grid.toRows)
private def box27823_10_gram43_run0 : Option (Grid 12) := box27823_10_gram43_run0Rows.map Grid.ofRows
private theorem box27823_10_gram43_run0_eq : (box27823_10_gram41_right.bind (run row27823Orientation.signs 23 0xb2a0ba40ba20b21021a771b5b0a4a094a18481b3b49384939053a06284b153b143b160b150b1ba81b781b031a2b0)) = box27823_10_gram43_run0 := by decide +kernel

private theorem box27823_10_gram43_run : box27823_10_gram41_right.bind (run row27823Orientation.signs 23 0xb2a0ba40ba20b21021a771b5b0a4a094a18481b3b49384939053a06284b153b143b160b150b1ba81b781b031a2b0) = box27823_10_gram43_run0 :=
  box27823_10_gram43_run0_eq

def box27823_10_gram43 : Tree 12 := .close 23 0xb2a0ba40ba20b21021a771b5b0a4a094a18481b3b49384939053a06284b153b143b160b150b1ba81b781b031a2b0
private theorem box27823_10_gram43_checked : box27823_10_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram43_run (by decide +kernel)

def box27823_10_gram41 : Tree 12 := .split 25 0xa062a2b0a062a2b0a094a06260b1a981914061a8a18484939053ba81a28121b0a18498b395b391b381b3b25353b150b1b031 1 11 (96595088130499) box27823_10_gram42 box27823_10_gram43
private theorem box27823_10_gram41_checked : box27823_10_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram41_run box27823_10_gram41_left_eq box27823_10_gram41_right_eq box27823_10_gram42_checked box27823_10_gram43_checked

def box27823_10_gram37 : Tree 12 := .split 7 0x4031a1b861b8849384b143b1ba81 3 11 (-88930993175337) box27823_10_gram38 box27823_10_gram41
private theorem box27823_10_gram37_checked : box27823_10_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram37_run box27823_10_gram37_left_eq box27823_10_gram37_right_eq box27823_10_gram38_checked box27823_10_gram41_checked

def box27823_10_gram31 : Tree 12 := .split 1 0x98b3 1 11 (88120614730253) box27823_10_gram32 box27823_10_gram37
private theorem box27823_10_gram31_checked : box27823_10_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram31_run box27823_10_gram31_left_eq box27823_10_gram31_right_eq box27823_10_gram32_checked box27823_10_gram37_checked

private def box27823_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram30_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_10_gram44_run0 : Option (Grid 12) := box27823_10_gram44_run0Rows.map Grid.ofRows
private theorem box27823_10_gram44_run0_eq : (box27823_10_gram30_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_10_gram44_run0 := by decide +kernel

private theorem box27823_10_gram44_run : box27823_10_gram30_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_10_gram44_run0 :=
  box27823_10_gram44_run0_eq

private def box27823_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram44_run0 0 0 1 11 (88120614730253) false).map Grid.toRows)
private def box27823_10_gram44_left : Option (Grid 12) := box27823_10_gram44_leftRows.map Grid.ofRows
private theorem box27823_10_gram44_left_eq : splitChild? row27823Orientation.signs box27823_10_gram44_run0 0 0 1 11 (88120614730253) false = box27823_10_gram44_left := by decide +kernel

private def box27823_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram44_run0 0 0 1 11 (88120614730253) true).map Grid.toRows)
private def box27823_10_gram44_right : Option (Grid 12) := box27823_10_gram44_rightRows.map Grid.ofRows
private theorem box27823_10_gram44_right_eq : splitChild? row27823Orientation.signs box27823_10_gram44_run0 0 0 1 11 (88120614730253) true = box27823_10_gram44_right := by decide +kernel

private def box27823_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram44_left.bind (run row27823Orientation.signs 13 0xb25121b0321061b8b25161b021b0b25121b0b21081b3b251b031))).map Grid.toRows)
private def box27823_10_gram45_run0 : Option (Grid 12) := box27823_10_gram45_run0Rows.map Grid.ofRows
private theorem box27823_10_gram45_run0_eq : (box27823_10_gram44_left.bind (run row27823Orientation.signs 13 0xb25121b0321061b8b25161b021b0b25121b0b21081b3b251b031)) = box27823_10_gram45_run0 := by decide +kernel

private theorem box27823_10_gram45_run : box27823_10_gram44_left.bind (run row27823Orientation.signs 13 0xb25121b0321061b8b25161b021b0b25121b0b21081b3b251b031) = box27823_10_gram45_run0 :=
  box27823_10_gram45_run0_eq

private def box27823_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram45_run0 0 0 3 11 (-70495200515027) false).map Grid.toRows)
private def box27823_10_gram45_left : Option (Grid 12) := box27823_10_gram45_leftRows.map Grid.ofRows
private theorem box27823_10_gram45_left_eq : splitChild? row27823Orientation.signs box27823_10_gram45_run0 0 0 3 11 (-70495200515027) false = box27823_10_gram45_left := by decide +kernel

private def box27823_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram45_run0 0 0 3 11 (-70495200515027) true).map Grid.toRows)
private def box27823_10_gram45_right : Option (Grid 12) := box27823_10_gram45_rightRows.map Grid.ofRows
private theorem box27823_10_gram45_right_eq : splitChild? row27823Orientation.signs box27823_10_gram45_run0 0 0 3 11 (-70495200515027) true = box27823_10_gram45_right := by decide +kernel

private def box27823_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram45_left.bind (run row27823Orientation.signs 12 0x8490b251403143918091903121b0a19491b381b380b3b031))).map Grid.toRows)
private def box27823_10_gram46_run0 : Option (Grid 12) := box27823_10_gram46_run0Rows.map Grid.ofRows
private theorem box27823_10_gram46_run0_eq : (box27823_10_gram45_left.bind (run row27823Orientation.signs 12 0x8490b251403143918091903121b0a19491b381b380b3b031)) = box27823_10_gram46_run0 := by decide +kernel

private theorem box27823_10_gram46_run : box27823_10_gram45_left.bind (run row27823Orientation.signs 12 0x8490b251403143918091903121b0a19491b381b380b3b031) = box27823_10_gram46_run0 :=
  box27823_10_gram46_run0_eq

private def box27823_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram46_run0 0 0 1 11 (79646141330007) false).map Grid.toRows)
private def box27823_10_gram46_left : Option (Grid 12) := box27823_10_gram46_leftRows.map Grid.ofRows
private theorem box27823_10_gram46_left_eq : splitChild? row27823Orientation.signs box27823_10_gram46_run0 0 0 1 11 (79646141330007) false = box27823_10_gram46_left := by decide +kernel

private def box27823_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram46_run0 0 0 1 11 (79646141330007) true).map Grid.toRows)
private def box27823_10_gram46_right : Option (Grid 12) := box27823_10_gram46_rightRows.map Grid.ofRows
private theorem box27823_10_gram46_right_eq : splitChild? row27823Orientation.signs box27823_10_gram46_run0 0 0 1 11 (79646141330007) true = box27823_10_gram46_right := by decide +kernel

private def box27823_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram46_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031))).map Grid.toRows)
private def box27823_10_gram47_run0 : Option (Grid 12) := box27823_10_gram47_run0Rows.map Grid.ofRows
private theorem box27823_10_gram47_run0_eq : (box27823_10_gram46_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031)) = box27823_10_gram47_run0 := by decide +kernel

private theorem box27823_10_gram47_run : box27823_10_gram46_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031) = box27823_10_gram47_run0 :=
  box27823_10_gram47_run0_eq

def box27823_10_gram47 : Tree 12 := .close 10 0xa184a18282b1826161b021b08490b21080b1b031
private theorem box27823_10_gram47_checked : box27823_10_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram47_run (by decide +kernel)

private def box27823_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram46_right.bind (run row27823Orientation.signs 11 0xa82121b0a18481b3a18284b182b18261b03161b021b0))).map Grid.toRows)
private def box27823_10_gram48_run0 : Option (Grid 12) := box27823_10_gram48_run0Rows.map Grid.ofRows
private theorem box27823_10_gram48_run0_eq : (box27823_10_gram46_right.bind (run row27823Orientation.signs 11 0xa82121b0a18481b3a18284b182b18261b03161b021b0)) = box27823_10_gram48_run0 := by decide +kernel

private theorem box27823_10_gram48_run : box27823_10_gram46_right.bind (run row27823Orientation.signs 11 0xa82121b0a18481b3a18284b182b18261b03161b021b0) = box27823_10_gram48_run0 :=
  box27823_10_gram48_run0_eq

def box27823_10_gram48 : Tree 12 := .close 11 0xa82121b0a18481b3a18284b182b18261b03161b021b0
private theorem box27823_10_gram48_checked : box27823_10_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram48_run (by decide +kernel)

def box27823_10_gram46 : Tree 12 := .split 12 0x8490b251403143918091903121b0a19491b381b380b3b031 1 11 (79646141330007) box27823_10_gram47 box27823_10_gram48
private theorem box27823_10_gram46_checked : box27823_10_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram46_run box27823_10_gram46_left_eq box27823_10_gram46_right_eq box27823_10_gram47_checked box27823_10_gram48_checked

private def box27823_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram45_right.bind (run row27823Orientation.signs 27 0x321021a832b6a18482b38193b26332b1b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b231b031))).map Grid.toRows)
private def box27823_10_gram49_run0 : Option (Grid 12) := box27823_10_gram49_run0Rows.map Grid.ofRows
private theorem box27823_10_gram49_run0_eq : (box27823_10_gram45_right.bind (run row27823Orientation.signs 27 0x321021a832b6a18482b38193b26332b1b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b231b031)) = box27823_10_gram49_run0 := by decide +kernel

private theorem box27823_10_gram49_run : box27823_10_gram45_right.bind (run row27823Orientation.signs 27 0x321021a832b6a18482b38193b26332b1b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b231b031) = box27823_10_gram49_run0 :=
  box27823_10_gram49_run0_eq

def box27823_10_gram49 : Tree 12 := .close 27 0x321021a832b6a18482b38193b26332b1b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b231b031
private theorem box27823_10_gram49_checked : box27823_10_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram49_run (by decide +kernel)

def box27823_10_gram45 : Tree 12 := .split 13 0xb25121b0321061b8b25161b021b0b25121b0b21081b3b251b031 3 11 (-70495200515027) box27823_10_gram46 box27823_10_gram49
private theorem box27823_10_gram45_checked : box27823_10_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram45_run box27823_10_gram45_left_eq box27823_10_gram45_right_eq box27823_10_gram46_checked box27823_10_gram49_checked

private def box27823_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram44_right.bind (run row27823Orientation.signs 7 0x321021b0a1b861b8b25384b1b031))).map Grid.toRows)
private def box27823_10_gram50_run0 : Option (Grid 12) := box27823_10_gram50_run0Rows.map Grid.ofRows
private theorem box27823_10_gram50_run0_eq : (box27823_10_gram44_right.bind (run row27823Orientation.signs 7 0x321021b0a1b861b8b25384b1b031)) = box27823_10_gram50_run0 := by decide +kernel

private theorem box27823_10_gram50_run : box27823_10_gram44_right.bind (run row27823Orientation.signs 7 0x321021b0a1b861b8b25384b1b031) = box27823_10_gram50_run0 :=
  box27823_10_gram50_run0_eq

private def box27823_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram50_run0 0 0 3 11 (-70495200515027) false).map Grid.toRows)
private def box27823_10_gram50_left : Option (Grid 12) := box27823_10_gram50_leftRows.map Grid.ofRows
private theorem box27823_10_gram50_left_eq : splitChild? row27823Orientation.signs box27823_10_gram50_run0 0 0 3 11 (-70495200515027) false = box27823_10_gram50_left := by decide +kernel

private def box27823_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram50_run0 0 0 3 11 (-70495200515027) true).map Grid.toRows)
private def box27823_10_gram50_right : Option (Grid 12) := box27823_10_gram50_rightRows.map Grid.ofRows
private theorem box27823_10_gram50_right_eq : splitChild? row27823Orientation.signs box27823_10_gram50_run0 0 0 3 11 (-70495200515027) true = box27823_10_gram50_right := by decide +kernel

private def box27823_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram50_left.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a06260b1ba81a981a2b0a18061a8a094a1848493a06260b143918091ba81a981a281903161b021b061a8a18498b382b391b381b380b38493b25353b143b160b1b031))).map Grid.toRows)
private def box27823_10_gram51_run0 : Option (Grid 12) := box27823_10_gram51_run0Rows.map Grid.ofRows
private theorem box27823_10_gram51_run0_eq : (box27823_10_gram50_left.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a06260b1ba81a981a2b0a18061a8a094a1848493a06260b143918091ba81a981a281903161b021b061a8a18498b382b391b381b380b38493b25353b143b160b1b031)) = box27823_10_gram51_run0 := by decide +kernel

private def box27823_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram51_run0.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a062))).map Grid.toRows)
private def box27823_10_gram51_run32 : Option (Grid 12) := box27823_10_gram51_run32Rows.map Grid.ofRows
private theorem box27823_10_gram51_run32_eq : (box27823_10_gram51_run0.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a062)) = box27823_10_gram51_run32 := by decide +kernel

private def box27823_10_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram51_run32.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8))).map Grid.toRows)
private def box27823_10_gram51_run64 : Option (Grid 12) := box27823_10_gram51_run64Rows.map Grid.ofRows
private theorem box27823_10_gram51_run64_eq : (box27823_10_gram51_run32.bind (run row27823Orientation.signs 32 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8)) = box27823_10_gram51_run64 := by decide +kernel

private def box27823_10_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram51_run64.bind (run row27823Orientation.signs 1 0xa810))).map Grid.toRows)
private def box27823_10_gram51_run96 : Option (Grid 12) := box27823_10_gram51_run96Rows.map Grid.ofRows
private theorem box27823_10_gram51_run96_eq : (box27823_10_gram51_run64.bind (run row27823Orientation.signs 1 0xa810)) = box27823_10_gram51_run96 := by decide +kernel

private theorem box27823_10_gram51_run : box27823_10_gram50_left.bind (run row27823Orientation.signs 97 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a06260b1ba81a981a2b0a18061a8a094a1848493a06260b143918091ba81a981a281903161b021b061a8a18498b382b391b381b380b38493b25353b143b160b1b031) = box27823_10_gram51_run96 :=
  run_from_eq row27823Orientation.signs 32 65 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a06260b1ba81a981a2b0a18061a8a094a1848493a06260b143918091ba81a981a281903161b021b061a8a18498b382b391b381b380b38493b25353b143b160b1b031 box27823_10_gram51_run0_eq (run_from_eq row27823Orientation.signs 32 33 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a062 box27823_10_gram51_run32_eq (run_from_eq row27823Orientation.signs 32 1 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8 box27823_10_gram51_run64_eq (box27823_10_gram51_run96_eq)))

def box27823_10_gram51 : Tree 12 := .close 97 0xa81080a48094a1848493a06243b14031a2b0b4a084a043b960a8a094a062ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a9814031a2b0b4a0a18060a8a194a094a06243b1ba81a981a2b0b4a0a18060a8a194a094a062ba81a981a2b0a18060a8a194a094a06260b1ba81a981a2b061b0a18061a860a8a194a094a06260b1ba81a981a2b0a18061a8a094a1848493a06260b143918091ba81a981a281903161b021b061a8a18498b382b391b381b380b38493b25353b143b160b1b031
private theorem box27823_10_gram51_checked : box27823_10_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram51_run (by decide +kernel)

private def box27823_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram50_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b18091a981a28121b08490a18491b381b380b3b25353b180918261b031903161b021b0849061b8b39898b382b391b381b380b360b1b031))).map Grid.toRows)
private def box27823_10_gram52_run0 : Option (Grid 12) := box27823_10_gram52_run0Rows.map Grid.ofRows
private theorem box27823_10_gram52_run0_eq : (box27823_10_gram50_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b18091a981a28121b08490a18491b381b380b3b25353b180918261b031903161b021b0849061b8b39898b382b391b381b380b360b1b031)) = box27823_10_gram52_run0 := by decide +kernel

private theorem box27823_10_gram52_run : box27823_10_gram50_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b18091a981a28121b08490a18491b381b380b3b25353b180918261b031903161b021b0849061b8b39898b382b391b381b380b360b1b031) = box27823_10_gram52_run0 :=
  box27823_10_gram52_run0_eq

def box27823_10_gram52 : Tree 12 := .close 31 0x80a4a094a06260b18091a981a28121b08490a18491b381b380b3b25353b180918261b031903161b021b0849061b8b39898b382b391b381b380b360b1b031
private theorem box27823_10_gram52_checked : box27823_10_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram52_run (by decide +kernel)

def box27823_10_gram50 : Tree 12 := .split 7 0x321021b0a1b861b8b25384b1b031 3 11 (-70495200515027) box27823_10_gram51 box27823_10_gram52
private theorem box27823_10_gram50_checked : box27823_10_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram50_run box27823_10_gram50_left_eq box27823_10_gram50_right_eq box27823_10_gram51_checked box27823_10_gram52_checked

def box27823_10_gram44 : Tree 12 := .split 1 0x98b3 1 11 (88120614730253) box27823_10_gram45 box27823_10_gram50
private theorem box27823_10_gram44_checked : box27823_10_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram44_run box27823_10_gram44_left_eq box27823_10_gram44_right_eq box27823_10_gram45_checked box27823_10_gram50_checked

def box27823_10_gram30 : Tree 12 := .split 1 0xb041 3 11 (-79713096845182) box27823_10_gram31 box27823_10_gram44
private theorem box27823_10_gram30_checked : box27823_10_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram30_run box27823_10_gram30_left_eq box27823_10_gram30_right_eq box27823_10_gram31_checked box27823_10_gram44_checked

def box27823_10_gram22 : Tree 12 := .split 0 0x0 1 11 (71171667929762) box27823_10_gram23 box27823_10_gram30
private theorem box27823_10_gram22_checked : box27823_10_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram22_run box27823_10_gram22_left_eq box27823_10_gram22_right_eq box27823_10_gram23_checked box27823_10_gram30_checked

private def box27823_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram21_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_10_gram53_run0 : Option (Grid 12) := box27823_10_gram53_run0Rows.map Grid.ofRows
private theorem box27823_10_gram53_run0_eq : (box27823_10_gram21_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_10_gram53_run0 := by decide +kernel

private theorem box27823_10_gram53_run : box27823_10_gram21_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_10_gram53_run0 :=
  box27823_10_gram53_run0_eq

def box27823_10_gram53 : Tree 12 := .close 1 0x98b3
private theorem box27823_10_gram53_checked : box27823_10_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram53_run (by decide +kernel)

def box27823_10_gram21 : Tree 12 := .split 0 0x0 3 11 (-61277304184871) box27823_10_gram22 box27823_10_gram53
private theorem box27823_10_gram21_checked : box27823_10_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram21_run box27823_10_gram21_left_eq box27823_10_gram21_right_eq box27823_10_gram22_checked box27823_10_gram53_checked

private def box27823_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_10_gram54_run0 : Option (Grid 12) := box27823_10_gram54_run0Rows.map Grid.ofRows
private theorem box27823_10_gram54_run0_eq : (box27823_10_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041)) = box27823_10_gram54_run0 := by decide +kernel

private theorem box27823_10_gram54_run : box27823_10_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041) = box27823_10_gram54_run0 :=
  box27823_10_gram54_run0_eq

private def box27823_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram54_run0 0 0 3 11 (-61277304184871) false).map Grid.toRows)
private def box27823_10_gram54_left : Option (Grid 12) := box27823_10_gram54_leftRows.map Grid.ofRows
private theorem box27823_10_gram54_left_eq : splitChild? row27823Orientation.signs box27823_10_gram54_run0 0 0 3 11 (-61277304184871) false = box27823_10_gram54_left := by decide +kernel

private def box27823_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram54_run0 0 0 3 11 (-61277304184871) true).map Grid.toRows)
private def box27823_10_gram54_right : Option (Grid 12) := box27823_10_gram54_rightRows.map Grid.ofRows
private theorem box27823_10_gram54_right_eq : splitChild? row27823Orientation.signs box27823_10_gram54_run0 0 0 3 11 (-61277304184871) true = box27823_10_gram54_right := by decide +kernel

private def box27823_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram54_left.bind (run row27823Orientation.signs 2 0x98b3b253))).map Grid.toRows)
private def box27823_10_gram55_run0 : Option (Grid 12) := box27823_10_gram55_run0Rows.map Grid.ofRows
private theorem box27823_10_gram55_run0_eq : (box27823_10_gram54_left.bind (run row27823Orientation.signs 2 0x98b3b253)) = box27823_10_gram55_run0 := by decide +kernel

private theorem box27823_10_gram55_run : box27823_10_gram54_left.bind (run row27823Orientation.signs 2 0x98b3b253) = box27823_10_gram55_run0 :=
  box27823_10_gram55_run0_eq

private def box27823_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram55_run0 0 0 1 11 (133232891062724) false).map Grid.toRows)
private def box27823_10_gram55_left : Option (Grid 12) := box27823_10_gram55_leftRows.map Grid.ofRows
private theorem box27823_10_gram55_left_eq : splitChild? row27823Orientation.signs box27823_10_gram55_run0 0 0 1 11 (133232891062724) false = box27823_10_gram55_left := by decide +kernel

private def box27823_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram55_run0 0 0 1 11 (133232891062724) true).map Grid.toRows)
private def box27823_10_gram55_right : Option (Grid 12) := box27823_10_gram55_rightRows.map Grid.ofRows
private theorem box27823_10_gram55_right_eq : splitChild? row27823Orientation.signs box27823_10_gram55_run0 0 0 1 11 (133232891062724) true = box27823_10_gram55_right := by decide +kernel

private def box27823_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram55_left.bind (run row27823Orientation.signs 10 0x3210b481a041215064a8a184849343b150b1b031))).map Grid.toRows)
private def box27823_10_gram56_run0 : Option (Grid 12) := box27823_10_gram56_run0Rows.map Grid.ofRows
private theorem box27823_10_gram56_run0_eq : (box27823_10_gram55_left.bind (run row27823Orientation.signs 10 0x3210b481a041215064a8a184849343b150b1b031)) = box27823_10_gram56_run0 := by decide +kernel

private theorem box27823_10_gram56_run : box27823_10_gram55_left.bind (run row27823Orientation.signs 10 0x3210b481a041215064a8a184849343b150b1b031) = box27823_10_gram56_run0 :=
  box27823_10_gram56_run0_eq

private def box27823_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram56_run0 0 0 3 11 (-79713096845182) false).map Grid.toRows)
private def box27823_10_gram56_left : Option (Grid 12) := box27823_10_gram56_leftRows.map Grid.ofRows
private theorem box27823_10_gram56_left_eq : splitChild? row27823Orientation.signs box27823_10_gram56_run0 0 0 3 11 (-79713096845182) false = box27823_10_gram56_left := by decide +kernel

private def box27823_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram56_run0 0 0 3 11 (-79713096845182) true).map Grid.toRows)
private def box27823_10_gram56_right : Option (Grid 12) := box27823_10_gram56_rightRows.map Grid.ofRows
private theorem box27823_10_gram56_right_eq : splitChild? row27823Orientation.signs box27823_10_gram56_run0 0 0 3 11 (-79713096845182) true = box27823_10_gram56_right := by decide +kernel

private def box27823_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram56_left.bind (run row27823Orientation.signs 32 0x10b8b0a480a4a0628091a2b060b4b0a4a094a062a981a2b060b4a094a1848493a253a062a981a2814031325064a8a3b460b4a18498b391b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_10_gram57_run0 : Option (Grid 12) := box27823_10_gram57_run0Rows.map Grid.ofRows
private theorem box27823_10_gram57_run0_eq : (box27823_10_gram56_left.bind (run row27823Orientation.signs 32 0x10b8b0a480a4a0628091a2b060b4b0a4a094a062a981a2b060b4a094a1848493a253a062a981a2814031325064a8a3b460b4a18498b391b3b4938493b25343b150b1b031)) = box27823_10_gram57_run0 := by decide +kernel

private def box27823_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram57_run0.bind (run row27823Orientation.signs 2 0x10b8b0a4))).map Grid.toRows)
private def box27823_10_gram57_run32 : Option (Grid 12) := box27823_10_gram57_run32Rows.map Grid.ofRows
private theorem box27823_10_gram57_run32_eq : (box27823_10_gram57_run0.bind (run row27823Orientation.signs 2 0x10b8b0a4)) = box27823_10_gram57_run32 := by decide +kernel

private theorem box27823_10_gram57_run : box27823_10_gram56_left.bind (run row27823Orientation.signs 34 0x10b8b0a480a4a0628091a2b060b4b0a4a094a062a981a2b060b4a094a1848493a253a062a981a2814031325064a8a3b460b4a18498b391b3b4938493b25343b150b1b031) = box27823_10_gram57_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0x10b8b0a480a4a0628091a2b060b4b0a4a094a062a981a2b060b4a094a1848493a253a062a981a2814031325064a8a3b460b4a18498b391b3b4938493b25343b150b1b031 box27823_10_gram57_run0_eq (box27823_10_gram57_run32_eq)

def box27823_10_gram57 : Tree 12 := .close 34 0x10b8b0a480a4a0628091a2b060b4b0a4a094a062a981a2b060b4a094a1848493a253a062a981a2814031325064a8a3b460b4a18498b391b3b4938493b25343b150b1b031
private theorem box27823_10_gram57_checked : box27823_10_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram57_run (by decide +kernel)

private def box27823_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram56_right.bind (run row27823Orientation.signs 4 0xa28163b8a3b482b3))).map Grid.toRows)
private def box27823_10_gram58_run0 : Option (Grid 12) := box27823_10_gram58_run0Rows.map Grid.ofRows
private theorem box27823_10_gram58_run0_eq : (box27823_10_gram56_right.bind (run row27823Orientation.signs 4 0xa28163b8a3b482b3)) = box27823_10_gram58_run0 := by decide +kernel

private theorem box27823_10_gram58_run : box27823_10_gram56_right.bind (run row27823Orientation.signs 4 0xa28163b8a3b482b3) = box27823_10_gram58_run0 :=
  box27823_10_gram58_run0_eq

private def box27823_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram58_run0 0 0 1 11 (119151226296734) false).map Grid.toRows)
private def box27823_10_gram58_left : Option (Grid 12) := box27823_10_gram58_leftRows.map Grid.ofRows
private theorem box27823_10_gram58_left_eq : splitChild? row27823Orientation.signs box27823_10_gram58_run0 0 0 1 11 (119151226296734) false = box27823_10_gram58_left := by decide +kernel

private def box27823_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram58_run0 0 0 1 11 (119151226296734) true).map Grid.toRows)
private def box27823_10_gram58_right : Option (Grid 12) := box27823_10_gram58_rightRows.map Grid.ofRows
private theorem box27823_10_gram58_right_eq : splitChild? row27823Orientation.signs box27823_10_gram58_run0 0 0 1 11 (119151226296734) true = box27823_10_gram58_right := by decide +kernel

private def box27823_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram58_left.bind (run row27823Orientation.signs 5 0x32502150a3b150b1b031))).map Grid.toRows)
private def box27823_10_gram59_run0 : Option (Grid 12) := box27823_10_gram59_run0Rows.map Grid.ofRows
private theorem box27823_10_gram59_run0_eq : (box27823_10_gram58_left.bind (run row27823Orientation.signs 5 0x32502150a3b150b1b031)) = box27823_10_gram59_run0 := by decide +kernel

private theorem box27823_10_gram59_run : box27823_10_gram58_left.bind (run row27823Orientation.signs 5 0x32502150a3b150b1b031) = box27823_10_gram59_run0 :=
  box27823_10_gram59_run0_eq

private def box27823_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram59_run0 0 0 3 11 (-70495200515027) false).map Grid.toRows)
private def box27823_10_gram59_left : Option (Grid 12) := box27823_10_gram59_leftRows.map Grid.ofRows
private theorem box27823_10_gram59_left_eq : splitChild? row27823Orientation.signs box27823_10_gram59_run0 0 0 3 11 (-70495200515027) false = box27823_10_gram59_left := by decide +kernel

private def box27823_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram59_run0 0 0 3 11 (-70495200515027) true).map Grid.toRows)
private def box27823_10_gram59_right : Option (Grid 12) := box27823_10_gram59_rightRows.map Grid.ofRows
private theorem box27823_10_gram59_right_eq : splitChild? row27823Orientation.signs box27823_10_gram59_run0 0 0 3 11 (-70495200515027) true = box27823_10_gram59_right := by decide +kernel

private def box27823_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram59_left.bind (run row27823Orientation.signs 30 0x312032b992b621b661b592b3b2a36532b2109210321021a7a2b3968121b0321021a7a3b4a18498b3a2b391b3b4938493b253925363b153b143b1b031))).map Grid.toRows)
private def box27823_10_gram60_run0 : Option (Grid 12) := box27823_10_gram60_run0Rows.map Grid.ofRows
private theorem box27823_10_gram60_run0_eq : (box27823_10_gram59_left.bind (run row27823Orientation.signs 30 0x312032b992b621b661b592b3b2a36532b2109210321021a7a2b3968121b0321021a7a3b4a18498b3a2b391b3b4938493b253925363b153b143b1b031)) = box27823_10_gram60_run0 := by decide +kernel

private theorem box27823_10_gram60_run : box27823_10_gram59_left.bind (run row27823Orientation.signs 30 0x312032b992b621b661b592b3b2a36532b2109210321021a7a2b3968121b0321021a7a3b4a18498b3a2b391b3b4938493b253925363b153b143b1b031) = box27823_10_gram60_run0 :=
  box27823_10_gram60_run0_eq

def box27823_10_gram60 : Tree 12 := .close 30 0x312032b992b621b661b592b3b2a36532b2109210321021a7a2b3968121b0321021a7a3b4a18498b3a2b391b3b4938493b253925363b153b143b1b031
private theorem box27823_10_gram60_checked : box27823_10_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram60_run (by decide +kernel)

private def box27823_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram59_right.bind (run row27823Orientation.signs 32 0xa8212190a1809120921092b621b661b5a094a18482b391b381b380b384939083b253a062653263b153b143b18091a981968161b021b0b210321063b8b39821a798b3a2b391b380b3b253925353b160b1b031))).map Grid.toRows)
private def box27823_10_gram61_run0 : Option (Grid 12) := box27823_10_gram61_run0Rows.map Grid.ofRows
private theorem box27823_10_gram61_run0_eq : (box27823_10_gram59_right.bind (run row27823Orientation.signs 32 0xa8212190a1809120921092b621b661b5a094a18482b391b381b380b384939083b253a062653263b153b143b18091a981968161b021b0b210321063b8b39821a798b3a2b391b380b3b253925353b160b1b031)) = box27823_10_gram61_run0 := by decide +kernel

private def box27823_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram61_run0.bind (run row27823Orientation.signs 9 0xa8212190a1809120921092b621b661b5a094))).map Grid.toRows)
private def box27823_10_gram61_run32 : Option (Grid 12) := box27823_10_gram61_run32Rows.map Grid.ofRows
private theorem box27823_10_gram61_run32_eq : (box27823_10_gram61_run0.bind (run row27823Orientation.signs 9 0xa8212190a1809120921092b621b661b5a094)) = box27823_10_gram61_run32 := by decide +kernel

private theorem box27823_10_gram61_run : box27823_10_gram59_right.bind (run row27823Orientation.signs 41 0xa8212190a1809120921092b621b661b5a094a18482b391b381b380b384939083b253a062653263b153b143b18091a981968161b021b0b210321063b8b39821a798b3a2b391b380b3b253925353b160b1b031) = box27823_10_gram61_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0xa8212190a1809120921092b621b661b5a094a18482b391b381b380b384939083b253a062653263b153b143b18091a981968161b021b0b210321063b8b39821a798b3a2b391b380b3b253925353b160b1b031 box27823_10_gram61_run0_eq (box27823_10_gram61_run32_eq)

def box27823_10_gram61 : Tree 12 := .close 41 0xa8212190a1809120921092b621b661b5a094a18482b391b381b380b384939083b253a062653263b153b143b18091a981968161b021b0b210321063b8b39821a798b3a2b391b380b3b253925353b160b1b031
private theorem box27823_10_gram61_checked : box27823_10_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram61_run (by decide +kernel)

def box27823_10_gram59 : Tree 12 := .split 5 0x32502150a3b150b1b031 3 11 (-70495200515027) box27823_10_gram60 box27823_10_gram61
private theorem box27823_10_gram59_checked : box27823_10_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram59_run box27823_10_gram59_left_eq box27823_10_gram59_right_eq box27823_10_gram60_checked box27823_10_gram61_checked

private def box27823_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram58_right.bind (run row27823Orientation.signs 29 0x80a4a094a06260b18091a9814031a2b0b21061b821a771b581b4a0b4a18491b380b38493a253a06284b1a3b143b160b1ba81b781b481b041b031))).map Grid.toRows)
private def box27823_10_gram62_run0 : Option (Grid 12) := box27823_10_gram62_run0Rows.map Grid.ofRows
private theorem box27823_10_gram62_run0_eq : (box27823_10_gram58_right.bind (run row27823Orientation.signs 29 0x80a4a094a06260b18091a9814031a2b0b21061b821a771b581b4a0b4a18491b380b38493a253a06284b1a3b143b160b1ba81b781b481b041b031)) = box27823_10_gram62_run0 := by decide +kernel

private theorem box27823_10_gram62_run : box27823_10_gram58_right.bind (run row27823Orientation.signs 29 0x80a4a094a06260b18091a9814031a2b0b21061b821a771b581b4a0b4a18491b380b38493a253a06284b1a3b143b160b1ba81b781b481b041b031) = box27823_10_gram62_run0 :=
  box27823_10_gram62_run0_eq

def box27823_10_gram62 : Tree 12 := .close 29 0x80a4a094a06260b18091a9814031a2b0b21061b821a771b581b4a0b4a18491b380b38493a253a06284b1a3b143b160b1ba81b781b481b041b031
private theorem box27823_10_gram62_checked : box27823_10_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram62_run (by decide +kernel)

def box27823_10_gram58 : Tree 12 := .split 4 0xa28163b8a3b482b3 1 11 (119151226296734) box27823_10_gram59 box27823_10_gram62
private theorem box27823_10_gram58_checked : box27823_10_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram58_run box27823_10_gram58_left_eq box27823_10_gram58_right_eq box27823_10_gram59_checked box27823_10_gram62_checked

def box27823_10_gram56 : Tree 12 := .split 10 0x3210b481a041215064a8a184849343b150b1b031 3 11 (-79713096845182) box27823_10_gram57 box27823_10_gram58
private theorem box27823_10_gram56_checked : box27823_10_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram56_run box27823_10_gram56_left_eq box27823_10_gram56_right_eq box27823_10_gram57_checked box27823_10_gram58_checked

private def box27823_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram55_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_10_gram63_run0 : Option (Grid 12) := box27823_10_gram63_run0Rows.map Grid.ofRows
private theorem box27823_10_gram63_run0_eq : (box27823_10_gram55_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_10_gram63_run0 := by decide +kernel

private theorem box27823_10_gram63_run : box27823_10_gram55_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_10_gram63_run0 :=
  box27823_10_gram63_run0_eq

def box27823_10_gram63 : Tree 12 := .close 1 0x43b1
private theorem box27823_10_gram63_checked : box27823_10_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram63_run (by decide +kernel)

def box27823_10_gram55 : Tree 12 := .split 2 0x98b3b253 1 11 (133232891062724) box27823_10_gram56 box27823_10_gram63
private theorem box27823_10_gram55_checked : box27823_10_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram55_run box27823_10_gram55_left_eq box27823_10_gram55_right_eq box27823_10_gram56_checked box27823_10_gram63_checked

private def box27823_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram54_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_10_gram64_run0 : Option (Grid 12) := box27823_10_gram64_run0Rows.map Grid.ofRows
private theorem box27823_10_gram64_run0_eq : (box27823_10_gram54_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_10_gram64_run0 := by decide +kernel

private theorem box27823_10_gram64_run : box27823_10_gram54_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_10_gram64_run0 :=
  box27823_10_gram64_run0_eq

def box27823_10_gram64 : Tree 12 := .close 1 0x98b3
private theorem box27823_10_gram64_checked : box27823_10_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram64_run (by decide +kernel)

def box27823_10_gram54 : Tree 12 := .split 7 0xa1b861b871b584b1ba81b781b041 3 11 (-61277304184871) box27823_10_gram55 box27823_10_gram64
private theorem box27823_10_gram54_checked : box27823_10_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram54_run box27823_10_gram54_left_eq box27823_10_gram54_right_eq box27823_10_gram55_checked box27823_10_gram64_checked

def box27823_10_gram20 : Tree 12 := .split 1 0xa3b8 1 11 (105069561530745) box27823_10_gram21 box27823_10_gram54
theorem box27823_10_gram20_checked : box27823_10_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram20_run box27823_10_gram20_left_eq box27823_10_gram20_right_eq box27823_10_gram21_checked box27823_10_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
