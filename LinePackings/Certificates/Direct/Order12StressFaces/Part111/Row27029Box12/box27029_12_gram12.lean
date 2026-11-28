module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram11_left.bind (run row27029Orientation.signs 25 0xba75b175a175b052b4a1b751b451504154a1a451a34171b5b175a175a451b251b0513210a1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_12_gram12_run0 : Option (Grid 12) := box27029_12_gram12_run0Rows.map Grid.ofRows
private theorem box27029_12_gram12_run0_eq : (box27029_12_gram11_left.bind (run row27029Orientation.signs 25 0xba75b175a175b052b4a1b751b451504154a1a451a34171b5b175a175a451b251b0513210a1b571b521b5ba75b175b781b751)) = box27029_12_gram12_run0 := by decide +kernel

private theorem box27029_12_gram12_run : box27029_12_gram11_left.bind (run row27029Orientation.signs 25 0xba75b175a175b052b4a1b751b451504154a1a451a34171b5b175a175a451b251b0513210a1b571b521b5ba75b175b781b751) = box27029_12_gram12_run0 :=
  box27029_12_gram12_run0_eq

private def box27029_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram12_run0 0 0 3 11 (-61820651595398) false).map Grid.toRows)
private def box27029_12_gram12_left : Option (Grid 12) := box27029_12_gram12_leftRows.map Grid.ofRows
private theorem box27029_12_gram12_left_eq : splitChild? row27029Orientation.signs box27029_12_gram12_run0 0 0 3 11 (-61820651595398) false = box27029_12_gram12_left := by decide +kernel

private def box27029_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram12_run0 0 0 3 11 (-61820651595398) true).map Grid.toRows)
private def box27029_12_gram12_right : Option (Grid 12) := box27029_12_gram12_rightRows.map Grid.ofRows
private theorem box27029_12_gram12_right_eq : splitChild? row27029Orientation.signs box27029_12_gram12_run0 0 0 3 11 (-61820651595398) true = box27029_12_gram12_right := by decide +kernel

private def box27029_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram12_left.bind (run row27029Orientation.signs 32 0x5410502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0a451b25121b05410b051502121b0a3b850b1b031))).map Grid.toRows)
private def box27029_12_gram13_run0 : Option (Grid 12) := box27029_12_gram13_run0Rows.map Grid.ofRows
private theorem box27029_12_gram13_run0_eq : (box27029_12_gram12_left.bind (run row27029Orientation.signs 32 0x5410502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0a451b25121b05410b051502121b0a3b850b1b031)) = box27029_12_gram13_run0 := by decide +kernel

private def box27029_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram13_run0.bind (run row27029Orientation.signs 1 0x5410))).map Grid.toRows)
private def box27029_12_gram13_run32 : Option (Grid 12) := box27029_12_gram13_run32Rows.map Grid.ofRows
private theorem box27029_12_gram13_run32_eq : (box27029_12_gram13_run0.bind (run row27029Orientation.signs 1 0x5410)) = box27029_12_gram13_run32 := by decide +kernel

private theorem box27029_12_gram13_run : box27029_12_gram12_left.bind (run row27029Orientation.signs 33 0x5410502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0a451b25121b05410b051502121b0a3b850b1b031) = box27029_12_gram13_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x5410502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0a451b25121b05410b051502121b0a3b850b1b031 box27029_12_gram13_run0_eq (box27029_12_gram13_run32_eq)

private def box27029_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram13_run32 0 0 1 11 (64959761640628) false).map Grid.toRows)
private def box27029_12_gram13_left : Option (Grid 12) := box27029_12_gram13_leftRows.map Grid.ofRows
private theorem box27029_12_gram13_left_eq : splitChild? row27029Orientation.signs box27029_12_gram13_run32 0 0 1 11 (64959761640628) false = box27029_12_gram13_left := by decide +kernel

private def box27029_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram13_run32 0 0 1 11 (64959761640628) true).map Grid.toRows)
private def box27029_12_gram13_right : Option (Grid 12) := box27029_12_gram13_rightRows.map Grid.ofRows
private theorem box27029_12_gram13_right_eq : splitChild? row27029Orientation.signs box27029_12_gram13_run32 0 0 1 11 (64959761640628) true = box27029_12_gram13_right := by decide +kernel

private def box27029_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram13_left.bind (run row27029Orientation.signs 13 0x803180baa8b781b771b5a0b5ba75a0b150b1b781b751b051b031))).map Grid.toRows)
private def box27029_12_gram14_run0 : Option (Grid 12) := box27029_12_gram14_run0Rows.map Grid.ofRows
private theorem box27029_12_gram14_run0_eq : (box27029_12_gram13_left.bind (run row27029Orientation.signs 13 0x803180baa8b781b771b5a0b5ba75a0b150b1b781b751b051b031)) = box27029_12_gram14_run0 := by decide +kernel

private theorem box27029_12_gram14_run : box27029_12_gram13_left.bind (run row27029Orientation.signs 13 0x803180baa8b781b771b5a0b5ba75a0b150b1b781b751b051b031) = box27029_12_gram14_run0 :=
  box27029_12_gram14_run0_eq

def box27029_12_gram14 : Tree 12 := .close 13 0x803180baa8b781b771b5a0b5ba75a0b150b1b781b751b051b031
private theorem box27029_12_gram14_checked : box27029_12_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram14_run (by decide +kernel)

private def box27029_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram13_right.bind (run row27029Orientation.signs 17 0x321074b3b751b25121b095ba73b871b574a573a5ba7554b1a3b153b1b751b431b031))).map Grid.toRows)
private def box27029_12_gram15_run0 : Option (Grid 12) := box27029_12_gram15_run0Rows.map Grid.ofRows
private theorem box27029_12_gram15_run0_eq : (box27029_12_gram13_right.bind (run row27029Orientation.signs 17 0x321074b3b751b25121b095ba73b871b574a573a5ba7554b1a3b153b1b751b431b031)) = box27029_12_gram15_run0 := by decide +kernel

private theorem box27029_12_gram15_run : box27029_12_gram13_right.bind (run row27029Orientation.signs 17 0x321074b3b751b25121b095ba73b871b574a573a5ba7554b1a3b153b1b751b431b031) = box27029_12_gram15_run0 :=
  box27029_12_gram15_run0_eq

private def box27029_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram15_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27029_12_gram15_left : Option (Grid 12) := box27029_12_gram15_leftRows.map Grid.ofRows
private theorem box27029_12_gram15_left_eq : splitChild? row27029Orientation.signs box27029_12_gram15_run0 0 0 3 11 (-79436896650868) false = box27029_12_gram15_left := by decide +kernel

private def box27029_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram15_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27029_12_gram15_right : Option (Grid 12) := box27029_12_gram15_rightRows.map Grid.ofRows
private theorem box27029_12_gram15_right_eq : splitChild? row27029Orientation.signs box27029_12_gram15_run0 0 0 3 11 (-79436896650868) true = box27029_12_gram15_right := by decide +kernel

private def box27029_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram15_left.bind (run row27029Orientation.signs 6 0x54a75471a4317431a3b873b8))).map Grid.toRows)
private def box27029_12_gram16_run0 : Option (Grid 12) := box27029_12_gram16_run0Rows.map Grid.ofRows
private theorem box27029_12_gram16_run0_eq : (box27029_12_gram15_left.bind (run row27029Orientation.signs 6 0x54a75471a4317431a3b873b8)) = box27029_12_gram16_run0 := by decide +kernel

private theorem box27029_12_gram16_run : box27029_12_gram15_left.bind (run row27029Orientation.signs 6 0x54a75471a4317431a3b873b8) = box27029_12_gram16_run0 :=
  box27029_12_gram16_run0_eq

def box27029_12_gram16 : Tree 12 := .close 6 0x54a75471a4317431a3b873b8
private theorem box27029_12_gram16_checked : box27029_12_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram16_run (by decide +kernel)

private def box27029_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram15_right.bind (run row27029Orientation.signs 21 0x3240321042a992b6329593549254b9a395a3423121b042305410b21093b4a4b3a3b132b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram17_run0 : Option (Grid 12) := box27029_12_gram17_run0Rows.map Grid.ofRows
private theorem box27029_12_gram17_run0_eq : (box27029_12_gram15_right.bind (run row27029Orientation.signs 21 0x3240321042a992b6329593549254b9a395a3423121b042305410b21093b4a4b3a3b132b150b1b431b031)) = box27029_12_gram17_run0 := by decide +kernel

private theorem box27029_12_gram17_run : box27029_12_gram15_right.bind (run row27029Orientation.signs 21 0x3240321042a992b6329593549254b9a395a3423121b042305410b21093b4a4b3a3b132b150b1b431b031) = box27029_12_gram17_run0 :=
  box27029_12_gram17_run0_eq

def box27029_12_gram17 : Tree 12 := .close 21 0x3240321042a992b6329593549254b9a395a3423121b042305410b21093b4a4b3a3b132b150b1b431b031
private theorem box27029_12_gram17_checked : box27029_12_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram17_run (by decide +kernel)

def box27029_12_gram15 : Tree 12 := .split 17 0x321074b3b751b25121b095ba73b871b574a573a5ba7554b1a3b153b1b751b431b031 3 11 (-79436896650868) box27029_12_gram16 box27029_12_gram17
private theorem box27029_12_gram15_checked : box27029_12_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram15_run box27029_12_gram15_left_eq box27029_12_gram15_right_eq box27029_12_gram16_checked box27029_12_gram17_checked

def box27029_12_gram13 : Tree 12 := .split 33 0x5410502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0b251b051502121b0a451b25121b05410b051502121b0a3b850b1b031 1 11 (64959761640628) box27029_12_gram14 box27029_12_gram15
private theorem box27029_12_gram13_checked : box27029_12_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram13_run box27029_12_gram13_left_eq box27029_12_gram13_right_eq box27029_12_gram14_checked box27029_12_gram15_checked

private def box27029_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram12_right.bind (run row27029Orientation.signs 32 0xb46363b2b462635252b132b16471b251b431b23142317621742161b0423021306320b310321064a974a5a6b360b26352b152615232b1a451b251b051423150214230213063205410b210321021b36052a3b132b150b1b031))).map Grid.toRows)
private def box27029_12_gram18_run0 : Option (Grid 12) := box27029_12_gram18_run0Rows.map Grid.ofRows
private theorem box27029_12_gram18_run0_eq : (box27029_12_gram12_right.bind (run row27029Orientation.signs 32 0xb46363b2b462635252b132b16471b251b431b23142317621742161b0423021306320b310321064a974a5a6b360b26352b152615232b1a451b251b051423150214230213063205410b210321021b36052a3b132b150b1b031)) = box27029_12_gram18_run0 := by decide +kernel

private def box27029_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram18_run0.bind (run row27029Orientation.signs 12 0xb46363b2b462635252b132b16471b251b431b23142317621))).map Grid.toRows)
private def box27029_12_gram18_run32 : Option (Grid 12) := box27029_12_gram18_run32Rows.map Grid.ofRows
private theorem box27029_12_gram18_run32_eq : (box27029_12_gram18_run0.bind (run row27029Orientation.signs 12 0xb46363b2b462635252b132b16471b251b431b23142317621)) = box27029_12_gram18_run32 := by decide +kernel

private theorem box27029_12_gram18_run : box27029_12_gram12_right.bind (run row27029Orientation.signs 44 0xb46363b2b462635252b132b16471b251b431b23142317621742161b0423021306320b310321064a974a5a6b360b26352b152615232b1a451b251b051423150214230213063205410b210321021b36052a3b132b150b1b031) = box27029_12_gram18_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0xb46363b2b462635252b132b16471b251b431b23142317621742161b0423021306320b310321064a974a5a6b360b26352b152615232b1a451b251b051423150214230213063205410b210321021b36052a3b132b150b1b031 box27029_12_gram18_run0_eq (box27029_12_gram18_run32_eq)

def box27029_12_gram18 : Tree 12 := .close 44 0xb46363b2b462635252b132b16471b251b431b23142317621742161b0423021306320b310321064a974a5a6b360b26352b152615232b1a451b251b051423150214230213063205410b210321021b36052a3b132b150b1b031
private theorem box27029_12_gram18_checked : box27029_12_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram18_run (by decide +kernel)

def box27029_12_gram12 : Tree 12 := .split 25 0xba75b175a175b052b4a1b751b451504154a1a451a34171b5b175a175a451b251b0513210a1b571b521b5ba75b175b781b751 3 11 (-61820651595398) box27029_12_gram13 box27029_12_gram18
theorem box27029_12_gram12_checked : box27029_12_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram12_run box27029_12_gram12_left_eq box27029_12_gram12_right_eq box27029_12_gram13_checked box27029_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
