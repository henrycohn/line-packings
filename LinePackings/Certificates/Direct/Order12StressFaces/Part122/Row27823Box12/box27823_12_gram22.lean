module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box12.Bounds

/-! # Gram checks for row 27823 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27823_12_gram22_run0 : Option (Grid 12) := box27823_12_gram22_run0Rows.map Grid.ofRows
private theorem box27823_12_gram22_run0_eq : (box27823_12_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8)) = box27823_12_gram22_run0 := by decide +kernel

private theorem box27823_12_gram22_run : box27823_12_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8) = box27823_12_gram22_run0 :=
  box27823_12_gram22_run0_eq

private def box27823_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram22_run0 0 0 1 11 (105271805805849) false).map Grid.toRows)
private def box27823_12_gram22_left : Option (Grid 12) := box27823_12_gram22_leftRows.map Grid.ofRows
private theorem box27823_12_gram22_left_eq : splitChild? row27823Orientation.signs box27823_12_gram22_run0 0 0 1 11 (105271805805849) false = box27823_12_gram22_left := by decide +kernel

private def box27823_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram22_run0 0 0 1 11 (105271805805849) true).map Grid.toRows)
private def box27823_12_gram22_right : Option (Grid 12) := box27823_12_gram22_rightRows.map Grid.ofRows
private theorem box27823_12_gram22_right_eq : splitChild? row27823Orientation.signs box27823_12_gram22_run0 0 0 1 11 (105271805805849) true = box27823_12_gram22_right := by decide +kernel

private theorem box27823_12_gram23_run : box27823_12_gram22_left.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram22_left :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram22_left

private def box27823_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram22_left 0 0 3 11 (-61820651595398) false).map Grid.toRows)
private def box27823_12_gram23_left : Option (Grid 12) := box27823_12_gram23_leftRows.map Grid.ofRows
private theorem box27823_12_gram23_left_eq : splitChild? row27823Orientation.signs box27823_12_gram22_left 0 0 3 11 (-61820651595398) false = box27823_12_gram23_left := by decide +kernel

private def box27823_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram22_left 0 0 3 11 (-61820651595398) true).map Grid.toRows)
private def box27823_12_gram23_right : Option (Grid 12) := box27823_12_gram23_rightRows.map Grid.ofRows
private theorem box27823_12_gram23_right_eq : splitChild? row27823Orientation.signs box27823_12_gram22_left 0 0 3 11 (-61820651595398) true = box27823_12_gram23_right := by decide +kernel

private theorem box27823_12_gram24_run : box27823_12_gram23_left.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram23_left :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram23_left

private def box27823_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram23_left 0 0 1 11 (73600118359728) false).map Grid.toRows)
private def box27823_12_gram24_left : Option (Grid 12) := box27823_12_gram24_leftRows.map Grid.ofRows
private theorem box27823_12_gram24_left_eq : splitChild? row27823Orientation.signs box27823_12_gram23_left 0 0 1 11 (73600118359728) false = box27823_12_gram24_left := by decide +kernel

private def box27823_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram23_left 0 0 1 11 (73600118359728) true).map Grid.toRows)
private def box27823_12_gram24_right : Option (Grid 12) := box27823_12_gram24_rightRows.map Grid.ofRows
private theorem box27823_12_gram24_right_eq : splitChild? row27823Orientation.signs box27823_12_gram23_left 0 0 1 11 (73600118359728) true = box27823_12_gram24_right := by decide +kernel

private def box27823_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram24_left.bind (run row27823Orientation.signs 16 0xb251321021b0b251b051502121b0b251b051502121b0b251b051502121b5b031))).map Grid.toRows)
private def box27823_12_gram25_run0 : Option (Grid 12) := box27823_12_gram25_run0Rows.map Grid.ofRows
private theorem box27823_12_gram25_run0_eq : (box27823_12_gram24_left.bind (run row27823Orientation.signs 16 0xb251321021b0b251b051502121b0b251b051502121b0b251b051502121b5b031)) = box27823_12_gram25_run0 := by decide +kernel

private theorem box27823_12_gram25_run : box27823_12_gram24_left.bind (run row27823Orientation.signs 16 0xb251321021b0b251b051502121b0b251b051502121b0b251b051502121b5b031) = box27823_12_gram25_run0 :=
  box27823_12_gram25_run0_eq

private def box27823_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram25_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27823_12_gram25_left : Option (Grid 12) := box27823_12_gram25_leftRows.map Grid.ofRows
private theorem box27823_12_gram25_left_eq : splitChild? row27823Orientation.signs box27823_12_gram25_run0 0 0 3 11 (-79436896650868) false = box27823_12_gram25_left := by decide +kernel

private def box27823_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram25_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27823_12_gram25_right : Option (Grid 12) := box27823_12_gram25_rightRows.map Grid.ofRows
private theorem box27823_12_gram25_right_eq : splitChild? row27823Orientation.signs box27823_12_gram25_run0 0 0 3 11 (-79436896650868) true = box27823_12_gram25_right := by decide +kernel

private theorem box27823_12_gram26_run : box27823_12_gram25_left.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram25_left :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram25_left

private def box27823_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram25_left 0 0 1 11 (57764274636668) false).map Grid.toRows)
private def box27823_12_gram26_left : Option (Grid 12) := box27823_12_gram26_leftRows.map Grid.ofRows
private theorem box27823_12_gram26_left_eq : splitChild? row27823Orientation.signs box27823_12_gram25_left 0 0 1 11 (57764274636668) false = box27823_12_gram26_left := by decide +kernel

private def box27823_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram25_left 0 0 1 11 (57764274636668) true).map Grid.toRows)
private def box27823_12_gram26_right : Option (Grid 12) := box27823_12_gram26_rightRows.map Grid.ofRows
private theorem box27823_12_gram26_right_eq : splitChild? row27823Orientation.signs box27823_12_gram25_left 0 0 1 11 (57764274636668) true = box27823_12_gram26_right := by decide +kernel

private def box27823_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram26_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_12_gram27_run0 : Option (Grid 12) := box27823_12_gram27_run0Rows.map Grid.ofRows
private theorem box27823_12_gram27_run0_eq : (box27823_12_gram26_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_12_gram27_run0 := by decide +kernel

private theorem box27823_12_gram27_run : box27823_12_gram26_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_12_gram27_run0 :=
  box27823_12_gram27_run0_eq

def box27823_12_gram27 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_12_gram27_checked : box27823_12_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram27_run (by decide +kernel)

private def box27823_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram26_right.bind (run row27823Orientation.signs 2 0x84b1a3b1))).map Grid.toRows)
private def box27823_12_gram28_run0 : Option (Grid 12) := box27823_12_gram28_run0Rows.map Grid.ofRows
private theorem box27823_12_gram28_run0_eq : (box27823_12_gram26_right.bind (run row27823Orientation.signs 2 0x84b1a3b1)) = box27823_12_gram28_run0 := by decide +kernel

private theorem box27823_12_gram28_run : box27823_12_gram26_right.bind (run row27823Orientation.signs 2 0x84b1a3b1) = box27823_12_gram28_run0 :=
  box27823_12_gram28_run0_eq

private def box27823_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram28_run0 0 0 3 11 (-88245019178603) false).map Grid.toRows)
private def box27823_12_gram28_left : Option (Grid 12) := box27823_12_gram28_leftRows.map Grid.ofRows
private theorem box27823_12_gram28_left_eq : splitChild? row27823Orientation.signs box27823_12_gram28_run0 0 0 3 11 (-88245019178603) false = box27823_12_gram28_left := by decide +kernel

private def box27823_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram28_run0 0 0 3 11 (-88245019178603) true).map Grid.toRows)
private def box27823_12_gram28_right : Option (Grid 12) := box27823_12_gram28_rightRows.map Grid.ofRows
private theorem box27823_12_gram28_right_eq : splitChild? row27823Orientation.signs box27823_12_gram28_run0 0 0 3 11 (-88245019178603) true = box27823_12_gram28_right := by decide +kernel

private def box27823_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram28_left.bind (run row27823Orientation.signs 30 0xb2a3ba83b283a352a5b1a3b132b1b2a182a1ba81a281ba21a8213210a184a2b38493819382b14391ba81b25121b0a19498b391b381b353b143b1b031))).map Grid.toRows)
private def box27823_12_gram29_run0 : Option (Grid 12) := box27823_12_gram29_run0Rows.map Grid.ofRows
private theorem box27823_12_gram29_run0_eq : (box27823_12_gram28_left.bind (run row27823Orientation.signs 30 0xb2a3ba83b283a352a5b1a3b132b1b2a182a1ba81a281ba21a8213210a184a2b38493819382b14391ba81b25121b0a19498b391b381b353b143b1b031)) = box27823_12_gram29_run0 := by decide +kernel

private theorem box27823_12_gram29_run : box27823_12_gram28_left.bind (run row27823Orientation.signs 30 0xb2a3ba83b283a352a5b1a3b132b1b2a182a1ba81a281ba21a8213210a184a2b38493819382b14391ba81b25121b0a19498b391b381b353b143b1b031) = box27823_12_gram29_run0 :=
  box27823_12_gram29_run0_eq

def box27823_12_gram29 : Tree 12 := .close 30 0xb2a3ba83b283a352a5b1a3b132b1b2a182a1ba81a281ba21a8213210a184a2b38493819382b14391ba81b25121b0a19498b391b381b353b143b1b031
private theorem box27823_12_gram29_checked : box27823_12_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram29_run (by decide +kernel)

private def box27823_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram28_right.bind (run row27823Orientation.signs 13 0xa821a18482b384938193439121b0b210a19498b391b332b1b031))).map Grid.toRows)
private def box27823_12_gram30_run0 : Option (Grid 12) := box27823_12_gram30_run0Rows.map Grid.ofRows
private theorem box27823_12_gram30_run0_eq : (box27823_12_gram28_right.bind (run row27823Orientation.signs 13 0xa821a18482b384938193439121b0b210a19498b391b332b1b031)) = box27823_12_gram30_run0 := by decide +kernel

private theorem box27823_12_gram30_run : box27823_12_gram28_right.bind (run row27823Orientation.signs 13 0xa821a18482b384938193439121b0b210a19498b391b332b1b031) = box27823_12_gram30_run0 :=
  box27823_12_gram30_run0_eq

def box27823_12_gram30 : Tree 12 := .close 13 0xa821a18482b384938193439121b0b210a19498b391b332b1b031
private theorem box27823_12_gram30_checked : box27823_12_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram30_run (by decide +kernel)

def box27823_12_gram28 : Tree 12 := .split 2 0x84b1a3b1 3 11 (-88245019178603) box27823_12_gram29 box27823_12_gram30
private theorem box27823_12_gram28_checked : box27823_12_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram28_run box27823_12_gram28_left_eq box27823_12_gram28_right_eq box27823_12_gram29_checked box27823_12_gram30_checked

def box27823_12_gram26 : Tree 12 := .split 0 0x0 1 11 (57764274636668) box27823_12_gram27 box27823_12_gram28
private theorem box27823_12_gram26_checked : box27823_12_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram26_run box27823_12_gram26_left_eq box27823_12_gram26_right_eq box27823_12_gram27_checked box27823_12_gram28_checked

private def box27823_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram25_right.bind (run row27823Orientation.signs 20 0x321021b6613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b231b031))).map Grid.toRows)
private def box27823_12_gram31_run0 : Option (Grid 12) := box27823_12_gram31_run0Rows.map Grid.ofRows
private theorem box27823_12_gram31_run0_eq : (box27823_12_gram25_right.bind (run row27823Orientation.signs 20 0x321021b6613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b231b031)) = box27823_12_gram31_run0 := by decide +kernel

private theorem box27823_12_gram31_run : box27823_12_gram25_right.bind (run row27823Orientation.signs 20 0x321021b6613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b231b031) = box27823_12_gram31_run0 :=
  box27823_12_gram31_run0_eq

def box27823_12_gram31 : Tree 12 := .close 20 0x321021b6613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b231b031
private theorem box27823_12_gram31_checked : box27823_12_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram31_run (by decide +kernel)

def box27823_12_gram25 : Tree 12 := .split 16 0xb251321021b0b251b051502121b0b251b051502121b0b251b051502121b5b031 3 11 (-79436896650868) box27823_12_gram26 box27823_12_gram31
private theorem box27823_12_gram25_checked : box27823_12_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram25_run box27823_12_gram25_left_eq box27823_12_gram25_right_eq box27823_12_gram26_checked box27823_12_gram31_checked

private def box27823_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041))).map Grid.toRows)
private def box27823_12_gram32_run0 : Option (Grid 12) := box27823_12_gram32_run0Rows.map Grid.ofRows
private theorem box27823_12_gram32_run0_eq : (box27823_12_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041)) = box27823_12_gram32_run0 := by decide +kernel

private theorem box27823_12_gram32_run : box27823_12_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041) = box27823_12_gram32_run0 :=
  box27823_12_gram32_run0_eq

private def box27823_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram32_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27823_12_gram32_left : Option (Grid 12) := box27823_12_gram32_leftRows.map Grid.ofRows
private theorem box27823_12_gram32_left_eq : splitChild? row27823Orientation.signs box27823_12_gram32_run0 0 0 3 11 (-79436896650868) false = box27823_12_gram32_left := by decide +kernel

private def box27823_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram32_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27823_12_gram32_right : Option (Grid 12) := box27823_12_gram32_rightRows.map Grid.ofRows
private theorem box27823_12_gram32_right_eq : splitChild? row27823Orientation.signs box27823_12_gram32_run0 0 0 3 11 (-79436896650868) true = box27823_12_gram32_right := by decide +kernel

private def box27823_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram32_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_12_gram33_run0 : Option (Grid 12) := box27823_12_gram33_run0Rows.map Grid.ofRows
private theorem box27823_12_gram33_run0_eq : (box27823_12_gram32_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_12_gram33_run0 := by decide +kernel

private theorem box27823_12_gram33_run : box27823_12_gram32_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_12_gram33_run0 :=
  box27823_12_gram33_run0_eq

private def box27823_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram33_run0 0 0 1 11 (89435962082788) false).map Grid.toRows)
private def box27823_12_gram33_left : Option (Grid 12) := box27823_12_gram33_leftRows.map Grid.ofRows
private theorem box27823_12_gram33_left_eq : splitChild? row27823Orientation.signs box27823_12_gram33_run0 0 0 1 11 (89435962082788) false = box27823_12_gram33_left := by decide +kernel

private def box27823_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram33_run0 0 0 1 11 (89435962082788) true).map Grid.toRows)
private def box27823_12_gram33_right : Option (Grid 12) := box27823_12_gram33_rightRows.map Grid.ofRows
private theorem box27823_12_gram33_right_eq : splitChild? row27823Orientation.signs box27823_12_gram33_run0 0 0 1 11 (89435962082788) true = box27823_12_gram33_right := by decide +kernel

private theorem box27823_12_gram34_run : box27823_12_gram33_left.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram33_left :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram33_left

private def box27823_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram33_left 0 0 3 11 (-88245019178603) false).map Grid.toRows)
private def box27823_12_gram34_left : Option (Grid 12) := box27823_12_gram34_leftRows.map Grid.ofRows
private theorem box27823_12_gram34_left_eq : splitChild? row27823Orientation.signs box27823_12_gram33_left 0 0 3 11 (-88245019178603) false = box27823_12_gram34_left := by decide +kernel

private def box27823_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram33_left 0 0 3 11 (-88245019178603) true).map Grid.toRows)
private def box27823_12_gram34_right : Option (Grid 12) := box27823_12_gram34_rightRows.map Grid.ofRows
private theorem box27823_12_gram34_right_eq : splitChild? row27823Orientation.signs box27823_12_gram33_left 0 0 3 11 (-88245019178603) true = box27823_12_gram34_right := by decide +kernel

private def box27823_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram34_left.bind (run row27823Orientation.signs 32 0xa094908380a2a06282b182a180a1a981a281a82121b0b2a0b2a6a194a094a06260b182a1a981a281ba2161a8a18482b1ba81a19484938193a981903121b061b898b391b381b380b3b25353b143b1b031))).map Grid.toRows)
private def box27823_12_gram35_run0 : Option (Grid 12) := box27823_12_gram35_run0Rows.map Grid.ofRows
private theorem box27823_12_gram35_run0_eq : (box27823_12_gram34_left.bind (run row27823Orientation.signs 32 0xa094908380a2a06282b182a180a1a981a281a82121b0b2a0b2a6a194a094a06260b182a1a981a281ba2161a8a18482b1ba81a19484938193a981903121b061b898b391b381b380b3b25353b143b1b031)) = box27823_12_gram35_run0 := by decide +kernel

private def box27823_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram35_run0.bind (run row27823Orientation.signs 8 0xa094908380a2a06282b182a180a1a981))).map Grid.toRows)
private def box27823_12_gram35_run32 : Option (Grid 12) := box27823_12_gram35_run32Rows.map Grid.ofRows
private theorem box27823_12_gram35_run32_eq : (box27823_12_gram35_run0.bind (run row27823Orientation.signs 8 0xa094908380a2a06282b182a180a1a981)) = box27823_12_gram35_run32 := by decide +kernel

private theorem box27823_12_gram35_run : box27823_12_gram34_left.bind (run row27823Orientation.signs 40 0xa094908380a2a06282b182a180a1a981a281a82121b0b2a0b2a6a194a094a06260b182a1a981a281ba2161a8a18482b1ba81a19484938193a981903121b061b898b391b381b380b3b25353b143b1b031) = box27823_12_gram35_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0xa094908380a2a06282b182a180a1a981a281a82121b0b2a0b2a6a194a094a06260b182a1a981a281ba2161a8a18482b1ba81a19484938193a981903121b061b898b391b381b380b3b25353b143b1b031 box27823_12_gram35_run0_eq (box27823_12_gram35_run32_eq)

def box27823_12_gram35 : Tree 12 := .close 40 0xa094908380a2a06282b182a180a1a981a281a82121b0b2a0b2a6a194a094a06260b182a1a981a281ba2161a8a18482b1ba81a19484938193a981903121b061b898b391b381b380b3b25353b143b1b031
private theorem box27823_12_gram35_checked : box27823_12_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram35_run (by decide +kernel)

private def box27823_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram34_right.bind (run row27823Orientation.signs 12 0x61b8a3b4b4934391ba81b25121b098b391b381b3b253b031))).map Grid.toRows)
private def box27823_12_gram36_run0 : Option (Grid 12) := box27823_12_gram36_run0Rows.map Grid.ofRows
private theorem box27823_12_gram36_run0_eq : (box27823_12_gram34_right.bind (run row27823Orientation.signs 12 0x61b8a3b4b4934391ba81b25121b098b391b381b3b253b031)) = box27823_12_gram36_run0 := by decide +kernel

private theorem box27823_12_gram36_run : box27823_12_gram34_right.bind (run row27823Orientation.signs 12 0x61b8a3b4b4934391ba81b25121b098b391b381b3b253b031) = box27823_12_gram36_run0 :=
  box27823_12_gram36_run0_eq

private def box27823_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram36_run0 0 0 1 11 (81518040221258) false).map Grid.toRows)
private def box27823_12_gram36_left : Option (Grid 12) := box27823_12_gram36_leftRows.map Grid.ofRows
private theorem box27823_12_gram36_left_eq : splitChild? row27823Orientation.signs box27823_12_gram36_run0 0 0 1 11 (81518040221258) false = box27823_12_gram36_left := by decide +kernel

private def box27823_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram36_run0 0 0 1 11 (81518040221258) true).map Grid.toRows)
private def box27823_12_gram36_right : Option (Grid 12) := box27823_12_gram36_rightRows.map Grid.ofRows
private theorem box27823_12_gram36_right_eq : splitChild? row27823Orientation.signs box27823_12_gram36_run0 0 0 1 11 (81518040221258) true = box27823_12_gram36_right := by decide +kernel

private def box27823_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram36_left.bind (run row27823Orientation.signs 24 0x521021a8a1848493a25382b132b14391826161b021b0b2103210a5b391b381b384b1a3b153b160b150b1b251b03121b0))).map Grid.toRows)
private def box27823_12_gram37_run0 : Option (Grid 12) := box27823_12_gram37_run0Rows.map Grid.ofRows
private theorem box27823_12_gram37_run0_eq : (box27823_12_gram36_left.bind (run row27823Orientation.signs 24 0x521021a8a1848493a25382b132b14391826161b021b0b2103210a5b391b381b384b1a3b153b160b150b1b251b03121b0)) = box27823_12_gram37_run0 := by decide +kernel

private theorem box27823_12_gram37_run : box27823_12_gram36_left.bind (run row27823Orientation.signs 24 0x521021a8a1848493a25382b132b14391826161b021b0b2103210a5b391b381b384b1a3b153b160b150b1b251b03121b0) = box27823_12_gram37_run0 :=
  box27823_12_gram37_run0_eq

def box27823_12_gram37 : Tree 12 := .close 24 0x521021a8a1848493a25382b132b14391826161b021b0b2103210a5b391b381b384b1a3b153b160b150b1b251b03121b0
private theorem box27823_12_gram37_checked : box27823_12_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram37_run (by decide +kernel)

private def box27823_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram36_right.bind (run row27823Orientation.signs 32 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b261826190314031ba2161b021b0325061a8a3b4a18491b381b3b493849343b182b132b160b150b1ba81b031))).map Grid.toRows)
private def box27823_12_gram38_run0 : Option (Grid 12) := box27823_12_gram38_run0Rows.map Grid.ofRows
private theorem box27823_12_gram38_run0_eq : (box27823_12_gram36_right.bind (run row27823Orientation.signs 32 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b261826190314031ba2161b021b0325061a8a3b4a18491b381b3b493849343b182b132b160b150b1ba81b031)) = box27823_12_gram38_run0 := by decide +kernel

private def box27823_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram38_run0.bind (run row27823Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27823_12_gram38_run32 : Option (Grid 12) := box27823_12_gram38_run32Rows.map Grid.ofRows
private theorem box27823_12_gram38_run32_eq : (box27823_12_gram38_run0.bind (run row27823Orientation.signs 1 0xa094)) = box27823_12_gram38_run32 := by decide +kernel

private theorem box27823_12_gram38_run : box27823_12_gram36_right.bind (run row27823Orientation.signs 33 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b261826190314031ba2161b021b0325061a8a3b4a18491b381b3b493849343b182b132b160b150b1ba81b031) = box27823_12_gram38_run32 :=
  run_from_eq row27823Orientation.signs 32 1 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b261826190314031ba2161b021b0325061a8a3b4a18491b381b3b493849343b182b132b160b150b1ba81b031 box27823_12_gram38_run0_eq (box27823_12_gram38_run32_eq)

def box27823_12_gram38 : Tree 12 := .close 33 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b261826190314031ba2161b021b0325061a8a3b4a18491b381b3b493849343b182b132b160b150b1ba81b031
private theorem box27823_12_gram38_checked : box27823_12_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram38_run (by decide +kernel)

def box27823_12_gram36 : Tree 12 := .split 12 0x61b8a3b4b4934391ba81b25121b098b391b381b3b253b031 1 11 (81518040221258) box27823_12_gram37 box27823_12_gram38
private theorem box27823_12_gram36_checked : box27823_12_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram36_run box27823_12_gram36_left_eq box27823_12_gram36_right_eq box27823_12_gram37_checked box27823_12_gram38_checked

def box27823_12_gram34 : Tree 12 := .split 0 0x0 3 11 (-88245019178603) box27823_12_gram35 box27823_12_gram36
private theorem box27823_12_gram34_checked : box27823_12_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram34_run box27823_12_gram34_left_eq box27823_12_gram34_right_eq box27823_12_gram35_checked box27823_12_gram36_checked

private def box27823_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram33_right.bind (run row27823Orientation.signs 7 0x4031a1b8849384b143b1ba81b041))).map Grid.toRows)
private def box27823_12_gram39_run0 : Option (Grid 12) := box27823_12_gram39_run0Rows.map Grid.ofRows
private theorem box27823_12_gram39_run0_eq : (box27823_12_gram33_right.bind (run row27823Orientation.signs 7 0x4031a1b8849384b143b1ba81b041)) = box27823_12_gram39_run0 := by decide +kernel

private theorem box27823_12_gram39_run : box27823_12_gram33_right.bind (run row27823Orientation.signs 7 0x4031a1b8849384b143b1ba81b041) = box27823_12_gram39_run0 :=
  box27823_12_gram39_run0_eq

private def box27823_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram39_run0 0 0 3 11 (-88245019178603) false).map Grid.toRows)
private def box27823_12_gram39_left : Option (Grid 12) := box27823_12_gram39_leftRows.map Grid.ofRows
private theorem box27823_12_gram39_left_eq : splitChild? row27823Orientation.signs box27823_12_gram39_run0 0 0 3 11 (-88245019178603) false = box27823_12_gram39_left := by decide +kernel

private def box27823_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram39_run0 0 0 3 11 (-88245019178603) true).map Grid.toRows)
private def box27823_12_gram39_right : Option (Grid 12) := box27823_12_gram39_rightRows.map Grid.ofRows
private theorem box27823_12_gram39_right_eq : splitChild? row27823Orientation.signs box27823_12_gram39_run0 0 0 3 11 (-88245019178603) true = box27823_12_gram39_right := by decide +kernel

private def box27823_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram39_left.bind (run row27823Orientation.signs 27 0x61b363b99681a2b0a09461b3a0628091a98163b960b4a2b164a8a1848493a04140312150a18498b391b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_12_gram40_run0 : Option (Grid 12) := box27823_12_gram40_run0Rows.map Grid.ofRows
private theorem box27823_12_gram40_run0_eq : (box27823_12_gram39_left.bind (run row27823Orientation.signs 27 0x61b363b99681a2b0a09461b3a0628091a98163b960b4a2b164a8a1848493a04140312150a18498b391b3b4938493b25343b150b1b031)) = box27823_12_gram40_run0 := by decide +kernel

private theorem box27823_12_gram40_run : box27823_12_gram39_left.bind (run row27823Orientation.signs 27 0x61b363b99681a2b0a09461b3a0628091a98163b960b4a2b164a8a1848493a04140312150a18498b391b3b4938493b25343b150b1b031) = box27823_12_gram40_run0 :=
  box27823_12_gram40_run0_eq

private def box27823_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram40_run0 0 0 1 11 (97353883944318) false).map Grid.toRows)
private def box27823_12_gram40_left : Option (Grid 12) := box27823_12_gram40_leftRows.map Grid.ofRows
private theorem box27823_12_gram40_left_eq : splitChild? row27823Orientation.signs box27823_12_gram40_run0 0 0 1 11 (97353883944318) false = box27823_12_gram40_left := by decide +kernel

private def box27823_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram40_run0 0 0 1 11 (97353883944318) true).map Grid.toRows)
private def box27823_12_gram40_right : Option (Grid 12) := box27823_12_gram40_rightRows.map Grid.ofRows
private theorem box27823_12_gram40_right_eq : splitChild? row27823Orientation.signs box27823_12_gram40_run0 0 0 1 11 (97353883944318) true = box27823_12_gram40_right := by decide +kernel

private def box27823_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram40_left.bind (run row27823Orientation.signs 23 0xa094a9b39083a062a352a5b160b1a2b03250ba2061a8a094a18481b380b3b2539053a062a3b153b160b150b1b031))).map Grid.toRows)
private def box27823_12_gram41_run0 : Option (Grid 12) := box27823_12_gram41_run0Rows.map Grid.ofRows
private theorem box27823_12_gram41_run0_eq : (box27823_12_gram40_left.bind (run row27823Orientation.signs 23 0xa094a9b39083a062a352a5b160b1a2b03250ba2061a8a094a18481b380b3b2539053a062a3b153b160b150b1b031)) = box27823_12_gram41_run0 := by decide +kernel

private theorem box27823_12_gram41_run : box27823_12_gram40_left.bind (run row27823Orientation.signs 23 0xa094a9b39083a062a352a5b160b1a2b03250ba2061a8a094a18481b380b3b2539053a062a3b153b160b150b1b031) = box27823_12_gram41_run0 :=
  box27823_12_gram41_run0_eq

def box27823_12_gram41 : Tree 12 := .close 23 0xa094a9b39083a062a352a5b160b1a2b03250ba2061a8a094a18481b380b3b2539053a062a3b153b160b150b1b031
private theorem box27823_12_gram41_checked : box27823_12_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram41_run (by decide +kernel)

private def box27823_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram40_right.bind (run row27823Orientation.signs 21 0x10b8b0a480a4a0949083a062a9814031a2b060b4a094a184b493849360b284b143b140b1ba81b041b031))).map Grid.toRows)
private def box27823_12_gram42_run0 : Option (Grid 12) := box27823_12_gram42_run0Rows.map Grid.ofRows
private theorem box27823_12_gram42_run0_eq : (box27823_12_gram40_right.bind (run row27823Orientation.signs 21 0x10b8b0a480a4a0949083a062a9814031a2b060b4a094a184b493849360b284b143b140b1ba81b041b031)) = box27823_12_gram42_run0 := by decide +kernel

private theorem box27823_12_gram42_run : box27823_12_gram40_right.bind (run row27823Orientation.signs 21 0x10b8b0a480a4a0949083a062a9814031a2b060b4a094a184b493849360b284b143b140b1ba81b041b031) = box27823_12_gram42_run0 :=
  box27823_12_gram42_run0_eq

def box27823_12_gram42 : Tree 12 := .close 21 0x10b8b0a480a4a0949083a062a9814031a2b060b4a094a184b493849360b284b143b140b1ba81b041b031
private theorem box27823_12_gram42_checked : box27823_12_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram42_run (by decide +kernel)

def box27823_12_gram40 : Tree 12 := .split 27 0x61b363b99681a2b0a09461b3a0628091a98163b960b4a2b164a8a1848493a04140312150a18498b391b3b4938493b25343b150b1b031 1 11 (97353883944318) box27823_12_gram41 box27823_12_gram42
private theorem box27823_12_gram40_checked : box27823_12_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram40_run box27823_12_gram40_left_eq box27823_12_gram40_right_eq box27823_12_gram41_checked box27823_12_gram42_checked

private def box27823_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram39_right.bind (run row27823Orientation.signs 23 0xa2b0a062a2b0a062a094a981a1848493905360b1ba81a281a04121b061b8a18498b391b381b3b25353b150b1b031))).map Grid.toRows)
private def box27823_12_gram43_run0 : Option (Grid 12) := box27823_12_gram43_run0Rows.map Grid.ofRows
private theorem box27823_12_gram43_run0_eq : (box27823_12_gram39_right.bind (run row27823Orientation.signs 23 0xa2b0a062a2b0a062a094a981a1848493905360b1ba81a281a04121b061b8a18498b391b381b3b25353b150b1b031)) = box27823_12_gram43_run0 := by decide +kernel

private theorem box27823_12_gram43_run : box27823_12_gram39_right.bind (run row27823Orientation.signs 23 0xa2b0a062a2b0a062a094a981a1848493905360b1ba81a281a04121b061b8a18498b391b381b3b25353b150b1b031) = box27823_12_gram43_run0 :=
  box27823_12_gram43_run0_eq

private def box27823_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram43_run0 0 0 1 11 (97353883944318) false).map Grid.toRows)
private def box27823_12_gram43_left : Option (Grid 12) := box27823_12_gram43_leftRows.map Grid.ofRows
private theorem box27823_12_gram43_left_eq : splitChild? row27823Orientation.signs box27823_12_gram43_run0 0 0 1 11 (97353883944318) false = box27823_12_gram43_left := by decide +kernel

private def box27823_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram43_run0 0 0 1 11 (97353883944318) true).map Grid.toRows)
private def box27823_12_gram43_right : Option (Grid 12) := box27823_12_gram43_rightRows.map Grid.ofRows
private theorem box27823_12_gram43_right_eq : splitChild? row27823Orientation.signs box27823_12_gram43_run0 0 0 1 11 (97353883944318) true = box27823_12_gram43_right := by decide +kernel

private def box27823_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram43_left.bind (run row27823Orientation.signs 29 0xa81080a4a194a09484939053a06243b160b14391a981a2b0a1b061b0b4a084a0a094a18495b391b381b380b39053a06253b180b160b150b1b031))).map Grid.toRows)
private def box27823_12_gram44_run0 : Option (Grid 12) := box27823_12_gram44_run0Rows.map Grid.ofRows
private theorem box27823_12_gram44_run0_eq : (box27823_12_gram43_left.bind (run row27823Orientation.signs 29 0xa81080a4a194a09484939053a06243b160b14391a981a2b0a1b061b0b4a084a0a094a18495b391b381b380b39053a06253b180b160b150b1b031)) = box27823_12_gram44_run0 := by decide +kernel

private theorem box27823_12_gram44_run : box27823_12_gram43_left.bind (run row27823Orientation.signs 29 0xa81080a4a194a09484939053a06243b160b14391a981a2b0a1b061b0b4a084a0a094a18495b391b381b380b39053a06253b180b160b150b1b031) = box27823_12_gram44_run0 :=
  box27823_12_gram44_run0_eq

def box27823_12_gram44 : Tree 12 := .close 29 0xa81080a4a194a09484939053a06243b160b14391a981a2b0a1b061b0b4a084a0a094a18495b391b381b380b39053a06253b180b160b150b1b031
private theorem box27823_12_gram44_checked : box27823_12_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram44_run (by decide +kernel)

private def box27823_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram43_right.bind (run row27823Orientation.signs 30 0xba20b21021a771b5b0a4a094a06260b1ba81a981b7814031a2b061b871b5a094a18491b381b3b4938493b253905384b153b143b150b1ba81b781b031))).map Grid.toRows)
private def box27823_12_gram45_run0 : Option (Grid 12) := box27823_12_gram45_run0Rows.map Grid.ofRows
private theorem box27823_12_gram45_run0_eq : (box27823_12_gram43_right.bind (run row27823Orientation.signs 30 0xba20b21021a771b5b0a4a094a06260b1ba81a981b7814031a2b061b871b5a094a18491b381b3b4938493b253905384b153b143b150b1ba81b781b031)) = box27823_12_gram45_run0 := by decide +kernel

private theorem box27823_12_gram45_run : box27823_12_gram43_right.bind (run row27823Orientation.signs 30 0xba20b21021a771b5b0a4a094a06260b1ba81a981b7814031a2b061b871b5a094a18491b381b3b4938493b253905384b153b143b150b1ba81b781b031) = box27823_12_gram45_run0 :=
  box27823_12_gram45_run0_eq

def box27823_12_gram45 : Tree 12 := .close 30 0xba20b21021a771b5b0a4a094a06260b1ba81a981b7814031a2b061b871b5a094a18491b381b3b4938493b253905384b153b143b150b1ba81b781b031
private theorem box27823_12_gram45_checked : box27823_12_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram45_run (by decide +kernel)

def box27823_12_gram43 : Tree 12 := .split 23 0xa2b0a062a2b0a062a094a981a1848493905360b1ba81a281a04121b061b8a18498b391b381b3b25353b150b1b031 1 11 (97353883944318) box27823_12_gram44 box27823_12_gram45
private theorem box27823_12_gram43_checked : box27823_12_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram43_run box27823_12_gram43_left_eq box27823_12_gram43_right_eq box27823_12_gram44_checked box27823_12_gram45_checked

def box27823_12_gram39 : Tree 12 := .split 7 0x4031a1b8849384b143b1ba81b041 3 11 (-88245019178603) box27823_12_gram40 box27823_12_gram43
private theorem box27823_12_gram39_checked : box27823_12_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram39_run box27823_12_gram39_left_eq box27823_12_gram39_right_eq box27823_12_gram40_checked box27823_12_gram43_checked

def box27823_12_gram33 : Tree 12 := .split 1 0x98b3 1 11 (89435962082788) box27823_12_gram34 box27823_12_gram39
private theorem box27823_12_gram33_checked : box27823_12_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram33_run box27823_12_gram33_left_eq box27823_12_gram33_right_eq box27823_12_gram34_checked box27823_12_gram39_checked

private def box27823_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram32_right.bind (run row27823Orientation.signs 2 0x859398b3))).map Grid.toRows)
private def box27823_12_gram46_run0 : Option (Grid 12) := box27823_12_gram46_run0Rows.map Grid.ofRows
private theorem box27823_12_gram46_run0_eq : (box27823_12_gram32_right.bind (run row27823Orientation.signs 2 0x859398b3)) = box27823_12_gram46_run0 := by decide +kernel

private theorem box27823_12_gram46_run : box27823_12_gram32_right.bind (run row27823Orientation.signs 2 0x859398b3) = box27823_12_gram46_run0 :=
  box27823_12_gram46_run0_eq

private def box27823_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram46_run0 0 0 1 11 (89435962082788) false).map Grid.toRows)
private def box27823_12_gram46_left : Option (Grid 12) := box27823_12_gram46_leftRows.map Grid.ofRows
private theorem box27823_12_gram46_left_eq : splitChild? row27823Orientation.signs box27823_12_gram46_run0 0 0 1 11 (89435962082788) false = box27823_12_gram46_left := by decide +kernel

private def box27823_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram46_run0 0 0 1 11 (89435962082788) true).map Grid.toRows)
private def box27823_12_gram46_right : Option (Grid 12) := box27823_12_gram46_rightRows.map Grid.ofRows
private theorem box27823_12_gram46_right_eq : splitChild? row27823Orientation.signs box27823_12_gram46_run0 0 0 1 11 (89435962082788) true = box27823_12_gram46_right := by decide +kernel

private theorem box27823_12_gram47_run : box27823_12_gram46_left.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram46_left :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram46_left

private def box27823_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram46_left 0 0 3 11 (-70628774123133) false).map Grid.toRows)
private def box27823_12_gram47_left : Option (Grid 12) := box27823_12_gram47_leftRows.map Grid.ofRows
private theorem box27823_12_gram47_left_eq : splitChild? row27823Orientation.signs box27823_12_gram46_left 0 0 3 11 (-70628774123133) false = box27823_12_gram47_left := by decide +kernel

private def box27823_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram46_left 0 0 3 11 (-70628774123133) true).map Grid.toRows)
private def box27823_12_gram47_right : Option (Grid 12) := box27823_12_gram47_rightRows.map Grid.ofRows
private theorem box27823_12_gram47_right_eq : splitChild? row27823Orientation.signs box27823_12_gram46_left 0 0 3 11 (-70628774123133) true = box27823_12_gram47_right := by decide +kernel

private def box27823_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram47_left.bind (run row27823Orientation.signs 32 0xa094a9b3a062a352a5b1a3b132b160b1b2a1ba81a981a281b261ba2161b021b0321061a8a184849082b1b251403121b061b8819343918091b251903198b391b380b353b1b031))).map Grid.toRows)
private def box27823_12_gram48_run0 : Option (Grid 12) := box27823_12_gram48_run0Rows.map Grid.ofRows
private theorem box27823_12_gram48_run0_eq : (box27823_12_gram47_left.bind (run row27823Orientation.signs 32 0xa094a9b3a062a352a5b1a3b132b160b1b2a1ba81a981a281b261ba2161b021b0321061a8a184849082b1b251403121b061b8819343918091b251903198b391b380b353b1b031)) = box27823_12_gram48_run0 := by decide +kernel

private def box27823_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram48_run0.bind (run row27823Orientation.signs 3 0xa094a9b3a062))).map Grid.toRows)
private def box27823_12_gram48_run32 : Option (Grid 12) := box27823_12_gram48_run32Rows.map Grid.ofRows
private theorem box27823_12_gram48_run32_eq : (box27823_12_gram48_run0.bind (run row27823Orientation.signs 3 0xa094a9b3a062)) = box27823_12_gram48_run32 := by decide +kernel

private theorem box27823_12_gram48_run : box27823_12_gram47_left.bind (run row27823Orientation.signs 35 0xa094a9b3a062a352a5b1a3b132b160b1b2a1ba81a981a281b261ba2161b021b0321061a8a184849082b1b251403121b061b8819343918091b251903198b391b380b353b1b031) = box27823_12_gram48_run32 :=
  run_from_eq row27823Orientation.signs 32 3 0xa094a9b3a062a352a5b1a3b132b160b1b2a1ba81a981a281b261ba2161b021b0321061a8a184849082b1b251403121b061b8819343918091b251903198b391b380b353b1b031 box27823_12_gram48_run0_eq (box27823_12_gram48_run32_eq)

def box27823_12_gram48 : Tree 12 := .close 35 0xa094a9b3a062a352a5b1a3b132b160b1b2a1ba81a981a281b261ba2161b021b0321061a8a184849082b1b251403121b061b8819343918091b251903198b391b380b353b1b031
private theorem box27823_12_gram48_checked : box27823_12_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram48_run (by decide +kernel)

private def box27823_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram47_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_12_gram49_run0 : Option (Grid 12) := box27823_12_gram49_run0Rows.map Grid.ofRows
private theorem box27823_12_gram49_run0_eq : (box27823_12_gram47_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_12_gram49_run0 := by decide +kernel

private theorem box27823_12_gram49_run : box27823_12_gram47_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_12_gram49_run0 :=
  box27823_12_gram49_run0_eq

def box27823_12_gram49 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_12_gram49_checked : box27823_12_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram49_run (by decide +kernel)

def box27823_12_gram47 : Tree 12 := .split 0 0x0 3 11 (-70628774123133) box27823_12_gram48 box27823_12_gram49
private theorem box27823_12_gram47_checked : box27823_12_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram47_run box27823_12_gram47_left_eq box27823_12_gram47_right_eq box27823_12_gram48_checked box27823_12_gram49_checked

private def box27823_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram46_right.bind (run row27823Orientation.signs 2 0xb781a1b8))).map Grid.toRows)
private def box27823_12_gram50_run0 : Option (Grid 12) := box27823_12_gram50_run0Rows.map Grid.ofRows
private theorem box27823_12_gram50_run0_eq : (box27823_12_gram46_right.bind (run row27823Orientation.signs 2 0xb781a1b8)) = box27823_12_gram50_run0 := by decide +kernel

private theorem box27823_12_gram50_run : box27823_12_gram46_right.bind (run row27823Orientation.signs 2 0xb781a1b8) = box27823_12_gram50_run0 :=
  box27823_12_gram50_run0_eq

private def box27823_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram50_run0 0 0 3 11 (-70628774123133) false).map Grid.toRows)
private def box27823_12_gram50_left : Option (Grid 12) := box27823_12_gram50_leftRows.map Grid.ofRows
private theorem box27823_12_gram50_left_eq : splitChild? row27823Orientation.signs box27823_12_gram50_run0 0 0 3 11 (-70628774123133) false = box27823_12_gram50_left := by decide +kernel

private def box27823_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram50_run0 0 0 3 11 (-70628774123133) true).map Grid.toRows)
private def box27823_12_gram50_right : Option (Grid 12) := box27823_12_gram50_rightRows.map Grid.ofRows
private theorem box27823_12_gram50_right_eq : splitChild? row27823Orientation.signs box27823_12_gram50_run0 0 0 3 11 (-70628774123133) true = box27823_12_gram50_right := by decide +kernel

private def box27823_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram50_left.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b061b0a180a094a0624031a2b0a094a06260b18091ba81a981a281903161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031))).map Grid.toRows)
private def box27823_12_gram51_run0 : Option (Grid 12) := box27823_12_gram51_run0Rows.map Grid.ofRows
private theorem box27823_12_gram51_run0_eq : (box27823_12_gram50_left.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b061b0a180a094a0624031a2b0a094a06260b18091ba81a981a281903161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031)) = box27823_12_gram51_run0 := by decide +kernel

private def box27823_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram51_run0.bind (run row27823Orientation.signs 5 0xa094a06260b1ba81a981))).map Grid.toRows)
private def box27823_12_gram51_run32 : Option (Grid 12) := box27823_12_gram51_run32Rows.map Grid.ofRows
private theorem box27823_12_gram51_run32_eq : (box27823_12_gram51_run0.bind (run row27823Orientation.signs 5 0xa094a06260b1ba81a981)) = box27823_12_gram51_run32 := by decide +kernel

private theorem box27823_12_gram51_run : box27823_12_gram50_left.bind (run row27823Orientation.signs 37 0xa094a06260b1ba81a981a2b061b0a180a094a0624031a2b0a094a06260b18091ba81a981a281903161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031) = box27823_12_gram51_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0xa094a06260b1ba81a981a2b061b0a180a094a0624031a2b0a094a06260b18091ba81a981a281903161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 box27823_12_gram51_run0_eq (box27823_12_gram51_run32_eq)

private def box27823_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram51_run32 0 0 1 11 (97353883944318) false).map Grid.toRows)
private def box27823_12_gram51_left : Option (Grid 12) := box27823_12_gram51_leftRows.map Grid.ofRows
private theorem box27823_12_gram51_left_eq : splitChild? row27823Orientation.signs box27823_12_gram51_run32 0 0 1 11 (97353883944318) false = box27823_12_gram51_left := by decide +kernel

private def box27823_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram51_run32 0 0 1 11 (97353883944318) true).map Grid.toRows)
private def box27823_12_gram51_right : Option (Grid 12) := box27823_12_gram51_rightRows.map Grid.ofRows
private theorem box27823_12_gram51_right_eq : splitChild? row27823Orientation.signs box27823_12_gram51_run32 0 0 1 11 (97353883944318) true = box27823_12_gram51_right := by decide +kernel

private def box27823_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram51_left.bind (run row27823Orientation.signs 14 0xa81080a4a094a184a06260b18491a981a2b084a091b381b380b3b031))).map Grid.toRows)
private def box27823_12_gram52_run0 : Option (Grid 12) := box27823_12_gram52_run0Rows.map Grid.ofRows
private theorem box27823_12_gram52_run0_eq : (box27823_12_gram51_left.bind (run row27823Orientation.signs 14 0xa81080a4a094a184a06260b18491a981a2b084a091b381b380b3b031)) = box27823_12_gram52_run0 := by decide +kernel

private theorem box27823_12_gram52_run : box27823_12_gram51_left.bind (run row27823Orientation.signs 14 0xa81080a4a094a184a06260b18491a981a2b084a091b381b380b3b031) = box27823_12_gram52_run0 :=
  box27823_12_gram52_run0_eq

def box27823_12_gram52 : Tree 12 := .close 14 0xa81080a4a094a184a06260b18491a981a2b084a091b381b380b3b031
private theorem box27823_12_gram52_checked : box27823_12_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram52_run (by decide +kernel)

private def box27823_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram51_right.bind (run row27823Orientation.signs 26 0xa094a072a9814031a2b0a1b0ba407095a094a18495b391b381b384939053a06253b143b160b150b1ba81a981b481b031a2b0a180))).map Grid.toRows)
private def box27823_12_gram53_run0 : Option (Grid 12) := box27823_12_gram53_run0Rows.map Grid.ofRows
private theorem box27823_12_gram53_run0_eq : (box27823_12_gram51_right.bind (run row27823Orientation.signs 26 0xa094a072a9814031a2b0a1b0ba407095a094a18495b391b381b384939053a06253b143b160b150b1ba81a981b481b031a2b0a180)) = box27823_12_gram53_run0 := by decide +kernel

private theorem box27823_12_gram53_run : box27823_12_gram51_right.bind (run row27823Orientation.signs 26 0xa094a072a9814031a2b0a1b0ba407095a094a18495b391b381b384939053a06253b143b160b150b1ba81a981b481b031a2b0a180) = box27823_12_gram53_run0 :=
  box27823_12_gram53_run0_eq

def box27823_12_gram53 : Tree 12 := .close 26 0xa094a072a9814031a2b0a1b0ba407095a094a18495b391b381b384939053a06253b143b160b150b1ba81a981b481b031a2b0a180
private theorem box27823_12_gram53_checked : box27823_12_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram53_run (by decide +kernel)

def box27823_12_gram51 : Tree 12 := .split 37 0xa094a06260b1ba81a981a2b061b0a180a094a0624031a2b0a094a06260b18091ba81a981a281903161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 1 11 (97353883944318) box27823_12_gram52 box27823_12_gram53
private theorem box27823_12_gram51_checked : box27823_12_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram51_run box27823_12_gram51_left_eq box27823_12_gram51_right_eq box27823_12_gram52_checked box27823_12_gram53_checked

private def box27823_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram50_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_12_gram54_run0 : Option (Grid 12) := box27823_12_gram54_run0Rows.map Grid.ofRows
private theorem box27823_12_gram54_run0_eq : (box27823_12_gram50_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_12_gram54_run0 := by decide +kernel

private theorem box27823_12_gram54_run : box27823_12_gram50_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_12_gram54_run0 :=
  box27823_12_gram54_run0_eq

def box27823_12_gram54 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_12_gram54_checked : box27823_12_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram54_run (by decide +kernel)

def box27823_12_gram50 : Tree 12 := .split 2 0xb781a1b8 3 11 (-70628774123133) box27823_12_gram51 box27823_12_gram54
private theorem box27823_12_gram50_checked : box27823_12_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram50_run box27823_12_gram50_left_eq box27823_12_gram50_right_eq box27823_12_gram51_checked box27823_12_gram54_checked

def box27823_12_gram46 : Tree 12 := .split 2 0x859398b3 1 11 (89435962082788) box27823_12_gram47 box27823_12_gram50
private theorem box27823_12_gram46_checked : box27823_12_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram46_run box27823_12_gram46_left_eq box27823_12_gram46_right_eq box27823_12_gram47_checked box27823_12_gram50_checked

def box27823_12_gram32 : Tree 12 := .split 2 0xa1b8b041 3 11 (-79436896650868) box27823_12_gram33 box27823_12_gram46
private theorem box27823_12_gram32_checked : box27823_12_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram32_run box27823_12_gram32_left_eq box27823_12_gram32_right_eq box27823_12_gram33_checked box27823_12_gram46_checked

def box27823_12_gram24 : Tree 12 := .split 0 0x0 1 11 (73600118359728) box27823_12_gram25 box27823_12_gram32
private theorem box27823_12_gram24_checked : box27823_12_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram24_run box27823_12_gram24_left_eq box27823_12_gram24_right_eq box27823_12_gram25_checked box27823_12_gram32_checked

private def box27823_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram23_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_12_gram55_run0 : Option (Grid 12) := box27823_12_gram55_run0Rows.map Grid.ofRows
private theorem box27823_12_gram55_run0_eq : (box27823_12_gram23_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_12_gram55_run0 := by decide +kernel

private theorem box27823_12_gram55_run : box27823_12_gram23_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_12_gram55_run0 :=
  box27823_12_gram55_run0_eq

def box27823_12_gram55 : Tree 12 := .close 1 0x98b3
private theorem box27823_12_gram55_checked : box27823_12_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram55_run (by decide +kernel)

def box27823_12_gram23 : Tree 12 := .split 0 0x0 3 11 (-61820651595398) box27823_12_gram24 box27823_12_gram55
private theorem box27823_12_gram23_checked : box27823_12_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram23_run box27823_12_gram23_left_eq box27823_12_gram23_right_eq box27823_12_gram24_checked box27823_12_gram55_checked

private def box27823_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_12_gram56_run0 : Option (Grid 12) := box27823_12_gram56_run0Rows.map Grid.ofRows
private theorem box27823_12_gram56_run0_eq : (box27823_12_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041)) = box27823_12_gram56_run0 := by decide +kernel

private theorem box27823_12_gram56_run : box27823_12_gram22_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041) = box27823_12_gram56_run0 :=
  box27823_12_gram56_run0_eq

private def box27823_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram56_run0 0 0 3 11 (-61820651595398) false).map Grid.toRows)
private def box27823_12_gram56_left : Option (Grid 12) := box27823_12_gram56_leftRows.map Grid.ofRows
private theorem box27823_12_gram56_left_eq : splitChild? row27823Orientation.signs box27823_12_gram56_run0 0 0 3 11 (-61820651595398) false = box27823_12_gram56_left := by decide +kernel

private def box27823_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram56_run0 0 0 3 11 (-61820651595398) true).map Grid.toRows)
private def box27823_12_gram56_right : Option (Grid 12) := box27823_12_gram56_rightRows.map Grid.ofRows
private theorem box27823_12_gram56_right_eq : splitChild? row27823Orientation.signs box27823_12_gram56_run0 0 0 3 11 (-61820651595398) true = box27823_12_gram56_right := by decide +kernel

private def box27823_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram56_left.bind (run row27823Orientation.signs 3 0x73b898b3b253))).map Grid.toRows)
private def box27823_12_gram57_run0 : Option (Grid 12) := box27823_12_gram57_run0Rows.map Grid.ofRows
private theorem box27823_12_gram57_run0_eq : (box27823_12_gram56_left.bind (run row27823Orientation.signs 3 0x73b898b3b253)) = box27823_12_gram57_run0 := by decide +kernel

private theorem box27823_12_gram57_run : box27823_12_gram56_left.bind (run row27823Orientation.signs 3 0x73b898b3b253) = box27823_12_gram57_run0 :=
  box27823_12_gram57_run0_eq

private def box27823_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram57_run0 0 0 1 11 (130702467733590) false).map Grid.toRows)
private def box27823_12_gram57_left : Option (Grid 12) := box27823_12_gram57_leftRows.map Grid.ofRows
private theorem box27823_12_gram57_left_eq : splitChild? row27823Orientation.signs box27823_12_gram57_run0 0 0 1 11 (130702467733590) false = box27823_12_gram57_left := by decide +kernel

private def box27823_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram57_run0 0 0 1 11 (130702467733590) true).map Grid.toRows)
private def box27823_12_gram57_right : Option (Grid 12) := box27823_12_gram57_rightRows.map Grid.ofRows
private theorem box27823_12_gram57_right_eq : splitChild? row27823Orientation.signs box27823_12_gram57_run0 0 0 1 11 (130702467733590) true = box27823_12_gram57_right := by decide +kernel

private def box27823_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram57_left.bind (run row27823Orientation.signs 10 0x92533210a0412150a184849343b160b150b1b031))).map Grid.toRows)
private def box27823_12_gram58_run0 : Option (Grid 12) := box27823_12_gram58_run0Rows.map Grid.ofRows
private theorem box27823_12_gram58_run0_eq : (box27823_12_gram57_left.bind (run row27823Orientation.signs 10 0x92533210a0412150a184849343b160b150b1b031)) = box27823_12_gram58_run0 := by decide +kernel

private theorem box27823_12_gram58_run : box27823_12_gram57_left.bind (run row27823Orientation.signs 10 0x92533210a0412150a184849343b160b150b1b031) = box27823_12_gram58_run0 :=
  box27823_12_gram58_run0_eq

private def box27823_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram58_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27823_12_gram58_left : Option (Grid 12) := box27823_12_gram58_leftRows.map Grid.ofRows
private theorem box27823_12_gram58_left_eq : splitChild? row27823Orientation.signs box27823_12_gram58_run0 0 0 3 11 (-79436896650868) false = box27823_12_gram58_left := by decide +kernel

private def box27823_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram58_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27823_12_gram58_right : Option (Grid 12) := box27823_12_gram58_rightRows.map Grid.ofRows
private theorem box27823_12_gram58_right_eq : splitChild? row27823Orientation.signs box27823_12_gram58_run0 0 0 3 11 (-79436896650868) true = box27823_12_gram58_right := by decide +kernel

private def box27823_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram58_left.bind (run row27823Orientation.signs 32 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a39083a3728091a2b09140321021a742a6a2b39083a06280919681a281403121b09250325073b864a8a3b4a0b4a18498b391b380b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_12_gram59_run0 : Option (Grid 12) := box27823_12_gram59_run0Rows.map Grid.ofRows
private theorem box27823_12_gram59_run0_eq : (box27823_12_gram58_left.bind (run row27823Orientation.signs 32 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a39083a3728091a2b09140321021a742a6a2b39083a06280919681a281403121b09250325073b864a8a3b4a0b4a18498b391b380b3b4938493b25343b150b1b031)) = box27823_12_gram59_run0 := by decide +kernel

private def box27823_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram59_run0.bind (run row27823Orientation.signs 18 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a3))).map Grid.toRows)
private def box27823_12_gram59_run32 : Option (Grid 12) := box27823_12_gram59_run32Rows.map Grid.ofRows
private theorem box27823_12_gram59_run32_eq : (box27823_12_gram59_run0.bind (run row27823Orientation.signs 18 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a3)) = box27823_12_gram59_run32 := by decide +kernel

private theorem box27823_12_gram59_run : box27823_12_gram58_left.bind (run row27823Orientation.signs 50 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a39083a3728091a2b09140321021a742a6a2b39083a06280919681a281403121b09250325073b864a8a3b4a0b4a18498b391b380b3b4938493b25343b150b1b031) = box27823_12_gram59_run32 :=
  run_from_eq row27823Orientation.signs 32 18 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a39083a3728091a2b09140321021a742a6a2b39083a06280919681a281403121b09250325073b864a8a3b4a0b4a18498b391b380b3b4938493b25343b150b1b031 box27823_12_gram59_run0_eq (box27823_12_gram59_run32_eq)

def box27823_12_gram59 : Tree 12 := .close 50 0x32b992b6b2a4423121909210321042ba92b6b2a3a37221909210321021a792b6a2b3b2a39083a3728091a2b09140321021a742a6a2b39083a06280919681a281403121b09250325073b864a8a3b4a0b4a18498b391b380b3b4938493b25343b150b1b031
private theorem box27823_12_gram59_checked : box27823_12_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram59_run (by decide +kernel)

private def box27823_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram58_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3))).map Grid.toRows)
private def box27823_12_gram60_run0 : Option (Grid 12) := box27823_12_gram60_run0Rows.map Grid.ofRows
private theorem box27823_12_gram60_run0_eq : (box27823_12_gram58_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3)) = box27823_12_gram60_run0 := by decide +kernel

private theorem box27823_12_gram60_run : box27823_12_gram58_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3) = box27823_12_gram60_run0 :=
  box27823_12_gram60_run0_eq

private def box27823_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram60_run0 0 0 1 11 (117987136769719) false).map Grid.toRows)
private def box27823_12_gram60_left : Option (Grid 12) := box27823_12_gram60_leftRows.map Grid.ofRows
private theorem box27823_12_gram60_left_eq : splitChild? row27823Orientation.signs box27823_12_gram60_run0 0 0 1 11 (117987136769719) false = box27823_12_gram60_left := by decide +kernel

private def box27823_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram60_run0 0 0 1 11 (117987136769719) true).map Grid.toRows)
private def box27823_12_gram60_right : Option (Grid 12) := box27823_12_gram60_rightRows.map Grid.ofRows
private theorem box27823_12_gram60_right_eq : splitChild? row27823Orientation.signs box27823_12_gram60_run0 0 0 1 11 (117987136769719) true = box27823_12_gram60_right := by decide +kernel

private def box27823_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram60_left.bind (run row27823Orientation.signs 32 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6b2a3a3b2219092b6a2b3b2a3a3b2a372a2b39253b210321021a7a5b3a2b39140321021a7a2b3403121b03250a3b4a1848493b25376b153b143b150b1b481b031))).map Grid.toRows)
private def box27823_12_gram61_run0 : Option (Grid 12) := box27823_12_gram61_run0Rows.map Grid.ofRows
private theorem box27823_12_gram61_run0_eq : (box27823_12_gram60_left.bind (run row27823Orientation.signs 32 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6b2a3a3b2219092b6a2b3b2a3a3b2a372a2b39253b210321021a7a5b3a2b39140321021a7a2b3403121b03250a3b4a1848493b25376b153b143b150b1b481b031)) = box27823_12_gram61_run0 := by decide +kernel

private def box27823_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram61_run0.bind (run row27823Orientation.signs 32 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6))).map Grid.toRows)
private def box27823_12_gram61_run32 : Option (Grid 12) := box27823_12_gram61_run32Rows.map Grid.ofRows
private theorem box27823_12_gram61_run32_eq : (box27823_12_gram61_run0.bind (run row27823Orientation.signs 32 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6)) = box27823_12_gram61_run32 := by decide +kernel

private def box27823_12_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram61_run32.bind (run row27823Orientation.signs 8 0xa652a5326532321052b621b661b5b2a3))).map Grid.toRows)
private def box27823_12_gram61_run64 : Option (Grid 12) := box27823_12_gram61_run64Rows.map Grid.ofRows
private theorem box27823_12_gram61_run64_eq : (box27823_12_gram61_run32.bind (run row27823Orientation.signs 8 0xa652a5326532321052b621b661b5b2a3)) = box27823_12_gram61_run64 := by decide +kernel

private theorem box27823_12_gram61_run : box27823_12_gram60_left.bind (run row27823Orientation.signs 72 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6b2a3a3b2219092b6a2b3b2a3a3b2a372a2b39253b210321021a7a5b3a2b39140321021a7a2b3403121b03250a3b4a1848493b25376b153b143b150b1b481b031) = box27823_12_gram61_run64 :=
  run_from_eq row27823Orientation.signs 32 40 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6b2a3a3b2219092b6a2b3b2a3a3b2a372a2b39253b210321021a7a5b3a2b39140321021a7a2b3403121b03250a3b4a1848493b25376b153b143b150b1b481b031 box27823_12_gram61_run0_eq (run_from_eq row27823Orientation.signs 32 8 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6 box27823_12_gram61_run32_eq (box27823_12_gram61_run64_eq))

def box27823_12_gram61 : Tree 12 := .close 72 0xa652a5326532321052b621b661b5b2a3a253a562a36265322190321063a892b652b6b2a3a36265322190321063a852a792b6b2a3a362a5322190321052a792b6a2b3b2a3a3b26372a5322190321092b6b2a3a3b2219092b6a2b3b2a3a3b2a372a2b39253b210321021a7a5b3a2b39140321021a7a2b3403121b03250a3b4a1848493b25376b153b143b150b1b481b031
private theorem box27823_12_gram61_checked : box27823_12_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram61_run (by decide +kernel)

private def box27823_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram60_right.bind (run row27823Orientation.signs 24 0x80a4a06260b18091a2714031a2b021b071b5a0b4a18491b361b380b38493a06284b143b160b1ba81b781b481b041b031))).map Grid.toRows)
private def box27823_12_gram62_run0 : Option (Grid 12) := box27823_12_gram62_run0Rows.map Grid.ofRows
private theorem box27823_12_gram62_run0_eq : (box27823_12_gram60_right.bind (run row27823Orientation.signs 24 0x80a4a06260b18091a2714031a2b021b071b5a0b4a18491b361b380b38493a06284b143b160b1ba81b781b481b041b031)) = box27823_12_gram62_run0 := by decide +kernel

private theorem box27823_12_gram62_run : box27823_12_gram60_right.bind (run row27823Orientation.signs 24 0x80a4a06260b18091a2714031a2b021b071b5a0b4a18491b361b380b38493a06284b143b160b1ba81b781b481b041b031) = box27823_12_gram62_run0 :=
  box27823_12_gram62_run0_eq

def box27823_12_gram62 : Tree 12 := .close 24 0x80a4a06260b18091a2714031a2b021b071b5a0b4a18491b361b380b38493a06284b143b160b1ba81b781b481b041b031
private theorem box27823_12_gram62_checked : box27823_12_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram62_run (by decide +kernel)

def box27823_12_gram60 : Tree 12 := .split 6 0x9681a28163b898b382b391b3 1 11 (117987136769719) box27823_12_gram61 box27823_12_gram62
private theorem box27823_12_gram60_checked : box27823_12_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram60_run box27823_12_gram60_left_eq box27823_12_gram60_right_eq box27823_12_gram61_checked box27823_12_gram62_checked

def box27823_12_gram58 : Tree 12 := .split 10 0x92533210a0412150a184849343b160b150b1b031 3 11 (-79436896650868) box27823_12_gram59 box27823_12_gram60
private theorem box27823_12_gram58_checked : box27823_12_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram58_run box27823_12_gram58_left_eq box27823_12_gram58_right_eq box27823_12_gram59_checked box27823_12_gram60_checked

private def box27823_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram57_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_12_gram63_run0 : Option (Grid 12) := box27823_12_gram63_run0Rows.map Grid.ofRows
private theorem box27823_12_gram63_run0_eq : (box27823_12_gram57_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_12_gram63_run0 := by decide +kernel

private theorem box27823_12_gram63_run : box27823_12_gram57_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_12_gram63_run0 :=
  box27823_12_gram63_run0_eq

def box27823_12_gram63 : Tree 12 := .close 1 0x43b1
private theorem box27823_12_gram63_checked : box27823_12_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram63_run (by decide +kernel)

def box27823_12_gram57 : Tree 12 := .split 3 0x73b898b3b253 1 11 (130702467733590) box27823_12_gram58 box27823_12_gram63
private theorem box27823_12_gram57_checked : box27823_12_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram57_run box27823_12_gram57_left_eq box27823_12_gram57_right_eq box27823_12_gram58_checked box27823_12_gram63_checked

private def box27823_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram56_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_12_gram64_run0 : Option (Grid 12) := box27823_12_gram64_run0Rows.map Grid.ofRows
private theorem box27823_12_gram64_run0_eq : (box27823_12_gram56_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_12_gram64_run0 := by decide +kernel

private theorem box27823_12_gram64_run : box27823_12_gram56_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_12_gram64_run0 :=
  box27823_12_gram64_run0_eq

def box27823_12_gram64 : Tree 12 := .close 1 0x98b3
private theorem box27823_12_gram64_checked : box27823_12_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram64_run (by decide +kernel)

def box27823_12_gram56 : Tree 12 := .split 7 0xa1b861b871b584b1ba81b781b041 3 11 (-61820651595398) box27823_12_gram57 box27823_12_gram64
private theorem box27823_12_gram56_checked : box27823_12_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram56_run box27823_12_gram56_left_eq box27823_12_gram56_right_eq box27823_12_gram57_checked box27823_12_gram64_checked

def box27823_12_gram22 : Tree 12 := .split 1 0xa3b8 1 11 (105271805805849) box27823_12_gram23 box27823_12_gram56
theorem box27823_12_gram22_checked : box27823_12_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram22_run box27823_12_gram22_left_eq box27823_12_gram22_right_eq box27823_12_gram23_checked box27823_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
