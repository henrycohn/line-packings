module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram256_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_7_gram257_run0 : Option (Grid 11) := box17503_7_gram257_run0Rows.map Grid.ofRows
private theorem box17503_7_gram257_run0_eq : (box17503_7_gram256_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_7_gram257_run0 := by decide +kernel

private theorem box17503_7_gram257_run : box17503_7_gram256_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_7_gram257_run0 :=
  box17503_7_gram257_run0_eq

private def box17503_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram257_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram257_left : Option (Grid 11) := box17503_7_gram257_leftRows.map Grid.ofRows
private theorem box17503_7_gram257_left_eq : splitChild? row17503Orientation.signs box17503_7_gram257_run0 0 0 1 8 (173097215861337) false = box17503_7_gram257_left := by decide +kernel

private def box17503_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram257_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram257_right : Option (Grid 11) := box17503_7_gram257_rightRows.map Grid.ofRows
private theorem box17503_7_gram257_right_eq : splitChild? row17503Orientation.signs box17503_7_gram257_run0 0 0 1 8 (173097215861337) true = box17503_7_gram257_right := by decide +kernel

private def box17503_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram257_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram258_run0 : Option (Grid 11) := box17503_7_gram258_run0Rows.map Grid.ofRows
private theorem box17503_7_gram258_run0_eq : (box17503_7_gram257_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram258_run0 := by decide +kernel

private theorem box17503_7_gram258_run : box17503_7_gram257_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram258_run0 :=
  box17503_7_gram258_run0_eq

private def box17503_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram258_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram258_left : Option (Grid 11) := box17503_7_gram258_leftRows.map Grid.ofRows
private theorem box17503_7_gram258_left_eq : splitChild? row17503Orientation.signs box17503_7_gram258_run0 0 0 1 10 (83614375205027) false = box17503_7_gram258_left := by decide +kernel

private def box17503_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram258_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram258_right : Option (Grid 11) := box17503_7_gram258_rightRows.map Grid.ofRows
private theorem box17503_7_gram258_right_eq : splitChild? row17503Orientation.signs box17503_7_gram258_run0 0 0 1 10 (83614375205027) true = box17503_7_gram258_right := by decide +kernel

private def box17503_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram258_left.bind (run row17503Orientation.signs 2 0x75a151a8))).map Grid.toRows)
private def box17503_7_gram259_run0 : Option (Grid 11) := box17503_7_gram259_run0Rows.map Grid.ofRows
private theorem box17503_7_gram259_run0_eq : (box17503_7_gram258_left.bind (run row17503Orientation.signs 2 0x75a151a8)) = box17503_7_gram259_run0 := by decide +kernel

private theorem box17503_7_gram259_run : box17503_7_gram258_left.bind (run row17503Orientation.signs 2 0x75a151a8) = box17503_7_gram259_run0 :=
  box17503_7_gram259_run0_eq

private def box17503_7_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram259_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram259_left : Option (Grid 11) := box17503_7_gram259_leftRows.map Grid.ofRows
private theorem box17503_7_gram259_left_eq : splitChild? row17503Orientation.signs box17503_7_gram259_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram259_left := by decide +kernel

private def box17503_7_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram259_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram259_right : Option (Grid 11) := box17503_7_gram259_rightRows.map Grid.ofRows
private theorem box17503_7_gram259_right_eq : splitChild? row17503Orientation.signs box17503_7_gram259_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram259_right := by decide +kernel

private def box17503_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram259_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1))).map Grid.toRows)
private def box17503_7_gram260_run0 : Option (Grid 11) := box17503_7_gram260_run0Rows.map Grid.ofRows
private theorem box17503_7_gram260_run0_eq : (box17503_7_gram259_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1)) = box17503_7_gram260_run0 := by decide +kernel

private theorem box17503_7_gram260_run : box17503_7_gram259_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1) = box17503_7_gram260_run0 :=
  box17503_7_gram260_run0_eq

private def box17503_7_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram260_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram260_left : Option (Grid 11) := box17503_7_gram260_leftRows.map Grid.ofRows
private theorem box17503_7_gram260_left_eq : splitChild? row17503Orientation.signs box17503_7_gram260_run0 0 0 1 8 (160817496562848) false = box17503_7_gram260_left := by decide +kernel

private def box17503_7_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram260_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram260_right : Option (Grid 11) := box17503_7_gram260_rightRows.map Grid.ofRows
private theorem box17503_7_gram260_right_eq : splitChild? row17503Orientation.signs box17503_7_gram260_run0 0 0 1 8 (160817496562848) true = box17503_7_gram260_right := by decide +kernel

private def box17503_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram260_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a051a85187918487a387a184a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram261_run0 : Option (Grid 11) := box17503_7_gram261_run0Rows.map Grid.ofRows
private theorem box17503_7_gram261_run0_eq : (box17503_7_gram260_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a051a85187918487a387a184a1a381a0818031)) = box17503_7_gram261_run0 := by decide +kernel

private def box17503_7_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram261_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a051a8))).map Grid.toRows)
private def box17503_7_gram261_run8 : Option (Grid 11) := box17503_7_gram261_run8Rows.map Grid.ofRows
private theorem box17503_7_gram261_run8_eq : (box17503_7_gram261_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a051a8)) = box17503_7_gram261_run8 := by decide +kernel

private def box17503_7_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram261_run8.bind (run row17503Orientation.signs 5 0x219821a772969276a285))).map Grid.toRows)
private def box17503_7_gram261_run16 : Option (Grid 11) := box17503_7_gram261_run16Rows.map Grid.ofRows
private theorem box17503_7_gram261_run16_eq : (box17503_7_gram261_run8.bind (run row17503Orientation.signs 5 0x219821a772969276a285)) = box17503_7_gram261_run16 := by decide +kernel

private theorem box17503_7_gram261_run : box17503_7_gram260_left.bind (run row17503Orientation.signs 21 0x219821a772969276a28597a192a172a1a251a94182a021a051a85187918487a387a184a1a381a0818031) = box17503_7_gram261_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x219821a772969276a28597a192a172a1a251a94182a021a051a85187918487a387a184a1a381a0818031 box17503_7_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a772969276a28597a192a172a1a251a94182a021a051a8 box17503_7_gram261_run8_eq (box17503_7_gram261_run16_eq))

def box17503_7_gram261 : Tree 11 := .close 21 0x219821a772969276a28597a192a172a1a251a94182a021a051a85187918487a387a184a1a381a0818031
private theorem box17503_7_gram261_checked : box17503_7_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram260_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram261_run (by decide +kernel)

private def box17503_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram260_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a285a94182a0512091a850a8a0818031))).map Grid.toRows)
private def box17503_7_gram262_run0 : Option (Grid 11) := box17503_7_gram262_run0Rows.map Grid.ofRows
private theorem box17503_7_gram262_run0_eq : (box17503_7_gram260_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a285a94182a0512091a850a8a0818031)) = box17503_7_gram262_run0 := by decide +kernel

private def box17503_7_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram262_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a25121a051a8))).map Grid.toRows)
private def box17503_7_gram262_run8 : Option (Grid 11) := box17503_7_gram262_run8Rows.map Grid.ofRows
private theorem box17503_7_gram262_run8_eq : (box17503_7_gram262_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a25121a051a8)) = box17503_7_gram262_run8 := by decide +kernel

private theorem box17503_7_gram262_run : box17503_7_gram260_right.bind (run row17503Orientation.signs 15 0x21a7729697a192a1a25121a051a8a285a94182a0512091a850a8a0818031) = box17503_7_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7729697a192a1a25121a051a8a285a94182a0512091a850a8a0818031 box17503_7_gram262_run0_eq (box17503_7_gram262_run8_eq)

def box17503_7_gram262 : Tree 11 := .close 15 0x21a7729697a192a1a25121a051a8a285a94182a0512091a850a8a0818031
private theorem box17503_7_gram262_checked : box17503_7_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram260_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram262_run (by decide +kernel)

def box17503_7_gram260 : Tree 11 := .split 6 0xa0414031438182a5a28584a1 1 8 (160817496562848) box17503_7_gram261 box17503_7_gram262
private theorem box17503_7_gram260_checked : box17503_7_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram259_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram260_run box17503_7_gram260_left_eq box17503_7_gram260_right_eq box17503_7_gram261_checked box17503_7_gram262_checked

private def box17503_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram259_right.bind (run row17503Orientation.signs 5 0x512050a8a081a031a381))).map Grid.toRows)
private def box17503_7_gram263_run0 : Option (Grid 11) := box17503_7_gram263_run0Rows.map Grid.ofRows
private theorem box17503_7_gram263_run0_eq : (box17503_7_gram259_right.bind (run row17503Orientation.signs 5 0x512050a8a081a031a381)) = box17503_7_gram263_run0 := by decide +kernel

private theorem box17503_7_gram263_run : box17503_7_gram259_right.bind (run row17503Orientation.signs 5 0x512050a8a081a031a381) = box17503_7_gram263_run0 :=
  box17503_7_gram263_run0_eq

private def box17503_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram263_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram263_left : Option (Grid 11) := box17503_7_gram263_leftRows.map Grid.ofRows
private theorem box17503_7_gram263_left_eq : splitChild? row17503Orientation.signs box17503_7_gram263_run0 0 0 1 8 (160817496562848) false = box17503_7_gram263_left := by decide +kernel

private def box17503_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram263_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram263_right : Option (Grid 11) := box17503_7_gram263_rightRows.map Grid.ofRows
private theorem box17503_7_gram263_right_eq : splitChild? row17503Orientation.signs box17503_7_gram263_run0 0 0 1 8 (160817496562848) true = box17503_7_gram263_right := by decide +kernel

private def box17503_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram263_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram264_run0 : Option (Grid 11) := box17503_7_gram264_run0Rows.map Grid.ofRows
private theorem box17503_7_gram264_run0_eq : (box17503_7_gram263_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031)) = box17503_7_gram264_run0 := by decide +kernel

private def box17503_7_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram264_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a981))).map Grid.toRows)
private def box17503_7_gram264_run8 : Option (Grid 11) := box17503_7_gram264_run8Rows.map Grid.ofRows
private theorem box17503_7_gram264_run8_eq : (box17503_7_gram264_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a981)) = box17503_7_gram264_run8 := by decide +kernel

private theorem box17503_7_gram264_run : box17503_7_gram263_left.bind (run row17503Orientation.signs 13 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031) = box17503_7_gram264_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031 box17503_7_gram264_run0_eq (box17503_7_gram264_run8_eq)

def box17503_7_gram264 : Tree 11 := .close 13 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031
private theorem box17503_7_gram264_checked : box17503_7_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram264_run (by decide +kernel)

private def box17503_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram263_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a193814381a251a94121a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram265_run0 : Option (Grid 11) := box17503_7_gram265_run0Rows.map Grid.ofRows
private theorem box17503_7_gram265_run0_eq : (box17503_7_gram263_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a193814381a251a94121a053a851a850a8918484a1a381a0818031)) = box17503_7_gram265_run0 := by decide +kernel

private def box17503_7_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram265_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a193814381a251a94121a0))).map Grid.toRows)
private def box17503_7_gram265_run8 : Option (Grid 11) := box17503_7_gram265_run8Rows.map Grid.ofRows
private theorem box17503_7_gram265_run8_eq : (box17503_7_gram265_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a193814381a251a94121a0)) = box17503_7_gram265_run8 := by decide +kernel

private def box17503_7_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram265_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543))).map Grid.toRows)
private def box17503_7_gram265_run16 : Option (Grid 11) := box17503_7_gram265_run16Rows.map Grid.ofRows
private theorem box17503_7_gram265_run16_eq : (box17503_7_gram265_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543)) = box17503_7_gram265_run16 := by decide +kernel

private theorem box17503_7_gram265_run : box17503_7_gram263_right.bind (run row17503Orientation.signs 22 0x8051512021a99276a985954397a154a172a193814381a251a94121a053a851a850a8918484a1a381a0818031) = box17503_7_gram265_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a985954397a154a172a193814381a251a94121a053a851a850a8918484a1a381a0818031 box17503_7_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a985954397a154a172a193814381a251a94121a0 box17503_7_gram265_run8_eq (box17503_7_gram265_run16_eq))

def box17503_7_gram265 : Tree 11 := .close 22 0x8051512021a99276a985954397a154a172a193814381a251a94121a053a851a850a8918484a1a381a0818031
private theorem box17503_7_gram265_checked : box17503_7_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram265_run (by decide +kernel)

def box17503_7_gram263 : Tree 11 := .split 5 0x512050a8a081a031a381 1 8 (160817496562848) box17503_7_gram264 box17503_7_gram265
private theorem box17503_7_gram263_checked : box17503_7_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram263_run box17503_7_gram263_left_eq box17503_7_gram263_right_eq box17503_7_gram264_checked box17503_7_gram265_checked

def box17503_7_gram259 : Tree 11 := .split 2 0x75a151a8 8 10 (-134299832650934) box17503_7_gram260 box17503_7_gram263
private theorem box17503_7_gram259_checked : box17503_7_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram258_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram259_run box17503_7_gram259_left_eq box17503_7_gram259_right_eq box17503_7_gram260_checked box17503_7_gram263_checked

private def box17503_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram258_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram266_run0 : Option (Grid 11) := box17503_7_gram266_run0Rows.map Grid.ofRows
private theorem box17503_7_gram266_run0_eq : (box17503_7_gram258_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram266_run0 := by decide +kernel

private theorem box17503_7_gram266_run : box17503_7_gram258_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram266_run0 :=
  box17503_7_gram266_run0_eq

private def box17503_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram266_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram266_left : Option (Grid 11) := box17503_7_gram266_leftRows.map Grid.ofRows
private theorem box17503_7_gram266_left_eq : splitChild? row17503Orientation.signs box17503_7_gram266_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram266_left := by decide +kernel

private def box17503_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram266_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram266_right : Option (Grid 11) := box17503_7_gram266_rightRows.map Grid.ofRows
private theorem box17503_7_gram266_right_eq : splitChild? row17503Orientation.signs box17503_7_gram266_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram266_right := by decide +kernel

private def box17503_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram266_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1))).map Grid.toRows)
private def box17503_7_gram267_run0 : Option (Grid 11) := box17503_7_gram267_run0Rows.map Grid.ofRows
private theorem box17503_7_gram267_run0_eq : (box17503_7_gram266_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1)) = box17503_7_gram267_run0 := by decide +kernel

private theorem box17503_7_gram267_run : box17503_7_gram266_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1) = box17503_7_gram267_run0 :=
  box17503_7_gram267_run0_eq

private def box17503_7_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram267_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram267_left : Option (Grid 11) := box17503_7_gram267_leftRows.map Grid.ofRows
private theorem box17503_7_gram267_left_eq : splitChild? row17503Orientation.signs box17503_7_gram267_run0 0 0 1 8 (160817496562848) false = box17503_7_gram267_left := by decide +kernel

private def box17503_7_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram267_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram267_right : Option (Grid 11) := box17503_7_gram267_rightRows.map Grid.ofRows
private theorem box17503_7_gram267_right_eq : splitChild? row17503Orientation.signs box17503_7_gram267_run0 0 0 1 8 (160817496562848) true = box17503_7_gram267_right := by decide +kernel

private def box17503_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram267_left.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a887a3a083908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram268_run0 : Option (Grid 11) := box17503_7_gram268_run0Rows.map Grid.ofRows
private theorem box17503_7_gram268_run0_eq : (box17503_7_gram267_left.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a887a3a083908384a1a3819381a0818031)) = box17503_7_gram268_run0 := by decide +kernel

private def box17503_7_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram268_run0.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a8))).map Grid.toRows)
private def box17503_7_gram268_run8 : Option (Grid 11) := box17503_7_gram268_run8Rows.map Grid.ofRows
private theorem box17503_7_gram268_run8_eq : (box17503_7_gram268_run0.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a8)) = box17503_7_gram268_run8 := by decide +kernel

private def box17503_7_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram268_run8.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4))).map Grid.toRows)
private def box17503_7_gram268_run16 : Option (Grid 11) := box17503_7_gram268_run16Rows.map Grid.ofRows
private theorem box17503_7_gram268_run16_eq : (box17503_7_gram268_run8.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4)) = box17503_7_gram268_run16 := by decide +kernel

private def box17503_7_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram268_run16.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a1))).map Grid.toRows)
private def box17503_7_gram268_run24 : Option (Grid 11) := box17503_7_gram268_run24Rows.map Grid.ofRows
private theorem box17503_7_gram268_run24_eq : (box17503_7_gram268_run16.bind (run row17503Orientation.signs 8 0xa852a291a271a25182312130321021a932a872969276a28597a1)) = box17503_7_gram268_run24 := by decide +kernel

private def box17503_7_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram268_run24.bind (run row17503Orientation.signs 5 0xa852a291a271a2518231))).map Grid.toRows)
private def box17503_7_gram268_run32 : Option (Grid 11) := box17503_7_gram268_run32Rows.map Grid.ofRows
private theorem box17503_7_gram268_run32_eq : (box17503_7_gram268_run24.bind (run row17503Orientation.signs 5 0xa852a291a271a2518231)) = box17503_7_gram268_run32 := by decide +kernel

private theorem box17503_7_gram268_run : box17503_7_gram267_left.bind (run row17503Orientation.signs 37 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a887a3a083908384a1a3819381a0818031) = box17503_7_gram268_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a887a3a083908384a1a3819381a0818031 box17503_7_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a8 box17503_7_gram268_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4 box17503_7_gram268_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa852a291a271a25182312130321021a932a872969276a28597a1 box17503_7_gram268_run24_eq (box17503_7_gram268_run32_eq))))

def box17503_7_gram268 : Tree 11 := .close 37 0xa852a291a271a25182312130321021a932a872969276a28597a192a172a1a25182a021a0a98051a871a4908474a190a140a17481a081512050a887a3a083908384a1a3819381a0818031
private theorem box17503_7_gram268_checked : box17503_7_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram268_run (by decide +kernel)

private def box17503_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram267_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8748387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_7_gram269_run0 : Option (Grid 11) := box17503_7_gram269_run0Rows.map Grid.ofRows
private theorem box17503_7_gram269_run0_eq : (box17503_7_gram267_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8748387a184a1a3814381a08184318031)) = box17503_7_gram269_run0 := by decide +kernel

private def box17503_7_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8))).map Grid.toRows)
private def box17503_7_gram269_run8 : Option (Grid 11) := box17503_7_gram269_run8Rows.map Grid.ofRows
private theorem box17503_7_gram269_run8_eq : (box17503_7_gram269_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8)) = box17503_7_gram269_run8 := by decide +kernel

private def box17503_7_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a1))).map Grid.toRows)
private def box17503_7_gram269_run16 : Option (Grid 11) := box17503_7_gram269_run16Rows.map Grid.ofRows
private theorem box17503_7_gram269_run16_eq : (box17503_7_gram269_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a1)) = box17503_7_gram269_run16 := by decide +kernel

private def box17503_7_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1))).map Grid.toRows)
private def box17503_7_gram269_run24 : Option (Grid 11) := box17503_7_gram269_run24Rows.map Grid.ofRows
private theorem box17503_7_gram269_run24_eq : (box17503_7_gram269_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1)) = box17503_7_gram269_run24 := by decide +kernel

private def box17503_7_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run24.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a851989543))).map Grid.toRows)
private def box17503_7_gram269_run32 : Option (Grid 11) := box17503_7_gram269_run32Rows.map Grid.ofRows
private theorem box17503_7_gram269_run32_eq : (box17503_7_gram269_run24.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a851989543)) = box17503_7_gram269_run32 := by decide +kernel

private def box17503_7_gram269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run32.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a0321042969276))).map Grid.toRows)
private def box17503_7_gram269_run40 : Option (Grid 11) := box17503_7_gram269_run40Rows.map Grid.ofRows
private theorem box17503_7_gram269_run40_eq : (box17503_7_gram269_run32.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a0321042969276)) = box17503_7_gram269_run40 := by decide +kernel

private def box17503_7_gram269_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run40.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a2858243))).map Grid.toRows)
private def box17503_7_gram269_run48 : Option (Grid 11) := box17503_7_gram269_run48Rows.map Grid.ofRows
private theorem box17503_7_gram269_run48_eq : (box17503_7_gram269_run40.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a942969276a2858243)) = box17503_7_gram269_run48 := by decide +kernel

private def box17503_7_gram269_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram269_run48.bind (run row17503Orientation.signs 4 0x21a77296a2859243))).map Grid.toRows)
private def box17503_7_gram269_run56 : Option (Grid 11) := box17503_7_gram269_run56Rows.map Grid.ofRows
private theorem box17503_7_gram269_run56_eq : (box17503_7_gram269_run48.bind (run row17503Orientation.signs 4 0x21a77296a2859243)) = box17503_7_gram269_run56 := by decide +kernel

private theorem box17503_7_gram269_run : box17503_7_gram267_right.bind (run row17503Orientation.signs 60 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8748387a184a1a3814381a08184318031) = box17503_7_gram269_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8748387a184a1a3814381a08184318031 box17503_7_gram269_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8 box17503_7_gram269_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a1 box17503_7_gram269_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1 box17503_7_gram269_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a851989543 box17503_7_gram269_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a0321042969276 box17503_7_gram269_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a285924382434280321021a942969276a2858243 box17503_7_gram269_run48_eq (box17503_7_gram269_run56_eq)))))))

def box17503_7_gram269 : Tree 11 := .close 60 0x21a77296a285924382434280321021a942969276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a85198954375a154a1a25121a0519864a7954354a1a041403153a8519871a4954397a174a154a193814381a941a34153a891a851a8748387a184a1a3814381a08184318031
private theorem box17503_7_gram269_checked : box17503_7_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram267_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram269_run (by decide +kernel)

def box17503_7_gram267 : Tree 11 := .split 5 0xa94191a882a5a28584a1 1 8 (160817496562848) box17503_7_gram268 box17503_7_gram269
private theorem box17503_7_gram267_checked : box17503_7_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram266_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram267_run box17503_7_gram267_left_eq box17503_7_gram267_right_eq box17503_7_gram268_checked box17503_7_gram269_checked

private def box17503_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram266_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_7_gram270_run0 : Option (Grid 11) := box17503_7_gram270_run0Rows.map Grid.ofRows
private theorem box17503_7_gram270_run0_eq : (box17503_7_gram266_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_7_gram270_run0 := by decide +kernel

private theorem box17503_7_gram270_run : box17503_7_gram266_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_7_gram270_run0 :=
  box17503_7_gram270_run0_eq

private def box17503_7_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram270_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram270_left : Option (Grid 11) := box17503_7_gram270_leftRows.map Grid.ofRows
private theorem box17503_7_gram270_left_eq : splitChild? row17503Orientation.signs box17503_7_gram270_run0 0 0 1 8 (160817496562848) false = box17503_7_gram270_left := by decide +kernel

private def box17503_7_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram270_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram270_right : Option (Grid 11) := box17503_7_gram270_rightRows.map Grid.ofRows
private theorem box17503_7_gram270_right_eq : splitChild? row17503Orientation.signs box17503_7_gram270_run0 0 0 1 8 (160817496562848) true = box17503_7_gram270_right := by decide +kernel

private def box17503_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram270_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a285a94182a0918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram271_run0 : Option (Grid 11) := box17503_7_gram271_run0Rows.map Grid.ofRows
private theorem box17503_7_gram271_run0_eq : (box17503_7_gram270_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a285a94182a0918484a1a0818031)) = box17503_7_gram271_run0 := by decide +kernel

private def box17503_7_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram271_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_7_gram271_run8 : Option (Grid 11) := box17503_7_gram271_run8Rows.map Grid.ofRows
private theorem box17503_7_gram271_run8_eq : (box17503_7_gram271_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_7_gram271_run8 := by decide +kernel

private theorem box17503_7_gram271_run : box17503_7_gram270_left.bind (run row17503Orientation.signs 12 0x927697a192a172a121a0a285a94182a0918484a1a0818031) = box17503_7_gram271_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a121a0a285a94182a0918484a1a0818031 box17503_7_gram271_run0_eq (box17503_7_gram271_run8_eq)

def box17503_7_gram271 : Tree 11 := .close 12 0x927697a192a172a121a0a285a94182a0918484a1a0818031
private theorem box17503_7_gram271_checked : box17503_7_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram271_run (by decide +kernel)

private def box17503_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram270_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a075a1a25151a897a1a94121a0512091a850a8a0818031))).map Grid.toRows)
private def box17503_7_gram272_run0 : Option (Grid 11) := box17503_7_gram272_run0Rows.map Grid.ofRows
private theorem box17503_7_gram272_run0_eq : (box17503_7_gram270_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a075a1a25151a897a1a94121a0512091a850a8a0818031)) = box17503_7_gram272_run0 := by decide +kernel

private def box17503_7_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram272_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a075a1a25151a8))).map Grid.toRows)
private def box17503_7_gram272_run8 : Option (Grid 11) := box17503_7_gram272_run8Rows.map Grid.ofRows
private theorem box17503_7_gram272_run8_eq : (box17503_7_gram272_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a075a1a25151a8)) = box17503_7_gram272_run8 := by decide +kernel

private def box17503_7_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram272_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_7_gram272_run16 : Option (Grid 11) := box17503_7_gram272_run16Rows.map Grid.ofRows
private theorem box17503_7_gram272_run16_eq : (box17503_7_gram272_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_7_gram272_run16 := by decide +kernel

private theorem box17503_7_gram272_run : box17503_7_gram270_right.bind (run row17503Orientation.signs 18 0xa21021a99276a285725182a021a075a1a25151a897a1a94121a0512091a850a8a0818031) = box17503_7_gram272_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a285725182a021a075a1a25151a897a1a94121a0512091a850a8a0818031 box17503_7_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a285725182a021a075a1a25151a8 box17503_7_gram272_run8_eq (box17503_7_gram272_run16_eq))

def box17503_7_gram272 : Tree 11 := .close 18 0xa21021a99276a285725182a021a075a1a25151a897a1a94121a0512091a850a8a0818031
private theorem box17503_7_gram272_checked : box17503_7_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram270_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram272_run (by decide +kernel)

def box17503_7_gram270 : Tree 11 := .split 2 0xa031a381 1 8 (160817496562848) box17503_7_gram271 box17503_7_gram272
private theorem box17503_7_gram270_checked : box17503_7_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram266_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram270_run box17503_7_gram270_left_eq box17503_7_gram270_right_eq box17503_7_gram271_checked box17503_7_gram272_checked

def box17503_7_gram266 : Tree 11 := .split 2 0x91a451a4 8 10 (-134299832650934) box17503_7_gram267 box17503_7_gram270
private theorem box17503_7_gram266_checked : box17503_7_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram258_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram266_run box17503_7_gram266_left_eq box17503_7_gram266_right_eq box17503_7_gram267_checked box17503_7_gram270_checked

def box17503_7_gram258 : Tree 11 := .split 1 0x8031 1 10 (83614375205027) box17503_7_gram259 box17503_7_gram266
private theorem box17503_7_gram258_checked : box17503_7_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram257_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram258_run box17503_7_gram258_left_eq box17503_7_gram258_right_eq box17503_7_gram259_checked box17503_7_gram266_checked

private def box17503_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram257_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_7_gram273_run0 : Option (Grid 11) := box17503_7_gram273_run0Rows.map Grid.ofRows
private theorem box17503_7_gram273_run0_eq : (box17503_7_gram257_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_7_gram273_run0 := by decide +kernel

private theorem box17503_7_gram273_run : box17503_7_gram257_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_7_gram273_run0 :=
  box17503_7_gram273_run0_eq

private def box17503_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram273_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram273_left : Option (Grid 11) := box17503_7_gram273_leftRows.map Grid.ofRows
private theorem box17503_7_gram273_left_eq : splitChild? row17503Orientation.signs box17503_7_gram273_run0 0 0 1 10 (83614375205027) false = box17503_7_gram273_left := by decide +kernel

private def box17503_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram273_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram273_right : Option (Grid 11) := box17503_7_gram273_rightRows.map Grid.ofRows
private theorem box17503_7_gram273_right_eq : splitChild? row17503Orientation.signs box17503_7_gram273_run0 0 0 1 10 (83614375205027) true = box17503_7_gram273_right := by decide +kernel

private def box17503_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram273_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_7_gram274_run0 : Option (Grid 11) := box17503_7_gram274_run0Rows.map Grid.ofRows
private theorem box17503_7_gram274_run0_eq : (box17503_7_gram273_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_7_gram274_run0 := by decide +kernel

private theorem box17503_7_gram274_run : box17503_7_gram273_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_7_gram274_run0 :=
  box17503_7_gram274_run0_eq

private def box17503_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram274_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram274_left : Option (Grid 11) := box17503_7_gram274_leftRows.map Grid.ofRows
private theorem box17503_7_gram274_left_eq : splitChild? row17503Orientation.signs box17503_7_gram274_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram274_left := by decide +kernel

private def box17503_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram274_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram274_right : Option (Grid 11) := box17503_7_gram274_rightRows.map Grid.ofRows
private theorem box17503_7_gram274_right_eq : splitChild? row17503Orientation.signs box17503_7_gram274_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram274_right := by decide +kernel

private def box17503_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram274_left.bind (run row17503Orientation.signs 8 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a14381a941904191a851a8a28584a1a081))).map Grid.toRows)
private def box17503_7_gram275_run0 : Option (Grid 11) := box17503_7_gram275_run0Rows.map Grid.ofRows
private theorem box17503_7_gram275_run0_eq : (box17503_7_gram274_left.bind (run row17503Orientation.signs 8 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a14381a941904191a851a8a28584a1a081)) = box17503_7_gram275_run0 := by decide +kernel

private def box17503_7_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram275_run0.bind (run row17503Orientation.signs 8 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a1))).map Grid.toRows)
private def box17503_7_gram275_run8 : Option (Grid 11) := box17503_7_gram275_run8Rows.map Grid.ofRows
private theorem box17503_7_gram275_run8_eq : (box17503_7_gram275_run0.bind (run row17503Orientation.signs 8 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a1)) = box17503_7_gram275_run8 := by decide +kernel

private def box17503_7_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram275_run8.bind (run row17503Orientation.signs 6 0x321053a8729654a192a121a0))).map Grid.toRows)
private def box17503_7_gram275_run16 : Option (Grid 11) := box17503_7_gram275_run16Rows.map Grid.ofRows
private theorem box17503_7_gram275_run16_eq : (box17503_7_gram275_run8.bind (run row17503Orientation.signs 6 0x321053a8729654a192a121a0)) = box17503_7_gram275_run16 := by decide +kernel

private theorem box17503_7_gram275_run : box17503_7_gram274_left.bind (run row17503Orientation.signs 22 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a14381a941904191a851a8a28584a1a081) = box17503_7_gram275_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a14381a941904191a851a8a28584a1a081 box17503_7_gram275_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a1 box17503_7_gram275_run8_eq (box17503_7_gram275_run16_eq))

private def box17503_7_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram275_run16 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram275_left : Option (Grid 11) := box17503_7_gram275_leftRows.map Grid.ofRows
private theorem box17503_7_gram275_left_eq : splitChild? row17503Orientation.signs box17503_7_gram275_run16 0 0 1 8 (185376935159826) false = box17503_7_gram275_left := by decide +kernel

private def box17503_7_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram275_run16 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram275_right : Option (Grid 11) := box17503_7_gram275_rightRows.map Grid.ofRows
private theorem box17503_7_gram275_right_eq : splitChild? row17503Orientation.signs box17503_7_gram275_run16 0 0 1 8 (185376935159826) true = box17503_7_gram275_right := by decide +kernel

private def box17503_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram275_left.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a05198954384a170a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram276_run0 : Option (Grid 11) := box17503_7_gram276_run0Rows.map Grid.ofRows
private theorem box17503_7_gram276_run0_eq : (box17503_7_gram275_left.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a05198954384a170a140a1a38193814381a0818031)) = box17503_7_gram276_run0 := by decide +kernel

private def box17503_7_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run0.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a051989543))).map Grid.toRows)
private def box17503_7_gram276_run8 : Option (Grid 11) := box17503_7_gram276_run8Rows.map Grid.ofRows
private theorem box17503_7_gram276_run8_eq : (box17503_7_gram276_run0.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a051989543)) = box17503_7_gram276_run8 := by decide +kernel

private def box17503_7_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run8.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1))).map Grid.toRows)
private def box17503_7_gram276_run16 : Option (Grid 11) := box17503_7_gram276_run16Rows.map Grid.ofRows
private theorem box17503_7_gram276_run16_eq : (box17503_7_gram276_run8.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1)) = box17503_7_gram276_run16 := by decide +kernel

private def box17503_7_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run16.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296))).map Grid.toRows)
private def box17503_7_gram276_run24 : Option (Grid 11) := box17503_7_gram276_run24Rows.map Grid.ofRows
private theorem box17503_7_gram276_run24_eq : (box17503_7_gram276_run16.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296)) = box17503_7_gram276_run24 := by decide +kernel

private def box17503_7_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run24.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281))).map Grid.toRows)
private def box17503_7_gram276_run32 : Option (Grid 11) := box17503_7_gram276_run32Rows.map Grid.ofRows
private theorem box17503_7_gram276_run32_eq : (box17503_7_gram276_run24.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281)) = box17503_7_gram276_run32 := by decide +kernel

private def box17503_7_gram276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run32.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372))).map Grid.toRows)
private def box17503_7_gram276_run40 : Option (Grid 11) := box17503_7_gram276_run40Rows.map Grid.ofRows
private theorem box17503_7_gram276_run40_eq : (box17503_7_gram276_run32.bind (run row17503Orientation.signs 8 0x8064849340636453864386926592609293726372)) = box17503_7_gram276_run40 := by decide +kernel

private def box17503_7_gram276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram276_run40.bind (run row17503Orientation.signs 2 0x80648493))).map Grid.toRows)
private def box17503_7_gram276_run48 : Option (Grid 11) := box17503_7_gram276_run48Rows.map Grid.ofRows
private theorem box17503_7_gram276_run48_eq : (box17503_7_gram276_run40.bind (run row17503Orientation.signs 2 0x80648493)) = box17503_7_gram276_run48 := by decide +kernel

private theorem box17503_7_gram276_run : box17503_7_gram275_left.bind (run row17503Orientation.signs 50 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a05198954384a170a140a1a38193814381a0818031) = box17503_7_gram276_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a05198954384a170a140a1a38193814381a0818031 box17503_7_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a051989543 box17503_7_gram276_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1 box17503_7_gram276_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296 box17503_7_gram276_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281 box17503_7_gram276_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8064849340636453864386926592609293726372 box17503_7_gram276_run40_eq (box17503_7_gram276_run48_eq))))))

def box17503_7_gram276 : Tree 11 := .close 50 0x8064849340636453864386926592609293726372907260729762703254a192a172a13281a271a2512130321053a832a851987296927682a5a2859084954354a192a172a1a271a251a3418231403121a05198954384a170a140a1a38193814381a0818031
private theorem box17503_7_gram276_checked : box17503_7_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram276_run (by decide +kernel)

private def box17503_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram275_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a21051989184954384a193814381a0818431))).map Grid.toRows)
private def box17503_7_gram277_run0 : Option (Grid 11) := box17503_7_gram277_run0Rows.map Grid.ofRows
private theorem box17503_7_gram277_run0_eq : (box17503_7_gram275_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a21051989184954384a193814381a0818431)) = box17503_7_gram277_run0 := by decide +kernel

private def box17503_7_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram277_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a0a210))).map Grid.toRows)
private def box17503_7_gram277_run8 : Option (Grid 11) := box17503_7_gram277_run8Rows.map Grid.ofRows
private theorem box17503_7_gram277_run8_eq : (box17503_7_gram277_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a0a210)) = box17503_7_gram277_run8 := by decide +kernel

private theorem box17503_7_gram277_run : box17503_7_gram275_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0a21051989184954384a193814381a0818431) = box17503_7_gram277_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0a21051989184954384a193814381a0818431 box17503_7_gram277_run0_eq (box17503_7_gram277_run8_eq)

def box17503_7_gram277 : Tree 11 := .close 15 0x927697a192a172a1a25121a0a21051989184954384a193814381a0818431
private theorem box17503_7_gram277_checked : box17503_7_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram275_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram277_run (by decide +kernel)

def box17503_7_gram275 : Tree 11 := .split 22 0x321053a8729654a192a121a05120a31050a8a341a041403197a190a14381a941904191a851a8a28584a1a081 1 8 (185376935159826) box17503_7_gram276 box17503_7_gram277
private theorem box17503_7_gram275_checked : box17503_7_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram274_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram275_run box17503_7_gram275_left_eq box17503_7_gram275_right_eq box17503_7_gram276_checked box17503_7_gram277_checked

private def box17503_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram274_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_7_gram278_run0 : Option (Grid 11) := box17503_7_gram278_run0Rows.map Grid.ofRows
private theorem box17503_7_gram278_run0_eq : (box17503_7_gram274_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_7_gram278_run0 := by decide +kernel

private theorem box17503_7_gram278_run : box17503_7_gram274_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_7_gram278_run0 :=
  box17503_7_gram278_run0_eq

private def box17503_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram278_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram278_left : Option (Grid 11) := box17503_7_gram278_leftRows.map Grid.ofRows
private theorem box17503_7_gram278_left_eq : splitChild? row17503Orientation.signs box17503_7_gram278_run0 0 0 1 8 (185376935159826) false = box17503_7_gram278_left := by decide +kernel

private def box17503_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram278_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram278_right : Option (Grid 11) := box17503_7_gram278_rightRows.map Grid.ofRows
private theorem box17503_7_gram278_right_eq : splitChild? row17503Orientation.signs box17503_7_gram278_run0 0 0 1 8 (185376935159826) true = box17503_7_gram278_right := by decide +kernel

private def box17503_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram278_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a821a0512050a8a0818031))).map Grid.toRows)
private def box17503_7_gram279_run0 : Option (Grid 11) := box17503_7_gram279_run0Rows.map Grid.ofRows
private theorem box17503_7_gram279_run0_eq : (box17503_7_gram278_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a821a0512050a8a0818031)) = box17503_7_gram279_run0 := by decide +kernel

private def box17503_7_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram279_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a1))).map Grid.toRows)
private def box17503_7_gram279_run8 : Option (Grid 11) := box17503_7_gram279_run8Rows.map Grid.ofRows
private theorem box17503_7_gram279_run8_eq : (box17503_7_gram279_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a1)) = box17503_7_gram279_run8 := by decide +kernel

private def box17503_7_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram279_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_7_gram279_run16 : Option (Grid 11) := box17503_7_gram279_run16Rows.map Grid.ofRows
private theorem box17503_7_gram279_run16_eq : (box17503_7_gram279_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_7_gram279_run16 := by decide +kernel

private theorem box17503_7_gram279_run : box17503_7_gram278_left.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a821a0512050a8a0818031) = box17503_7_gram279_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a821a0512050a8a0818031 box17503_7_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a1a251725121a07296927675a192a1 box17503_7_gram279_run8_eq (box17503_7_gram279_run16_eq))

def box17503_7_gram279 : Tree 11 := .close 21 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a821a0512050a8a0818031
private theorem box17503_7_gram279_checked : box17503_7_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram278_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram279_run (by decide +kernel)

private def box17503_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram278_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031))).map Grid.toRows)
private def box17503_7_gram280_run0 : Option (Grid 11) := box17503_7_gram280_run0Rows.map Grid.ofRows
private theorem box17503_7_gram280_run0_eq : (box17503_7_gram278_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031)) = box17503_7_gram280_run0 := by decide +kernel

private def box17503_7_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram280_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_7_gram280_run8 : Option (Grid 11) := box17503_7_gram280_run8Rows.map Grid.ofRows
private theorem box17503_7_gram280_run8_eq : (box17503_7_gram280_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a8)) = box17503_7_gram280_run8 := by decide +kernel

private def box17503_7_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram280_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251))).map Grid.toRows)
private def box17503_7_gram280_run16 : Option (Grid 11) := box17503_7_gram280_run16Rows.map Grid.ofRows
private theorem box17503_7_gram280_run16_eq : (box17503_7_gram280_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251)) = box17503_7_gram280_run16 := by decide +kernel

private def box17503_7_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram280_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a251))).map Grid.toRows)
private def box17503_7_gram280_run24 : Option (Grid 11) := box17503_7_gram280_run24Rows.map Grid.ofRows
private theorem box17503_7_gram280_run24_eq : (box17503_7_gram280_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a251)) = box17503_7_gram280_run24 := by decide +kernel

private theorem box17503_7_gram280_run : box17503_7_gram278_right.bind (run row17503Orientation.signs 29 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031) = box17503_7_gram280_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031 box17503_7_gram280_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a8 box17503_7_gram280_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a1a251823121a032105198954397a154a1a251 box17503_7_gram280_run16_eq (box17503_7_gram280_run24_eq)))

def box17503_7_gram280 : Tree 11 := .close 29 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031
private theorem box17503_7_gram280_checked : box17503_7_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram278_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram280_run (by decide +kernel)

def box17503_7_gram278 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (185376935159826) box17503_7_gram279 box17503_7_gram280
private theorem box17503_7_gram278_checked : box17503_7_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram278_run box17503_7_gram278_left_eq box17503_7_gram278_right_eq box17503_7_gram279_checked box17503_7_gram280_checked

def box17503_7_gram274 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-134299832650934) box17503_7_gram275 box17503_7_gram278
private theorem box17503_7_gram274_checked : box17503_7_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram274_run box17503_7_gram274_left_eq box17503_7_gram274_right_eq box17503_7_gram275_checked box17503_7_gram278_checked

private def box17503_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram273_right.bind (run row17503Orientation.signs 8 0x321021a0a341a041403197a14381a941904191a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_7_gram281_run0 : Option (Grid 11) := box17503_7_gram281_run0Rows.map Grid.ofRows
private theorem box17503_7_gram281_run0_eq : (box17503_7_gram273_right.bind (run row17503Orientation.signs 8 0x321021a0a341a041403197a14381a941904191a891a451a484a140a1a081a371)) = box17503_7_gram281_run0 := by decide +kernel

private def box17503_7_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram281_run0.bind (run row17503Orientation.signs 8 0x321021a0a341a041403197a14381a941))).map Grid.toRows)
private def box17503_7_gram281_run8 : Option (Grid 11) := box17503_7_gram281_run8Rows.map Grid.ofRows
private theorem box17503_7_gram281_run8_eq : (box17503_7_gram281_run0.bind (run row17503Orientation.signs 8 0x321021a0a341a041403197a14381a941)) = box17503_7_gram281_run8 := by decide +kernel

private theorem box17503_7_gram281_run : box17503_7_gram273_right.bind (run row17503Orientation.signs 16 0x321021a0a341a041403197a14381a941904191a891a451a484a140a1a081a371) = box17503_7_gram281_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a0a341a041403197a14381a941904191a891a451a484a140a1a081a371 box17503_7_gram281_run0_eq (box17503_7_gram281_run8_eq)

private def box17503_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram281_run8 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram281_left : Option (Grid 11) := box17503_7_gram281_leftRows.map Grid.ofRows
private theorem box17503_7_gram281_left_eq : splitChild? row17503Orientation.signs box17503_7_gram281_run8 0 0 8 10 (-134299832650934) false = box17503_7_gram281_left := by decide +kernel

private def box17503_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram281_run8 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram281_right : Option (Grid 11) := box17503_7_gram281_rightRows.map Grid.ofRows
private theorem box17503_7_gram281_right_eq : splitChild? row17503Orientation.signs box17503_7_gram281_run8 0 0 8 10 (-134299832650934) true = box17503_7_gram281_right := by decide +kernel

private def box17503_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram281_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a94191a851a8a285748387a184a1a381a081))).map Grid.toRows)
private def box17503_7_gram282_run0 : Option (Grid 11) := box17503_7_gram282_run0Rows.map Grid.ofRows
private theorem box17503_7_gram282_run0_eq : (box17503_7_gram281_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a94191a851a8a285748387a184a1a381a081)) = box17503_7_gram282_run0 := by decide +kernel

private def box17503_7_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a941))).map Grid.toRows)
private def box17503_7_gram282_run8 : Option (Grid 11) := box17503_7_gram282_run8Rows.map Grid.ofRows
private theorem box17503_7_gram282_run8_eq : (box17503_7_gram282_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a941)) = box17503_7_gram282_run8 := by decide +kernel

private def box17503_7_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341))).map Grid.toRows)
private def box17503_7_gram282_run16 : Option (Grid 11) := box17503_7_gram282_run16Rows.map Grid.ofRows
private theorem box17503_7_gram282_run16_eq : (box17503_7_gram282_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341)) = box17503_7_gram282_run16 := by decide +kernel

private def box17503_7_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a85198))).map Grid.toRows)
private def box17503_7_gram282_run24 : Option (Grid 11) := box17503_7_gram282_run24Rows.map Grid.ofRows
private theorem box17503_7_gram282_run24_eq : (box17503_7_gram282_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a85198)) = box17503_7_gram282_run24 := by decide +kernel

private def box17503_7_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_run24.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_7_gram282_run32 : Option (Grid 11) := box17503_7_gram282_run32Rows.map Grid.ofRows
private theorem box17503_7_gram282_run32_eq : (box17503_7_gram282_run24.bind (run row17503Orientation.signs 1 0x5198)) = box17503_7_gram282_run32 := by decide +kernel

private theorem box17503_7_gram282_run : box17503_7_gram281_left.bind (run row17503Orientation.signs 33 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a94191a851a8a285748387a184a1a381a081) = box17503_7_gram282_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a94191a851a8a285748387a184a1a381a081 box17503_7_gram282_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a941 box17503_7_gram282_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341 box17503_7_gram282_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x5198954354a15198954354a1321053a85198 box17503_7_gram282_run24_eq (box17503_7_gram282_run32_eq))))

private def box17503_7_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram282_run32 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram282_left : Option (Grid 11) := box17503_7_gram282_leftRows.map Grid.ofRows
private theorem box17503_7_gram282_left_eq : splitChild? row17503Orientation.signs box17503_7_gram282_run32 0 0 1 8 (185376935159826) false = box17503_7_gram282_left := by decide +kernel

private def box17503_7_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram282_run32 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram282_right : Option (Grid 11) := box17503_7_gram282_rightRows.map Grid.ofRows
private theorem box17503_7_gram282_right_eq : splitChild? row17503Orientation.signs box17503_7_gram282_run32 0 0 1 8 (185376935159826) true = box17503_7_gram282_right := by decide +kernel

private def box17503_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a051987183954387a184a14381a0818031))).map Grid.toRows)
private def box17503_7_gram283_run0 : Option (Grid 11) := box17503_7_gram283_run0Rows.map Grid.ofRows
private theorem box17503_7_gram283_run0_eq : (box17503_7_gram282_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a051987183954387a184a14381a0818031)) = box17503_7_gram283_run0 := by decide +kernel

private def box17503_7_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram283_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a0))).map Grid.toRows)
private def box17503_7_gram283_run8 : Option (Grid 11) := box17503_7_gram283_run8Rows.map Grid.ofRows
private theorem box17503_7_gram283_run8_eq : (box17503_7_gram283_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a0)) = box17503_7_gram283_run8 := by decide +kernel

private def box17503_7_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram283_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a1))).map Grid.toRows)
private def box17503_7_gram283_run16 : Option (Grid 11) := box17503_7_gram283_run16Rows.map Grid.ofRows
private theorem box17503_7_gram283_run16_eq : (box17503_7_gram283_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a1)) = box17503_7_gram283_run16 := by decide +kernel

private def box17503_7_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram283_run16.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210))).map Grid.toRows)
private def box17503_7_gram283_run24 : Option (Grid 11) := box17503_7_gram283_run24Rows.map Grid.ofRows
private theorem box17503_7_gram283_run24_eq : (box17503_7_gram283_run16.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210)) = box17503_7_gram283_run24 := by decide +kernel

private def box17503_7_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram283_run24.bind (run row17503Orientation.signs 5 0x21a772969276a2858243))).map Grid.toRows)
private def box17503_7_gram283_run32 : Option (Grid 11) := box17503_7_gram283_run32Rows.map Grid.ofRows
private theorem box17503_7_gram283_run32_eq : (box17503_7_gram283_run24.bind (run row17503Orientation.signs 5 0x21a772969276a2858243)) = box17503_7_gram283_run32 := by decide +kernel

private theorem box17503_7_gram283_run : box17503_7_gram282_left.bind (run row17503Orientation.signs 37 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a051987183954387a184a14381a0818031) = box17503_7_gram283_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a051987183954387a184a14381a0818031 box17503_7_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a0 box17503_7_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a1 box17503_7_gram283_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a285824392a142a1a271a2517251425121a03210 box17503_7_gram283_run24_eq (box17503_7_gram283_run32_eq))))

def box17503_7_gram283 : Tree 11 := .close 37 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276a285954397a175a154a192a172a14381a251a0418231403121a051987183954387a184a14381a0818031
private theorem box17503_7_gram283_checked : box17503_7_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram283_run (by decide +kernel)

private def box17503_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram282_right.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a170a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_7_gram284_run0 : Option (Grid 11) := box17503_7_gram284_run0Rows.map Grid.ofRows
private theorem box17503_7_gram284_run0_eq : (box17503_7_gram282_right.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a170a140a1a38193814381a08184318031)) = box17503_7_gram284_run0 := by decide +kernel

private def box17503_7_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run0.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a1))).map Grid.toRows)
private def box17503_7_gram284_run8 : Option (Grid 11) := box17503_7_gram284_run8Rows.map Grid.ofRows
private theorem box17503_7_gram284_run8_eq : (box17503_7_gram284_run0.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a1)) = box17503_7_gram284_run8 := by decide +kernel

private def box17503_7_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run8.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184))).map Grid.toRows)
private def box17503_7_gram284_run16 : Option (Grid 11) := box17503_7_gram284_run16Rows.map Grid.ofRows
private theorem box17503_7_gram284_run16_eq : (box17503_7_gram284_run8.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184)) = box17503_7_gram284_run16 := by decide +kernel

private def box17503_7_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run16.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a210))).map Grid.toRows)
private def box17503_7_gram284_run24 : Option (Grid 11) := box17503_7_gram284_run24Rows.map Grid.ofRows
private theorem box17503_7_gram284_run24_eq : (box17503_7_gram284_run16.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a210)) = box17503_7_gram284_run24 := by decide +kernel

private def box17503_7_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run24.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a251))).map Grid.toRows)
private def box17503_7_gram284_run32 : Option (Grid 11) := box17503_7_gram284_run32Rows.map Grid.ofRows
private theorem box17503_7_gram284_run32_eq : (box17503_7_gram284_run24.bind (run row17503Orientation.signs 8 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a251)) = box17503_7_gram284_run32 := by decide +kernel

private def box17503_7_gram284_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run32.bind (run row17503Orientation.signs 8 0x806486546493645365438692659260926372))).map Grid.toRows)
private def box17503_7_gram284_run40 : Option (Grid 11) := box17503_7_gram284_run40Rows.map Grid.ofRows
private theorem box17503_7_gram284_run40_eq : (box17503_7_gram284_run32.bind (run row17503Orientation.signs 8 0x806486546493645365438692659260926372)) = box17503_7_gram284_run40 := by decide +kernel

private def box17503_7_gram284_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram284_run40.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_7_gram284_run48 : Option (Grid 11) := box17503_7_gram284_run48Rows.map Grid.ofRows
private theorem box17503_7_gram284_run48_eq : (box17503_7_gram284_run40.bind (run row17503Orientation.signs 1 0x8064)) = box17503_7_gram284_run48 := by decide +kernel

private theorem box17503_7_gram284_run : box17503_7_gram282_right.bind (run row17503Orientation.signs 49 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a170a140a1a38193814381a08184318031) = box17503_7_gram284_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a170a140a1a38193814381a08184318031 box17503_7_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a1 box17503_7_gram284_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184 box17503_7_gram284_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a210 box17503_7_gram284_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a251 box17503_7_gram284_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x806486546493645365438692659260926372 box17503_7_gram284_run40_eq (box17503_7_gram284_run48_eq))))))

def box17503_7_gram284 : Tree 11 := .close 49 0x8064865464936453654386926592609263726072905254a192a182a172a170a1a2513251a941a04182315031403121a0a21053a891a851a851989584a38493849184a084908454a37083954387a184a154a170a140a1a38193814381a08184318031
private theorem box17503_7_gram284_checked : box17503_7_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram282_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram284_run (by decide +kernel)

def box17503_7_gram282 : Tree 11 := .split 33 0x5198954354a15198954354a1321053a851987296954354a192a121a0a31053a8a341a041403164a971a474a193814381a94191a851a8a285748387a184a1a381a081 1 8 (185376935159826) box17503_7_gram283 box17503_7_gram284
private theorem box17503_7_gram282_checked : box17503_7_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram282_run box17503_7_gram282_left_eq box17503_7_gram282_right_eq box17503_7_gram283_checked box17503_7_gram284_checked

private def box17503_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram281_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8))).map Grid.toRows)
private def box17503_7_gram285_run0 : Option (Grid 11) := box17503_7_gram285_run0Rows.map Grid.ofRows
private theorem box17503_7_gram285_run0_eq : (box17503_7_gram281_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8)) = box17503_7_gram285_run0 := by decide +kernel

private theorem box17503_7_gram285_run : box17503_7_gram281_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a891a851a8) = box17503_7_gram285_run0 :=
  box17503_7_gram285_run0_eq

private def box17503_7_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram285_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram285_left : Option (Grid 11) := box17503_7_gram285_leftRows.map Grid.ofRows
private theorem box17503_7_gram285_left_eq : splitChild? row17503Orientation.signs box17503_7_gram285_run0 0 0 1 8 (185376935159826) false = box17503_7_gram285_left := by decide +kernel

private def box17503_7_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram285_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram285_right : Option (Grid 11) := box17503_7_gram285_rightRows.map Grid.ofRows
private theorem box17503_7_gram285_right_eq : splitChild? row17503Orientation.signs box17503_7_gram285_run0 0 0 1 8 (185376935159826) true = box17503_7_gram285_right := by decide +kernel

private def box17503_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram285_left.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a85198954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram286_run0 : Option (Grid 11) := box17503_7_gram286_run0Rows.map Grid.ofRows
private theorem box17503_7_gram286_run0_eq : (box17503_7_gram285_left.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a85198954384a1a38193814381a0818031)) = box17503_7_gram286_run0 := by decide +kernel

private def box17503_7_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a8))).map Grid.toRows)
private def box17503_7_gram286_run8 : Option (Grid 11) := box17503_7_gram286_run8Rows.map Grid.ofRows
private theorem box17503_7_gram286_run8_eq : (box17503_7_gram286_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a8)) = box17503_7_gram286_run8 := by decide +kernel

private def box17503_7_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453))).map Grid.toRows)
private def box17503_7_gram286_run16 : Option (Grid 11) := box17503_7_gram286_run16Rows.map Grid.ofRows
private theorem box17503_7_gram286_run16_eq : (box17503_7_gram286_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453)) = box17503_7_gram286_run16 := by decide +kernel

private def box17503_7_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1))).map Grid.toRows)
private def box17503_7_gram286_run24 : Option (Grid 11) := box17503_7_gram286_run24Rows.map Grid.ofRows
private theorem box17503_7_gram286_run24_eq : (box17503_7_gram286_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1)) = box17503_7_gram286_run24 := by decide +kernel

private def box17503_7_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run24.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a251))).map Grid.toRows)
private def box17503_7_gram286_run32 : Option (Grid 11) := box17503_7_gram286_run32Rows.map Grid.ofRows
private theorem box17503_7_gram286_run32_eq : (box17503_7_gram286_run24.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a251)) = box17503_7_gram286_run32 := by decide +kernel

private def box17503_7_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run32.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251))).map Grid.toRows)
private def box17503_7_gram286_run40 : Option (Grid 11) := box17503_7_gram286_run40Rows.map Grid.ofRows
private theorem box17503_7_gram286_run40_eq : (box17503_7_gram286_run32.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251)) = box17503_7_gram286_run40 := by decide +kernel

private def box17503_7_gram286_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run40.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210))).map Grid.toRows)
private def box17503_7_gram286_run48 : Option (Grid 11) := box17503_7_gram286_run48Rows.map Grid.ofRows
private theorem box17503_7_gram286_run48_eq : (box17503_7_gram286_run40.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210)) = box17503_7_gram286_run48 := by decide +kernel

private def box17503_7_gram286_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run48.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1))).map Grid.toRows)
private def box17503_7_gram286_run56 : Option (Grid 11) := box17503_7_gram286_run56Rows.map Grid.ofRows
private theorem box17503_7_gram286_run56_eq : (box17503_7_gram286_run48.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1)) = box17503_7_gram286_run56 := by decide +kernel

private def box17503_7_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run56.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210))).map Grid.toRows)
private def box17503_7_gram286_run64 : Option (Grid 11) := box17503_7_gram286_run64Rows.map Grid.ofRows
private theorem box17503_7_gram286_run64_eq : (box17503_7_gram286_run56.bind (run row17503Orientation.signs 8 0x9352953292a19381532121a091805120a210)) = box17503_7_gram286_run64 := by decide +kernel

private def box17503_7_gram286_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram286_run64.bind (run row17503Orientation.signs 1 0x9352))).map Grid.toRows)
private def box17503_7_gram286_run72 : Option (Grid 11) := box17503_7_gram286_run72Rows.map Grid.ofRows
private theorem box17503_7_gram286_run72_eq : (box17503_7_gram286_run64.bind (run row17503Orientation.signs 1 0x9352)) = box17503_7_gram286_run72 := by decide +kernel

private theorem box17503_7_gram286_run : box17503_7_gram285_left.bind (run row17503Orientation.signs 73 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a85198954384a1a38193814381a0818031) = box17503_7_gram286_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a85198954384a1a38193814381a0818031 box17503_7_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a8 box17503_7_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453 box17503_7_gram286_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1 box17503_7_gram286_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a251 box17503_7_gram286_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251 box17503_7_gram286_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210 box17503_7_gram286_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1 box17503_7_gram286_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x9352953292a19381532121a091805120a210 box17503_7_gram286_run64_eq (box17503_7_gram286_run72_eq)))))))))

def box17503_7_gram286 : Tree 11 := .close 73 0x9352953292a19381532121a091805120a210321021a99276a2858243905292a142a1725121a032104276a285824321a03210729642969276425392a142a1a2517251425121a032109543504375a154a1a25121a053a8519864a79084954374a154a1a251a341a041403121a0519871a47453954375a154a14381a041403153a851a85198954384a1a38193814381a0818031
private theorem box17503_7_gram286_checked : box17503_7_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram286_run (by decide +kernel)

private def box17503_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram285_right.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a851989184954384a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_7_gram287_run0 : Option (Grid 11) := box17503_7_gram287_run0Rows.map Grid.ofRows
private theorem box17503_7_gram287_run0_eq : (box17503_7_gram285_right.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a851989184954384a140a1a38193814381a08184318031)) = box17503_7_gram287_run0 := by decide +kernel

private def box17503_7_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run0.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a8519891849543))).map Grid.toRows)
private def box17503_7_gram287_run8 : Option (Grid 11) := box17503_7_gram287_run8Rows.map Grid.ofRows
private theorem box17503_7_gram287_run8_eq : (box17503_7_gram287_run0.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a8519891849543)) = box17503_7_gram287_run8 := by decide +kernel

private def box17503_7_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run8.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a34182314031))).map Grid.toRows)
private def box17503_7_gram287_run16 : Option (Grid 11) := box17503_7_gram287_run16Rows.map Grid.ofRows
private theorem box17503_7_gram287_run16_eq : (box17503_7_gram287_run8.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a34182314031)) = box17503_7_gram287_run16 := by decide +kernel

private def box17503_7_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run16.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a1))).map Grid.toRows)
private def box17503_7_gram287_run24 : Option (Grid 11) := box17503_7_gram287_run24Rows.map Grid.ofRows
private theorem box17503_7_gram287_run24_eq : (box17503_7_gram287_run16.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a1)) = box17503_7_gram287_run24 := by decide +kernel

private def box17503_7_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run24.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a8))).map Grid.toRows)
private def box17503_7_gram287_run32 : Option (Grid 11) := box17503_7_gram287_run32Rows.map Grid.ofRows
private theorem box17503_7_gram287_run32_eq : (box17503_7_gram287_run24.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a8)) = box17503_7_gram287_run32 := by decide +kernel

private def box17503_7_gram287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run32.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a1))).map Grid.toRows)
private def box17503_7_gram287_run40 : Option (Grid 11) := box17503_7_gram287_run40Rows.map Grid.ofRows
private theorem box17503_7_gram287_run40_eq : (box17503_7_gram287_run32.bind (run row17503Orientation.signs 8 0xa28582646493645386926592637292a172a1)) = box17503_7_gram287_run40 := by decide +kernel

private def box17503_7_gram287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram287_run40.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram287_run48 : Option (Grid 11) := box17503_7_gram287_run48Rows.map Grid.ofRows
private theorem box17503_7_gram287_run48_eq : (box17503_7_gram287_run40.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram287_run48 := by decide +kernel

private theorem box17503_7_gram287_run : box17503_7_gram285_right.bind (run row17503Orientation.signs 49 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a851989184954384a140a1a38193814381a08184318031) = box17503_7_gram287_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a851989184954384a140a1a38193814381a08184318031 box17503_7_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a8519891849543 box17503_7_gram287_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a34182314031 box17503_7_gram287_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a1 box17503_7_gram287_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a8 box17503_7_gram287_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582646493645386926592637292a172a1 box17503_7_gram287_run40_eq (box17503_7_gram287_run48_eq))))))

def box17503_7_gram287 : Tree 11 := .close 49 0xa28582646493645386926592637292a172a13281a271a251823142802130321053a832a85198729682a5a2859384954397a154a192a14381a251a941a3418231403142a021a0a21091a851a851989184954384a140a1a38193814381a08184318031
private theorem box17503_7_gram287_checked : box17503_7_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram287_run (by decide +kernel)

def box17503_7_gram285 : Tree 11 := .split 6 0x54a190a1a94153a891a851a8 1 8 (185376935159826) box17503_7_gram286 box17503_7_gram287
private theorem box17503_7_gram285_checked : box17503_7_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram285_run box17503_7_gram285_left_eq box17503_7_gram285_right_eq box17503_7_gram286_checked box17503_7_gram287_checked

def box17503_7_gram281 : Tree 11 := .split 16 0x321021a0a341a041403197a14381a941904191a891a451a484a140a1a081a371 8 10 (-134299832650934) box17503_7_gram282 box17503_7_gram285
private theorem box17503_7_gram281_checked : box17503_7_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram281_run box17503_7_gram281_left_eq box17503_7_gram281_right_eq box17503_7_gram282_checked box17503_7_gram285_checked

def box17503_7_gram273 : Tree 11 := .split 2 0x84318031 1 10 (83614375205027) box17503_7_gram274 box17503_7_gram281
private theorem box17503_7_gram273_checked : box17503_7_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram273_run box17503_7_gram273_left_eq box17503_7_gram273_right_eq box17503_7_gram274_checked box17503_7_gram281_checked

def box17503_7_gram257 : Tree 11 := .split 2 0x75a8a285 1 8 (173097215861337) box17503_7_gram258 box17503_7_gram273
theorem box17503_7_gram257_checked : box17503_7_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram257_run box17503_7_gram257_left_eq box17503_7_gram257_right_eq box17503_7_gram258_checked box17503_7_gram273_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
