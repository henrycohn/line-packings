module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram661_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram662_run0 : Option (Grid 11) := box17503_15_gram662_run0Rows.map Grid.ofRows
private theorem box17503_15_gram662_run0_eq : (box17503_15_gram661_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram662_run0 := by decide +kernel

private theorem box17503_15_gram662_run : box17503_15_gram661_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram662_run0 :=
  box17503_15_gram662_run0_eq

private def box17503_15_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram662_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram662_left : Option (Grid 11) := box17503_15_gram662_leftRows.map Grid.ofRows
private theorem box17503_15_gram662_left_eq : splitChild? row17503Orientation.signs box17503_15_gram662_run0 0 0 1 10 (90587810997658) false = box17503_15_gram662_left := by decide +kernel

private def box17503_15_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram662_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram662_right : Option (Grid 11) := box17503_15_gram662_rightRows.map Grid.ofRows
private theorem box17503_15_gram662_right_eq : splitChild? row17503Orientation.signs box17503_15_gram662_run0 0 0 1 10 (90587810997658) true = box17503_15_gram662_right := by decide +kernel

private def box17503_15_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram662_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371))).map Grid.toRows)
private def box17503_15_gram663_run0 : Option (Grid 11) := box17503_15_gram663_run0Rows.map Grid.ofRows
private theorem box17503_15_gram663_run0_eq : (box17503_15_gram662_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371)) = box17503_15_gram663_run0 := by decide +kernel

private theorem box17503_15_gram663_run : box17503_15_gram662_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371) = box17503_15_gram663_run0 :=
  box17503_15_gram663_run0_eq

private def box17503_15_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram663_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram663_left : Option (Grid 11) := box17503_15_gram663_leftRows.map Grid.ofRows
private theorem box17503_15_gram663_left_eq : splitChild? row17503Orientation.signs box17503_15_gram663_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram663_left := by decide +kernel

private def box17503_15_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram663_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram663_right : Option (Grid 11) := box17503_15_gram663_rightRows.map Grid.ofRows
private theorem box17503_15_gram663_right_eq : splitChild? row17503Orientation.signs box17503_15_gram663_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram663_right := by decide +kernel

private def box17503_15_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram663_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8))).map Grid.toRows)
private def box17503_15_gram664_run0 : Option (Grid 11) := box17503_15_gram664_run0Rows.map Grid.ofRows
private theorem box17503_15_gram664_run0_eq : (box17503_15_gram663_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8)) = box17503_15_gram664_run0 := by decide +kernel

private theorem box17503_15_gram664_run : box17503_15_gram663_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8) = box17503_15_gram664_run0 :=
  box17503_15_gram664_run0_eq

private def box17503_15_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram664_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram664_left : Option (Grid 11) := box17503_15_gram664_leftRows.map Grid.ofRows
private theorem box17503_15_gram664_left_eq : splitChild? row17503Orientation.signs box17503_15_gram664_run0 0 0 1 8 (165292165390749) false = box17503_15_gram664_left := by decide +kernel

private def box17503_15_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram664_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram664_right : Option (Grid 11) := box17503_15_gram664_rightRows.map Grid.ofRows
private theorem box17503_15_gram664_right_eq : splitChild? row17503Orientation.signs box17503_15_gram664_run0 0 0 1 8 (165292165390749) true = box17503_15_gram664_right := by decide +kernel

private def box17503_15_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram664_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram665_run0 : Option (Grid 11) := box17503_15_gram665_run0Rows.map Grid.ofRows
private theorem box17503_15_gram665_run0_eq : (box17503_15_gram664_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031)) = box17503_15_gram665_run0 := by decide +kernel

private def box17503_15_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram665_run0.bind (run row17503Orientation.signs 7 0x512021a99276a28597a1a9817251))).map Grid.toRows)
private def box17503_15_gram665_run8 : Option (Grid 11) := box17503_15_gram665_run8Rows.map Grid.ofRows
private theorem box17503_15_gram665_run8_eq : (box17503_15_gram665_run0.bind (run row17503Orientation.signs 7 0x512021a99276a28597a1a9817251)) = box17503_15_gram665_run8 := by decide +kernel

private theorem box17503_15_gram665_run : box17503_15_gram664_left.bind (run row17503Orientation.signs 15 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031) = box17503_15_gram665_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031 box17503_15_gram665_run0_eq (box17503_15_gram665_run8_eq)

def box17503_15_gram665 : Tree 11 := .close 15 0x512021a99276a28597a1a981725182a0215051a850a8918484a1a0818031
private theorem box17503_15_gram665_checked : box17503_15_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram665_run (by decide +kernel)

private def box17503_15_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram664_right.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a99276a285938497a1a9814381725182a042a021a051a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram666_run0 : Option (Grid 11) := box17503_15_gram666_run0Rows.map Grid.ofRows
private theorem box17503_15_gram666_run0_eq : (box17503_15_gram664_right.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a99276a285938497a1a9814381725182a042a021a051a8918484a140a1a0818031)) = box17503_15_gram666_run0 := by decide +kernel

private def box17503_15_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram666_run0.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a99276a285938497a1a9814381725182a0))).map Grid.toRows)
private def box17503_15_gram666_run8 : Option (Grid 11) := box17503_15_gram666_run8Rows.map Grid.ofRows
private theorem box17503_15_gram666_run8_eq : (box17503_15_gram666_run0.bind (run row17503Orientation.signs 8 0x439292a142a121a0321021a99276a285938497a1a9814381725182a0)) = box17503_15_gram666_run8 := by decide +kernel

private def box17503_15_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram666_run8.bind (run row17503Orientation.signs 6 0x439292a142a121a0321021a9))).map Grid.toRows)
private def box17503_15_gram666_run16 : Option (Grid 11) := box17503_15_gram666_run16Rows.map Grid.ofRows
private theorem box17503_15_gram666_run16_eq : (box17503_15_gram666_run8.bind (run row17503Orientation.signs 6 0x439292a142a121a0321021a9)) = box17503_15_gram666_run16 := by decide +kernel

private theorem box17503_15_gram666_run : box17503_15_gram664_right.bind (run row17503Orientation.signs 22 0x439292a142a121a0321021a99276a285938497a1a9814381725182a042a021a051a8918484a140a1a0818031) = box17503_15_gram666_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x439292a142a121a0321021a99276a285938497a1a9814381725182a042a021a051a8918484a140a1a0818031 box17503_15_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x439292a142a121a0321021a99276a285938497a1a9814381725182a0 box17503_15_gram666_run8_eq (box17503_15_gram666_run16_eq))

def box17503_15_gram666 : Tree 11 := .close 22 0x439292a142a121a0321021a99276a285938497a1a9814381725182a042a021a051a8918484a140a1a0818031
private theorem box17503_15_gram666_checked : box17503_15_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram666_run (by decide +kernel)

def box17503_15_gram664 : Tree 11 := .split 3 0x75a1a25151a8 1 8 (165292165390749) box17503_15_gram665 box17503_15_gram666
private theorem box17503_15_gram664_checked : box17503_15_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram663_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram664_run box17503_15_gram664_left_eq box17503_15_gram664_right_eq box17503_15_gram665_checked box17503_15_gram666_checked

private def box17503_15_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram663_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1a25151a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram667_run0 : Option (Grid 11) := box17503_15_gram667_run0Rows.map Grid.ofRows
private theorem box17503_15_gram667_run0_eq : (box17503_15_gram663_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1a25151a89384918487a384a1a381a081)) = box17503_15_gram667_run0 := by decide +kernel

private def box17503_15_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram667_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1))).map Grid.toRows)
private def box17503_15_gram667_run8 : Option (Grid 11) := box17503_15_gram667_run8Rows.map Grid.ofRows
private theorem box17503_15_gram667_run8_eq : (box17503_15_gram667_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1)) = box17503_15_gram667_run8 := by decide +kernel

private def box17503_15_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram667_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram667_run16 : Option (Grid 11) := box17503_15_gram667_run16Rows.map Grid.ofRows
private theorem box17503_15_gram667_run16_eq : (box17503_15_gram667_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_15_gram667_run16 := by decide +kernel

private theorem box17503_15_gram667_run : box17503_15_gram663_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1a25151a89384918487a384a1a381a081) = box17503_15_gram667_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1a25151a89384918487a384a1a381a081 box17503_15_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1 box17503_15_gram667_run8_eq (box17503_15_gram667_run16_eq))

private def box17503_15_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram667_run16 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram667_left : Option (Grid 11) := box17503_15_gram667_leftRows.map Grid.ofRows
private theorem box17503_15_gram667_left_eq : splitChild? row17503Orientation.signs box17503_15_gram667_run16 0 0 1 8 (165292165390749) false = box17503_15_gram667_left := by decide +kernel

private def box17503_15_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram667_run16 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram667_right : Option (Grid 11) := box17503_15_gram667_rightRows.map Grid.ofRows
private theorem box17503_15_gram667_right_eq : splitChild? row17503Orientation.signs box17503_15_gram667_run16 0 0 1 8 (165292165390749) true = box17503_15_gram667_right := by decide +kernel

private def box17503_15_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram667_left.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a9a0879276a285a9849184708387a184a172a19781a081803182a021a0))).map Grid.toRows)
private def box17503_15_gram668_run0 : Option (Grid 11) := box17503_15_gram668_run0Rows.map Grid.ofRows
private theorem box17503_15_gram668_run0_eq : (box17503_15_gram667_left.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a9a0879276a285a9849184708387a184a172a19781a081803182a021a0)) = box17503_15_gram668_run0 := by decide +kernel

private def box17503_15_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram668_run0.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a9a0879276a285a98491847083))).map Grid.toRows)
private def box17503_15_gram668_run8 : Option (Grid 11) := box17503_15_gram668_run8Rows.map Grid.ofRows
private theorem box17503_15_gram668_run8_eq : (box17503_15_gram668_run0.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a9a0879276a285a98491847083)) = box17503_15_gram668_run8 := by decide +kernel

private def box17503_15_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram668_run8.bind (run row17503Orientation.signs 4 0x92a1a291a981a921))).map Grid.toRows)
private def box17503_15_gram668_run16 : Option (Grid 11) := box17503_15_gram668_run16Rows.map Grid.ofRows
private theorem box17503_15_gram668_run16_eq : (box17503_15_gram668_run8.bind (run row17503Orientation.signs 4 0x92a1a291a981a921)) = box17503_15_gram668_run16 := by decide +kernel

private theorem box17503_15_gram668_run : box17503_15_gram667_left.bind (run row17503Orientation.signs 20 0x92a1a291a981a92121a021a9a0879276a285a9849184708387a184a172a19781a081803182a021a0) = box17503_15_gram668_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92a1a291a981a92121a021a9a0879276a285a9849184708387a184a172a19781a081803182a021a0 box17503_15_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a291a981a92121a021a9a0879276a285a98491847083 box17503_15_gram668_run8_eq (box17503_15_gram668_run16_eq))

def box17503_15_gram668 : Tree 11 := .close 20 0x92a1a291a981a92121a021a9a0879276a285a9849184708387a184a172a19781a081803182a021a0
private theorem box17503_15_gram668_checked : box17503_15_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram667_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram668_run (by decide +kernel)

private def box17503_15_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram667_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981978121a0918484a172a1a081803121a0))).map Grid.toRows)
private def box17503_15_gram669_run0 : Option (Grid 11) := box17503_15_gram669_run0Rows.map Grid.ofRows
private theorem box17503_15_gram669_run0_eq : (box17503_15_gram667_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981978121a0918484a172a1a081803121a0)) = box17503_15_gram669_run0 := by decide +kernel

private def box17503_15_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram669_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981))).map Grid.toRows)
private def box17503_15_gram669_run8 : Option (Grid 11) := box17503_15_gram669_run8Rows.map Grid.ofRows
private theorem box17503_15_gram669_run8_eq : (box17503_15_gram669_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981)) = box17503_15_gram669_run8 := by decide +kernel

private theorem box17503_15_gram669_run : box17503_15_gram667_right.bind (run row17503Orientation.signs 12 0x927697a192a1a981978121a0918484a172a1a081803121a0) = box17503_15_gram669_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a981978121a0918484a172a1a081803121a0 box17503_15_gram669_run0_eq (box17503_15_gram669_run8_eq)

def box17503_15_gram669 : Tree 11 := .close 12 0x927697a192a1a981978121a0918484a172a1a081803121a0
private theorem box17503_15_gram669_checked : box17503_15_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram667_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram669_run (by decide +kernel)

def box17503_15_gram667 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a087918387a1a25151a89384918487a384a1a381a081 1 8 (165292165390749) box17503_15_gram668 box17503_15_gram669
private theorem box17503_15_gram667_checked : box17503_15_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram663_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram667_run box17503_15_gram667_left_eq box17503_15_gram667_right_eq box17503_15_gram668_checked box17503_15_gram669_checked

def box17503_15_gram663 : Tree 11 := .split 7 0x5183438153a8a08384a1a381a371 8 10 (-90587810997658) box17503_15_gram664 box17503_15_gram667
private theorem box17503_15_gram663_checked : box17503_15_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram662_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram663_run box17503_15_gram663_left_eq box17503_15_gram663_right_eq box17503_15_gram664_checked box17503_15_gram667_checked

private def box17503_15_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram662_right.bind (run row17503Orientation.signs 3 0x51a4a083a381))).map Grid.toRows)
private def box17503_15_gram670_run0 : Option (Grid 11) := box17503_15_gram670_run0Rows.map Grid.ofRows
private theorem box17503_15_gram670_run0_eq : (box17503_15_gram662_right.bind (run row17503Orientation.signs 3 0x51a4a083a381)) = box17503_15_gram670_run0 := by decide +kernel

private theorem box17503_15_gram670_run : box17503_15_gram662_right.bind (run row17503Orientation.signs 3 0x51a4a083a381) = box17503_15_gram670_run0 :=
  box17503_15_gram670_run0_eq

private def box17503_15_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram670_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram670_left : Option (Grid 11) := box17503_15_gram670_leftRows.map Grid.ofRows
private theorem box17503_15_gram670_left_eq : splitChild? row17503Orientation.signs box17503_15_gram670_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram670_left := by decide +kernel

private def box17503_15_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram670_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram670_right : Option (Grid 11) := box17503_15_gram670_rightRows.map Grid.ofRows
private theorem box17503_15_gram670_right_eq : splitChild? row17503Orientation.signs box17503_15_gram670_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram670_right := by decide +kernel

private def box17503_15_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram670_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_15_gram671_run0 : Option (Grid 11) := box17503_15_gram671_run0Rows.map Grid.ofRows
private theorem box17503_15_gram671_run0_eq : (box17503_15_gram670_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_15_gram671_run0 := by decide +kernel

private theorem box17503_15_gram671_run : box17503_15_gram670_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_15_gram671_run0 :=
  box17503_15_gram671_run0_eq

private def box17503_15_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram671_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram671_left : Option (Grid 11) := box17503_15_gram671_leftRows.map Grid.ofRows
private theorem box17503_15_gram671_left_eq : splitChild? row17503Orientation.signs box17503_15_gram671_run0 0 0 1 8 (165292165390749) false = box17503_15_gram671_left := by decide +kernel

private def box17503_15_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram671_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram671_right : Option (Grid 11) := box17503_15_gram671_rightRows.map Grid.ofRows
private theorem box17503_15_gram671_right_eq : splitChild? row17503Orientation.signs box17503_15_gram671_run0 0 0 1 8 (165292165390749) true = box17503_15_gram671_right := by decide +kernel

private def box17503_15_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram671_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram672_run0 : Option (Grid 11) := box17503_15_gram672_run0Rows.map Grid.ofRows
private theorem box17503_15_gram672_run0_eq : (box17503_15_gram671_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031)) = box17503_15_gram672_run0 := by decide +kernel

private def box17503_15_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram672_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a8))).map Grid.toRows)
private def box17503_15_gram672_run8 : Option (Grid 11) := box17503_15_gram672_run8Rows.map Grid.ofRows
private theorem box17503_15_gram672_run8_eq : (box17503_15_gram672_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a8)) = box17503_15_gram672_run8 := by decide +kernel

private def box17503_15_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram672_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1))).map Grid.toRows)
private def box17503_15_gram672_run16 : Option (Grid 11) := box17503_15_gram672_run16Rows.map Grid.ofRows
private theorem box17503_15_gram672_run16_eq : (box17503_15_gram672_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1)) = box17503_15_gram672_run16 := by decide +kernel

private def box17503_15_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram672_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a0))).map Grid.toRows)
private def box17503_15_gram672_run24 : Option (Grid 11) := box17503_15_gram672_run24Rows.map Grid.ofRows
private theorem box17503_15_gram672_run24_eq : (box17503_15_gram672_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a1a251725182a021a0)) = box17503_15_gram672_run24 := by decide +kernel

private def box17503_15_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram672_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_15_gram672_run32 : Option (Grid 11) := box17503_15_gram672_run32Rows.map Grid.ofRows
private theorem box17503_15_gram672_run32_eq : (box17503_15_gram672_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_15_gram672_run32 := by decide +kernel

private theorem box17503_15_gram672_run : box17503_15_gram671_left.bind (run row17503Orientation.signs 36 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031) = box17503_15_gram672_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031 box17503_15_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a8 box17503_15_gram672_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1 box17503_15_gram672_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a2859285976292a1a251725182a021a0 box17503_15_gram672_run24_eq (box17503_15_gram672_run32_eq))))

def box17503_15_gram672 : Tree 11 := .close 36 0x21a7219772969276a2859285976292a1a251725182a021a072969276a2859285954397a175a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031
private theorem box17503_15_gram672_checked : box17503_15_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram671_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram672_run (by decide +kernel)

private def box17503_15_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram671_right.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram673_run0 : Option (Grid 11) := box17503_15_gram673_run0Rows.map Grid.ofRows
private theorem box17503_15_gram673_run0_eq : (box17503_15_gram671_right.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a851a850a89384918484a14381a0818031)) = box17503_15_gram673_run0 := by decide +kernel

private def box17503_15_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram673_run0.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a8))).map Grid.toRows)
private def box17503_15_gram673_run8 : Option (Grid 11) := box17503_15_gram673_run8Rows.map Grid.ofRows
private theorem box17503_15_gram673_run8_eq : (box17503_15_gram673_run0.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a8)) = box17503_15_gram673_run8 := by decide +kernel

private def box17503_15_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram673_run8.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a1))).map Grid.toRows)
private def box17503_15_gram673_run16 : Option (Grid 11) := box17503_15_gram673_run16Rows.map Grid.ofRows
private theorem box17503_15_gram673_run16_eq : (box17503_15_gram673_run8.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a1)) = box17503_15_gram673_run16 := by decide +kernel

private def box17503_15_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram673_run16.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a0))).map Grid.toRows)
private def box17503_15_gram673_run24 : Option (Grid 11) := box17503_15_gram673_run24Rows.map Grid.ofRows
private theorem box17503_15_gram673_run24_eq : (box17503_15_gram673_run16.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a0)) = box17503_15_gram673_run24 := by decide +kernel

private def box17503_15_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram673_run24.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1))).map Grid.toRows)
private def box17503_15_gram673_run32 : Option (Grid 11) := box17503_15_gram673_run32Rows.map Grid.ofRows
private theorem box17503_15_gram673_run32_eq : (box17503_15_gram673_run24.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1)) = box17503_15_gram673_run32 := by decide +kernel

private def box17503_15_gram673_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram673_run32.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1))).map Grid.toRows)
private def box17503_15_gram673_run40 : Option (Grid 11) := box17503_15_gram673_run40Rows.map Grid.ofRows
private theorem box17503_15_gram673_run40_eq : (box17503_15_gram673_run32.bind (run row17503Orientation.signs 8 0x21a721977296927691a4976297a192a1)) = box17503_15_gram673_run40 := by decide +kernel

private theorem box17503_15_gram673_run : box17503_15_gram671_right.bind (run row17503Orientation.signs 48 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a851a850a89384918484a14381a0818031) = box17503_15_gram673_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a851a850a89384918484a14381a0818031 box17503_15_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a8 box17503_15_gram673_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a1 box17503_15_gram673_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a0 box17503_15_gram673_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1 box17503_15_gram673_run32_eq (box17503_15_gram673_run40_eq)))))

def box17503_15_gram673 : Tree 11 := .close 48 0x21a721977296927691a4976297a192a1a941a92072969276a28591a2905292a1725182a021a09276a28597a1725182a021a0a980a28590849543904375a154a190a143814081a941903182a053a891a851a850a89384918484a14381a0818031
private theorem box17503_15_gram673_checked : box17503_15_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram671_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram673_run (by decide +kernel)

def box17503_15_gram671 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (165292165390749) box17503_15_gram672 box17503_15_gram673
private theorem box17503_15_gram671_checked : box17503_15_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram670_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram671_run box17503_15_gram671_left_eq box17503_15_gram671_right_eq box17503_15_gram672_checked box17503_15_gram673_checked

private def box17503_15_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram670_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_15_gram674_run0 : Option (Grid 11) := box17503_15_gram674_run0Rows.map Grid.ofRows
private theorem box17503_15_gram674_run0_eq : (box17503_15_gram670_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_15_gram674_run0 := by decide +kernel

private theorem box17503_15_gram674_run : box17503_15_gram670_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_15_gram674_run0 :=
  box17503_15_gram674_run0_eq

private def box17503_15_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram674_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram674_left : Option (Grid 11) := box17503_15_gram674_leftRows.map Grid.ofRows
private theorem box17503_15_gram674_left_eq : splitChild? row17503Orientation.signs box17503_15_gram674_run0 0 0 1 8 (165292165390749) false = box17503_15_gram674_left := by decide +kernel

private def box17503_15_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram674_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram674_right : Option (Grid 11) := box17503_15_gram674_rightRows.map Grid.ofRows
private theorem box17503_15_gram674_right_eq : splitChild? row17503Orientation.signs box17503_15_gram674_run0 0 0 1 8 (165292165390749) true = box17503_15_gram674_right := by decide +kernel

private def box17503_15_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram674_left.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0215051a850a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram675_run0 : Option (Grid 11) := box17503_15_gram675_run0Rows.map Grid.ofRows
private theorem box17503_15_gram675_run0_eq : (box17503_15_gram674_left.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0215051a850a8918487a184a1a0818031)) = box17503_15_gram675_run0 := by decide +kernel

private def box17503_15_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram675_run0.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0))).map Grid.toRows)
private def box17503_15_gram675_run8 : Option (Grid 11) := box17503_15_gram675_run8Rows.map Grid.ofRows
private theorem box17503_15_gram675_run8_eq : (box17503_15_gram675_run0.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0)) = box17503_15_gram675_run8 := by decide +kernel

private def box17503_15_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram675_run8.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1))).map Grid.toRows)
private def box17503_15_gram675_run16 : Option (Grid 11) := box17503_15_gram675_run16Rows.map Grid.ofRows
private theorem box17503_15_gram675_run16_eq : (box17503_15_gram675_run8.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a28597a192a1)) = box17503_15_gram675_run16 := by decide +kernel

private def box17503_15_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram675_run16.bind (run row17503Orientation.signs 4 0x9183934242a142a0))).map Grid.toRows)
private def box17503_15_gram675_run24 : Option (Grid 11) := box17503_15_gram675_run24Rows.map Grid.ofRows
private theorem box17503_15_gram675_run24_eq : (box17503_15_gram675_run16.bind (run row17503Orientation.signs 4 0x9183934242a142a0)) = box17503_15_gram675_run24 := by decide +kernel

private theorem box17503_15_gram675_run : box17503_15_gram674_left.bind (run row17503Orientation.signs 28 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0215051a850a8918487a184a1a0818031) = box17503_15_gram675_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0215051a850a8918487a184a1a0818031 box17503_15_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0 box17503_15_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934242a142a021a0321021a942989276a28597a192a1 box17503_15_gram675_run16_eq (box17503_15_gram675_run24_eq)))

def box17503_15_gram675 : Tree 11 := .close 28 0x9183934242a142a021a0321021a942989276a28597a192a1a9819781938143814081a251725182a0215051a850a8918487a184a1a0818031
private theorem box17503_15_gram675_checked : box17503_15_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram674_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram675_run (by decide +kernel)

private def box17503_15_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram674_right.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram676_run0 : Option (Grid 11) := box17503_15_gram676_run0Rows.map Grid.ofRows
private theorem box17503_15_gram676_run0_eq : (box17503_15_gram674_right.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a851a850a89384918484a14381a0818031)) = box17503_15_gram676_run0 := by decide +kernel

private def box17503_15_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram676_run0.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a8))).map Grid.toRows)
private def box17503_15_gram676_run8 : Option (Grid 11) := box17503_15_gram676_run8Rows.map Grid.ofRows
private theorem box17503_15_gram676_run8_eq : (box17503_15_gram676_run0.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a8)) = box17503_15_gram676_run8 := by decide +kernel

private def box17503_15_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram676_run8.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram676_run16 : Option (Grid 11) := box17503_15_gram676_run16Rows.map Grid.ofRows
private theorem box17503_15_gram676_run16_eq : (box17503_15_gram676_run8.bind (run row17503Orientation.signs 8 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0)) = box17503_15_gram676_run16 := by decide +kernel

private def box17503_15_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram676_run16.bind (run row17503Orientation.signs 5 0x7296a285954392a182a0))).map Grid.toRows)
private def box17503_15_gram676_run24 : Option (Grid 11) := box17503_15_gram676_run24Rows.map Grid.ofRows
private theorem box17503_15_gram676_run24_eq : (box17503_15_gram676_run16.bind (run row17503Orientation.signs 5 0x7296a285954392a182a0)) = box17503_15_gram676_run24 := by decide +kernel

private theorem box17503_15_gram676_run : box17503_15_gram674_right.bind (run row17503Orientation.signs 29 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a851a850a89384918484a14381a0818031) = box17503_15_gram676_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a851a850a89384918484a14381a0818031 box17503_15_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a8 box17503_15_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0 box17503_15_gram676_run16_eq (box17503_15_gram676_run24_eq)))

private def box17503_15_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram676_run24 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram676_left : Option (Grid 11) := box17503_15_gram676_leftRows.map Grid.ofRows
private theorem box17503_15_gram676_left_eq : splitChild? row17503Orientation.signs box17503_15_gram676_run24 0 0 1 10 (96727131219248) false = box17503_15_gram676_left := by decide +kernel

private def box17503_15_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram676_run24 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram676_right : Option (Grid 11) := box17503_15_gram676_rightRows.map Grid.ofRows
private theorem box17503_15_gram676_right_eq : splitChild? row17503Orientation.signs box17503_15_gram676_run24 0 0 1 10 (96727131219248) true = box17503_15_gram676_right := by decide +kernel

private def box17503_15_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram676_left.bind (run row17503Orientation.signs 8 0x8094905292a1957121a0a94051a850a89276918490849762905275a184a192a172a140a1a981a08121a0))).map Grid.toRows)
private def box17503_15_gram677_run0 : Option (Grid 11) := box17503_15_gram677_run0Rows.map Grid.ofRows
private theorem box17503_15_gram677_run0_eq : (box17503_15_gram676_left.bind (run row17503Orientation.signs 8 0x8094905292a1957121a0a94051a850a89276918490849762905275a184a192a172a140a1a981a08121a0)) = box17503_15_gram677_run0 := by decide +kernel

private def box17503_15_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram677_run0.bind (run row17503Orientation.signs 8 0x8094905292a1957121a0a94051a850a892769184908497629052))).map Grid.toRows)
private def box17503_15_gram677_run8 : Option (Grid 11) := box17503_15_gram677_run8Rows.map Grid.ofRows
private theorem box17503_15_gram677_run8_eq : (box17503_15_gram677_run0.bind (run row17503Orientation.signs 8 0x8094905292a1957121a0a94051a850a892769184908497629052)) = box17503_15_gram677_run8 := by decide +kernel

private def box17503_15_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram677_run8.bind (run row17503Orientation.signs 5 0x8094905292a1957121a0))).map Grid.toRows)
private def box17503_15_gram677_run16 : Option (Grid 11) := box17503_15_gram677_run16Rows.map Grid.ofRows
private theorem box17503_15_gram677_run16_eq : (box17503_15_gram677_run8.bind (run row17503Orientation.signs 5 0x8094905292a1957121a0)) = box17503_15_gram677_run16 := by decide +kernel

private theorem box17503_15_gram677_run : box17503_15_gram676_left.bind (run row17503Orientation.signs 21 0x8094905292a1957121a0a94051a850a89276918490849762905275a184a192a172a140a1a981a08121a0) = box17503_15_gram677_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a1957121a0a94051a850a89276918490849762905275a184a192a172a140a1a981a08121a0 box17503_15_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1957121a0a94051a850a892769184908497629052 box17503_15_gram677_run8_eq (box17503_15_gram677_run16_eq))

def box17503_15_gram677 : Tree 11 := .close 21 0x8094905292a1957121a0a94051a850a89276918490849762905275a184a192a172a140a1a981a08121a0
private theorem box17503_15_gram677_checked : box17503_15_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram677_run (by decide +kernel)

private def box17503_15_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram676_right.bind (run row17503Orientation.signs 7 0x927697a1918484a192a172a1a981))).map Grid.toRows)
private def box17503_15_gram678_run0 : Option (Grid 11) := box17503_15_gram678_run0Rows.map Grid.ofRows
private theorem box17503_15_gram678_run0_eq : (box17503_15_gram676_right.bind (run row17503Orientation.signs 7 0x927697a1918484a192a172a1a981)) = box17503_15_gram678_run0 := by decide +kernel

private theorem box17503_15_gram678_run : box17503_15_gram676_right.bind (run row17503Orientation.signs 7 0x927697a1918484a192a172a1a981) = box17503_15_gram678_run0 :=
  box17503_15_gram678_run0_eq

def box17503_15_gram678 : Tree 11 := .close 7 0x927697a1918484a192a172a1a981
private theorem box17503_15_gram678_checked : box17503_15_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram676_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram678_run (by decide +kernel)

def box17503_15_gram676 : Tree 11 := .split 29 0x7296a285954392a182a021a053a8a285a32182a021a0a28582a0a28554a1a98193814381903182a091a851a850a89384918484a14381a0818031 1 10 (96727131219248) box17503_15_gram677 box17503_15_gram678
private theorem box17503_15_gram676_checked : box17503_15_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram674_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram676_run box17503_15_gram676_left_eq box17503_15_gram676_right_eq box17503_15_gram677_checked box17503_15_gram678_checked

def box17503_15_gram674 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (165292165390749) box17503_15_gram675 box17503_15_gram676
private theorem box17503_15_gram674_checked : box17503_15_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram670_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram674_run box17503_15_gram674_left_eq box17503_15_gram674_right_eq box17503_15_gram675_checked box17503_15_gram676_checked

def box17503_15_gram670 : Tree 11 := .split 3 0x51a4a083a381 8 10 (-90587810997658) box17503_15_gram671 box17503_15_gram674
private theorem box17503_15_gram670_checked : box17503_15_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram662_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram670_run box17503_15_gram670_left_eq box17503_15_gram670_right_eq box17503_15_gram671_checked box17503_15_gram674_checked

def box17503_15_gram662 : Tree 11 := .split 1 0x8031 1 10 (90587810997658) box17503_15_gram663 box17503_15_gram670
theorem box17503_15_gram662_checked : box17503_15_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram661_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram662_run box17503_15_gram662_left_eq box17503_15_gram662_right_eq box17503_15_gram663_checked box17503_15_gram670_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
