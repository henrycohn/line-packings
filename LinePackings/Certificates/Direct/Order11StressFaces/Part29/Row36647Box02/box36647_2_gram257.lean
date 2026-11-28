module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram256_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_2_gram257_run0 : Option (Grid 11) := box36647_2_gram257_run0Rows.map Grid.ofRows
private theorem box36647_2_gram257_run0_eq : (box36647_2_gram256_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_2_gram257_run0 := by decide +kernel

private theorem box36647_2_gram257_run : box36647_2_gram256_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_2_gram257_run0 :=
  box36647_2_gram257_run0_eq

private def box36647_2_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram257_run0 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram257_left : Option (Grid 11) := box36647_2_gram257_leftRows.map Grid.ofRows
private theorem box36647_2_gram257_left_eq : splitChild? row36647Orientation.signs box36647_2_gram257_run0 0 0 4 6 (-143861397634744) false = box36647_2_gram257_left := by decide +kernel

private def box36647_2_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram257_run0 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram257_right : Option (Grid 11) := box36647_2_gram257_rightRows.map Grid.ofRows
private theorem box36647_2_gram257_right_eq : splitChild? row36647Orientation.signs box36647_2_gram257_run0 0 0 4 6 (-143861397634744) true = box36647_2_gram257_right := by decide +kernel

private def box36647_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram257_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_2_gram258_run0 : Option (Grid 11) := box36647_2_gram258_run0Rows.map Grid.ofRows
private theorem box36647_2_gram258_run0_eq : (box36647_2_gram257_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_2_gram258_run0 := by decide +kernel

private theorem box36647_2_gram258_run : box36647_2_gram257_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_2_gram258_run0 :=
  box36647_2_gram258_run0_eq

private def box36647_2_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram258_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram258_left : Option (Grid 11) := box36647_2_gram258_leftRows.map Grid.ofRows
private theorem box36647_2_gram258_left_eq : splitChild? row36647Orientation.signs box36647_2_gram258_run0 0 0 5 6 (40569534647557) false = box36647_2_gram258_left := by decide +kernel

private def box36647_2_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram258_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram258_right : Option (Grid 11) := box36647_2_gram258_rightRows.map Grid.ofRows
private theorem box36647_2_gram258_right_eq : splitChild? row36647Orientation.signs box36647_2_gram258_run0 0 0 5 6 (40569534647557) true = box36647_2_gram258_right := by decide +kernel

private def box36647_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram258_left.bind (run row36647Orientation.signs 6 0x65a2a26565a261a5a2657652))).map Grid.toRows)
private def box36647_2_gram259_run0 : Option (Grid 11) := box36647_2_gram259_run0Rows.map Grid.ofRows
private theorem box36647_2_gram259_run0_eq : (box36647_2_gram258_left.bind (run row36647Orientation.signs 6 0x65a2a26565a261a5a2657652)) = box36647_2_gram259_run0 := by decide +kernel

private theorem box36647_2_gram259_run : box36647_2_gram258_left.bind (run row36647Orientation.signs 6 0x65a2a26565a261a5a2657652) = box36647_2_gram259_run0 :=
  box36647_2_gram259_run0_eq

private def box36647_2_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram259_run0 0 0 4 5 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram259_left : Option (Grid 11) := box36647_2_gram259_leftRows.map Grid.ofRows
private theorem box36647_2_gram259_left_eq : splitChild? row36647Orientation.signs box36647_2_gram259_run0 0 0 4 5 (118038431887946) false = box36647_2_gram259_left := by decide +kernel

private def box36647_2_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram259_run0 0 0 4 5 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram259_right : Option (Grid 11) := box36647_2_gram259_rightRows.map Grid.ofRows
private theorem box36647_2_gram259_right_eq : splitChild? row36647Orientation.signs box36647_2_gram259_run0 0 0 4 5 (118038431887946) true = box36647_2_gram259_right := by decide +kernel

private def box36647_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram259_left.bind (run row36647Orientation.signs 7 0x5461654161546451619491549564))).map Grid.toRows)
private def box36647_2_gram260_run0 : Option (Grid 11) := box36647_2_gram260_run0Rows.map Grid.ofRows
private theorem box36647_2_gram260_run0_eq : (box36647_2_gram259_left.bind (run row36647Orientation.signs 7 0x5461654161546451619491549564)) = box36647_2_gram260_run0 := by decide +kernel

private theorem box36647_2_gram260_run : box36647_2_gram259_left.bind (run row36647Orientation.signs 7 0x5461654161546451619491549564) = box36647_2_gram260_run0 :=
  box36647_2_gram260_run0_eq

def box36647_2_gram260 : Tree 11 := .close 7 0x5461654161546451619491549564
private theorem box36647_2_gram260_checked : box36647_2_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram259_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram260_run (by decide +kernel)

private def box36647_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram259_right.bind (run row36647Orientation.signs 6 0x61949154a062605274515041))).map Grid.toRows)
private def box36647_2_gram261_run0 : Option (Grid 11) := box36647_2_gram261_run0Rows.map Grid.ofRows
private theorem box36647_2_gram261_run0_eq : (box36647_2_gram259_right.bind (run row36647Orientation.signs 6 0x61949154a062605274515041)) = box36647_2_gram261_run0 := by decide +kernel

private theorem box36647_2_gram261_run : box36647_2_gram259_right.bind (run row36647Orientation.signs 6 0x61949154a062605274515041) = box36647_2_gram261_run0 :=
  box36647_2_gram261_run0_eq

private def box36647_2_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram261_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram261_left : Option (Grid 11) := box36647_2_gram261_leftRows.map Grid.ofRows
private theorem box36647_2_gram261_left_eq : splitChild? row36647Orientation.signs box36647_2_gram261_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram261_left := by decide +kernel

private def box36647_2_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram261_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram261_right : Option (Grid 11) := box36647_2_gram261_rightRows.map Grid.ofRows
private theorem box36647_2_gram261_right_eq : splitChild? row36647Orientation.signs box36647_2_gram261_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram261_right := by decide +kernel

private def box36647_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram261_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265a96482a642a6a4967496a46586947694))).map Grid.toRows)
private def box36647_2_gram262_run0 : Option (Grid 11) := box36647_2_gram262_run0Rows.map Grid.ofRows
private theorem box36647_2_gram262_run0_eq : (box36647_2_gram261_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265a96482a642a6a4967496a46586947694)) = box36647_2_gram262_run0 := by decide +kernel

private def box36647_2_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram262_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265))).map Grid.toRows)
private def box36647_2_gram262_run8 : Option (Grid 11) := box36647_2_gram262_run8Rows.map Grid.ofRows
private theorem box36647_2_gram262_run8_eq : (box36647_2_gram262_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265)) = box36647_2_gram262_run8 := by decide +kernel

private def box36647_2_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram262_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251))).map Grid.toRows)
private def box36647_2_gram262_run16 : Option (Grid 11) := box36647_2_gram262_run16Rows.map Grid.ofRows
private theorem box36647_2_gram262_run16_eq : (box36647_2_gram262_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251)) = box36647_2_gram262_run16 := by decide +kernel

private theorem box36647_2_gram262_run : box36647_2_gram261_left.bind (run row36647Orientation.signs 24 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265a96482a642a6a4967496a46586947694) = box36647_2_gram262_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265a96482a642a6a4967496a46586947694 box36647_2_gram262_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265 box36647_2_gram262_run8_eq (box36647_2_gram262_run16_eq))

def box36647_2_gram262 : Tree 11 := .close 24 0x40a8a08480738742a042704240a142514051215474925042425121a992a64265a96482a642a6a4967496a46586947694
private theorem box36647_2_gram262_checked : box36647_2_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram261_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram262_run (by decide +kernel)

private def box36647_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram261_right.bind (run row36647Orientation.signs 8 0x654254616451425142a621a6a46561949164))).map Grid.toRows)
private def box36647_2_gram263_run0 : Option (Grid 11) := box36647_2_gram263_run0Rows.map Grid.ofRows
private theorem box36647_2_gram263_run0_eq : (box36647_2_gram261_right.bind (run row36647Orientation.signs 8 0x654254616451425142a621a6a46561949164)) = box36647_2_gram263_run0 := by decide +kernel

private def box36647_2_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram263_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_2_gram263_run8 : Option (Grid 11) := box36647_2_gram263_run8Rows.map Grid.ofRows
private theorem box36647_2_gram263_run8_eq : (box36647_2_gram263_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_2_gram263_run8 := by decide +kernel

private theorem box36647_2_gram263_run : box36647_2_gram261_right.bind (run row36647Orientation.signs 9 0x654254616451425142a621a6a46561949164) = box36647_2_gram263_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654254616451425142a621a6a46561949164 box36647_2_gram263_run0_eq (box36647_2_gram263_run8_eq)

def box36647_2_gram263 : Tree 11 := .close 9 0x654254616451425142a621a6a46561949164
private theorem box36647_2_gram263_checked : box36647_2_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram261_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram263_run (by decide +kernel)

def box36647_2_gram261 : Tree 11 := .split 6 0x61949154a062605274515041 4 6 (-169684363381541) box36647_2_gram262 box36647_2_gram263
private theorem box36647_2_gram261_checked : box36647_2_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram259_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram261_run box36647_2_gram261_left_eq box36647_2_gram261_right_eq box36647_2_gram262_checked box36647_2_gram263_checked

def box36647_2_gram259 : Tree 11 := .split 6 0x65a2a26565a261a5a2657652 4 5 (118038431887946) box36647_2_gram260 box36647_2_gram261
private theorem box36647_2_gram259_checked : box36647_2_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram259_run box36647_2_gram259_left_eq box36647_2_gram259_right_eq box36647_2_gram260_checked box36647_2_gram261_checked

private def box36647_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram258_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_2_gram264_run0 : Option (Grid 11) := box36647_2_gram264_run0Rows.map Grid.ofRows
private theorem box36647_2_gram264_run0_eq : (box36647_2_gram258_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_2_gram264_run0 := by decide +kernel

private theorem box36647_2_gram264_run : box36647_2_gram258_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_2_gram264_run0 :=
  box36647_2_gram264_run0_eq

private def box36647_2_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram264_run0 0 0 4 5 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram264_left : Option (Grid 11) := box36647_2_gram264_leftRows.map Grid.ofRows
private theorem box36647_2_gram264_left_eq : splitChild? row36647Orientation.signs box36647_2_gram264_run0 0 0 4 5 (118038431887946) false = box36647_2_gram264_left := by decide +kernel

private def box36647_2_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram264_run0 0 0 4 5 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram264_right : Option (Grid 11) := box36647_2_gram264_rightRows.map Grid.ofRows
private theorem box36647_2_gram264_right_eq : splitChild? row36647Orientation.signs box36647_2_gram264_run0 0 0 4 5 (118038431887946) true = box36647_2_gram264_right := by decide +kernel

private def box36647_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram264_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_2_gram265_run0 : Option (Grid 11) := box36647_2_gram265_run0Rows.map Grid.ofRows
private theorem box36647_2_gram265_run0_eq : (box36647_2_gram264_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_2_gram265_run0 := by decide +kernel

private theorem box36647_2_gram265_run : box36647_2_gram264_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_2_gram265_run0 :=
  box36647_2_gram265_run0_eq

private def box36647_2_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram265_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram265_left : Option (Grid 11) := box36647_2_gram265_leftRows.map Grid.ofRows
private theorem box36647_2_gram265_left_eq : splitChild? row36647Orientation.signs box36647_2_gram265_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram265_left := by decide +kernel

private def box36647_2_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram265_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram265_right : Option (Grid 11) := box36647_2_gram265_rightRows.map Grid.ofRows
private theorem box36647_2_gram265_right_eq : splitChild? row36647Orientation.signs box36647_2_gram265_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram265_right := by decide +kernel

private def box36647_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram265_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_2_gram266_run0 : Option (Grid 11) := box36647_2_gram266_run0Rows.map Grid.ofRows
private theorem box36647_2_gram266_run0_eq : (box36647_2_gram265_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_2_gram266_run0 := by decide +kernel

private theorem box36647_2_gram266_run : box36647_2_gram265_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_2_gram266_run0 :=
  box36647_2_gram266_run0_eq

private def box36647_2_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram266_run0 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram266_left : Option (Grid 11) := box36647_2_gram266_leftRows.map Grid.ofRows
private theorem box36647_2_gram266_left_eq : splitChild? row36647Orientation.signs box36647_2_gram266_run0 0 0 5 6 (66392500394353) false = box36647_2_gram266_left := by decide +kernel

private def box36647_2_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram266_run0 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram266_right : Option (Grid 11) := box36647_2_gram266_rightRows.map Grid.ofRows
private theorem box36647_2_gram266_right_eq : splitChild? row36647Orientation.signs box36647_2_gram266_run0 0 0 5 6 (66392500394353) true = box36647_2_gram266_right := by decide +kernel

private def box36647_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram266_left.bind (run row36647Orientation.signs 8 0x21546152425121a642656194915442a661a5a4659564))).map Grid.toRows)
private def box36647_2_gram267_run0 : Option (Grid 11) := box36647_2_gram267_run0Rows.map Grid.ofRows
private theorem box36647_2_gram267_run0_eq : (box36647_2_gram266_left.bind (run row36647Orientation.signs 8 0x21546152425121a642656194915442a661a5a4659564)) = box36647_2_gram267_run0 := by decide +kernel

private def box36647_2_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram267_run0.bind (run row36647Orientation.signs 3 0x215461524251))).map Grid.toRows)
private def box36647_2_gram267_run8 : Option (Grid 11) := box36647_2_gram267_run8Rows.map Grid.ofRows
private theorem box36647_2_gram267_run8_eq : (box36647_2_gram267_run0.bind (run row36647Orientation.signs 3 0x215461524251)) = box36647_2_gram267_run8 := by decide +kernel

private theorem box36647_2_gram267_run : box36647_2_gram266_left.bind (run row36647Orientation.signs 11 0x21546152425121a642656194915442a661a5a4659564) = box36647_2_gram267_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x21546152425121a642656194915442a661a5a4659564 box36647_2_gram267_run0_eq (box36647_2_gram267_run8_eq)

private def box36647_2_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram267_run8 0 0 4 5 (105126949014548) false).map Grid.toRows)
private def box36647_2_gram267_left : Option (Grid 11) := box36647_2_gram267_leftRows.map Grid.ofRows
private theorem box36647_2_gram267_left_eq : splitChild? row36647Orientation.signs box36647_2_gram267_run8 0 0 4 5 (105126949014548) false = box36647_2_gram267_left := by decide +kernel

private def box36647_2_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram267_run8 0 0 4 5 (105126949014548) true).map Grid.toRows)
private def box36647_2_gram267_right : Option (Grid 11) := box36647_2_gram267_rightRows.map Grid.ofRows
private theorem box36647_2_gram267_right_eq : splitChild? row36647Orientation.signs box36647_2_gram267_run8 0 0 4 5 (105126949014548) true = box36647_2_gram267_right := by decide +kernel

private def box36647_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram267_left.bind (run row36647Orientation.signs 6 0x654161545462615265424251))).map Grid.toRows)
private def box36647_2_gram268_run0 : Option (Grid 11) := box36647_2_gram268_run0Rows.map Grid.ofRows
private theorem box36647_2_gram268_run0_eq : (box36647_2_gram267_left.bind (run row36647Orientation.signs 6 0x654161545462615265424251)) = box36647_2_gram268_run0 := by decide +kernel

private theorem box36647_2_gram268_run : box36647_2_gram267_left.bind (run row36647Orientation.signs 6 0x654161545462615265424251) = box36647_2_gram268_run0 :=
  box36647_2_gram268_run0_eq

def box36647_2_gram268 : Tree 11 := .close 6 0x654161545462615265424251
private theorem box36647_2_gram268_checked : box36647_2_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram267_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram268_run (by decide +kernel)

private def box36647_2_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram267_right.bind (run row36647Orientation.signs 8 0x516461545462615265426451426561544251))).map Grid.toRows)
private def box36647_2_gram269_run0 : Option (Grid 11) := box36647_2_gram269_run0Rows.map Grid.ofRows
private theorem box36647_2_gram269_run0_eq : (box36647_2_gram267_right.bind (run row36647Orientation.signs 8 0x516461545462615265426451426561544251)) = box36647_2_gram269_run0 := by decide +kernel

private def box36647_2_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram269_run0.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_2_gram269_run8 : Option (Grid 11) := box36647_2_gram269_run8Rows.map Grid.ofRows
private theorem box36647_2_gram269_run8_eq : (box36647_2_gram269_run0.bind (run row36647Orientation.signs 1 0x5164)) = box36647_2_gram269_run8 := by decide +kernel

private theorem box36647_2_gram269_run : box36647_2_gram267_right.bind (run row36647Orientation.signs 9 0x516461545462615265426451426561544251) = box36647_2_gram269_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x516461545462615265426451426561544251 box36647_2_gram269_run0_eq (box36647_2_gram269_run8_eq)

def box36647_2_gram269 : Tree 11 := .close 9 0x516461545462615265426451426561544251
private theorem box36647_2_gram269_checked : box36647_2_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram267_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram269_run (by decide +kernel)

def box36647_2_gram267 : Tree 11 := .split 11 0x21546152425121a642656194915442a661a5a4659564 4 5 (105126949014548) box36647_2_gram268 box36647_2_gram269
private theorem box36647_2_gram267_checked : box36647_2_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram266_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram267_run box36647_2_gram267_left_eq box36647_2_gram267_right_eq box36647_2_gram268_checked box36647_2_gram269_checked

private theorem box36647_2_gram270_run : box36647_2_gram266_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram266_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram266_right

private def box36647_2_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram266_right 0 0 5 6 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram270_left : Option (Grid 11) := box36647_2_gram270_leftRows.map Grid.ofRows
private theorem box36647_2_gram270_left_eq : splitChild? row36647Orientation.signs box36647_2_gram266_right 0 0 5 6 (79303983267751) false = box36647_2_gram270_left := by decide +kernel

private def box36647_2_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram266_right 0 0 5 6 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram270_right : Option (Grid 11) := box36647_2_gram270_rightRows.map Grid.ofRows
private theorem box36647_2_gram270_right_eq : splitChild? row36647Orientation.signs box36647_2_gram266_right 0 0 5 6 (79303983267751) true = box36647_2_gram270_right := by decide +kernel

private def box36647_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram270_left.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154a452425121a992a6a96442a6a465a265))).map Grid.toRows)
private def box36647_2_gram271_run0 : Option (Grid 11) := box36647_2_gram271_run0Rows.map Grid.ofRows
private theorem box36647_2_gram271_run0_eq : (box36647_2_gram270_left.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154a452425121a992a6a96442a6a465a265)) = box36647_2_gram271_run0 := by decide +kernel

private def box36647_2_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run0.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154))).map Grid.toRows)
private def box36647_2_gram271_run8 : Option (Grid 11) := box36647_2_gram271_run8Rows.map Grid.ofRows
private theorem box36647_2_gram271_run8_eq : (box36647_2_gram271_run0.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154)) = box36647_2_gram271_run8 := by decide +kernel

private def box36647_2_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run8.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120))).map Grid.toRows)
private def box36647_2_gram271_run16 : Option (Grid 11) := box36647_2_gram271_run16Rows.map Grid.ofRows
private theorem box36647_2_gram271_run16_eq : (box36647_2_gram271_run8.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120)) = box36647_2_gram271_run16 := by decide +kernel

private def box36647_2_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run16.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a9615461))).map Grid.toRows)
private def box36647_2_gram271_run24 : Option (Grid 11) := box36647_2_gram271_run24Rows.map Grid.ofRows
private theorem box36647_2_gram271_run24_eq : (box36647_2_gram271_run16.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a9615461)) = box36647_2_gram271_run24 := by decide +kernel

private def box36647_2_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run24.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a1652165))).map Grid.toRows)
private def box36647_2_gram271_run32 : Option (Grid 11) := box36647_2_gram271_run32Rows.map Grid.ofRows
private theorem box36647_2_gram271_run32_eq : (box36647_2_gram271_run24.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a1652165)) = box36647_2_gram271_run32 := by decide +kernel

private def box36647_2_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run32.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120))).map Grid.toRows)
private def box36647_2_gram271_run40 : Option (Grid 11) := box36647_2_gram271_run40Rows.map Grid.ofRows
private theorem box36647_2_gram271_run40_eq : (box36647_2_gram271_run32.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120)) = box36647_2_gram271_run40 := by decide +kernel

private def box36647_2_gram271_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run40.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a961))).map Grid.toRows)
private def box36647_2_gram271_run48 : Option (Grid 11) := box36647_2_gram271_run48Rows.map Grid.ofRows
private theorem box36647_2_gram271_run48_eq : (box36647_2_gram271_run40.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a961)) = box36647_2_gram271_run48 := by decide +kernel

private def box36647_2_gram271_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run48.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372))).map Grid.toRows)
private def box36647_2_gram271_run56 : Option (Grid 11) := box36647_2_gram271_run56Rows.map Grid.ofRows
private theorem box36647_2_gram271_run56_eq : (box36647_2_gram271_run48.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372)) = box36647_2_gram271_run56 := by decide +kernel

private def box36647_2_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run56.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a4))).map Grid.toRows)
private def box36647_2_gram271_run64 : Option (Grid 11) := box36647_2_gram271_run64Rows.map Grid.ofRows
private theorem box36647_2_gram271_run64_eq : (box36647_2_gram271_run56.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a4)) = box36647_2_gram271_run64 := by decide +kernel

private def box36647_2_gram271_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run64.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a5))).map Grid.toRows)
private def box36647_2_gram271_run72 : Option (Grid 11) := box36647_2_gram271_run72Rows.map Grid.ofRows
private theorem box36647_2_gram271_run72_eq : (box36647_2_gram271_run64.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a5)) = box36647_2_gram271_run72 := by decide +kernel

private def box36647_2_gram271_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run72.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a9615461))).map Grid.toRows)
private def box36647_2_gram271_run80 : Option (Grid 11) := box36647_2_gram271_run80Rows.map Grid.ofRows
private theorem box36647_2_gram271_run80_eq : (box36647_2_gram271_run72.bind (run row36647Orientation.signs 8 0x4073706374a2749243826372706260526542504263a17691a3914081a9615461)) = box36647_2_gram271_run80 := by decide +kernel

private def box36647_2_gram271_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram271_run80.bind (run row36647Orientation.signs 8 0x4073706374a274924382637270626052))).map Grid.toRows)
private def box36647_2_gram271_run88 : Option (Grid 11) := box36647_2_gram271_run88Rows.map Grid.ofRows
private theorem box36647_2_gram271_run88_eq : (box36647_2_gram271_run80.bind (run row36647Orientation.signs 8 0x4073706374a274924382637270626052)) = box36647_2_gram271_run88 := by decide +kernel

private theorem box36647_2_gram271_run : box36647_2_gram270_left.bind (run row36647Orientation.signs 96 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154a452425121a992a6a96442a6a465a265) = box36647_2_gram271_run88 :=
  run_from_eq row36647Orientation.signs 8 88 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154a452425121a992a6a96442a6a465a265 box36647_2_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 80 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154 box36647_2_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 72 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120 box36647_2_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 64 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a9615461 box36647_2_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 56 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a1652165 box36647_2_gram271_run32_eq (run_from_eq row36647Orientation.signs 8 48 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120 box36647_2_gram271_run40_eq (run_from_eq row36647Orientation.signs 8 40 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a961 box36647_2_gram271_run48_eq (run_from_eq row36647Orientation.signs 8 32 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372 box36647_2_gram271_run56_eq (run_from_eq row36647Orientation.signs 8 24 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a4 box36647_2_gram271_run64_eq (run_from_eq row36647Orientation.signs 8 16 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a5 box36647_2_gram271_run72_eq (run_from_eq row36647Orientation.signs 8 8 0x4073706374a2749243826372706260526542504263a17691a3914081a9615461 box36647_2_gram271_run80_eq (box36647_2_gram271_run88_eq)))))))))))

def box36647_2_gram271 : Tree 11 := .close 96 0x4073706374a2749243826372706260526542504263a17691a3914081a96154615021321081a943a8639782a642a676a572a57195a465a265a1652165806598a486a49564916482546154a792a3929372a462a452615260526542504293a1a96195615461645142514051854150213120321081a992a642a672a5a465a165216592a491a46154a792a452a742a96154616451a16592a491a46154a45261523120321042a62154a4524251312042a62154a452425121a992a6a96442a6a465a265
private theorem box36647_2_gram271_checked : box36647_2_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram271_run (by decide +kernel)

private def box36647_2_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram270_right.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6618481a9a96492a682a642a6a465a265))).map Grid.toRows)
private def box36647_2_gram272_run0 : Option (Grid 11) := box36647_2_gram272_run0Rows.map Grid.ofRows
private theorem box36647_2_gram272_run0_eq : (box36647_2_gram270_right.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6618481a9a96492a682a642a6a465a265)) = box36647_2_gram272_run0 := by decide +kernel

private def box36647_2_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run0.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6))).map Grid.toRows)
private def box36647_2_gram272_run8 : Option (Grid 11) := box36647_2_gram272_run8Rows.map Grid.ofRows
private theorem box36647_2_gram272_run8_eq : (box36647_2_gram272_run0.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6)) = box36647_2_gram272_run8 := by decide +kernel

private def box36647_2_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run8.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a961))).map Grid.toRows)
private def box36647_2_gram272_run16 : Option (Grid 11) := box36647_2_gram272_run16Rows.map Grid.ofRows
private theorem box36647_2_gram272_run16_eq : (box36647_2_gram272_run8.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a961)) = box36647_2_gram272_run16 := by decide +kernel

private def box36647_2_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run16.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561))).map Grid.toRows)
private def box36647_2_gram272_run24 : Option (Grid 11) := box36647_2_gram272_run24Rows.map Grid.ofRows
private theorem box36647_2_gram272_run24_eq : (box36647_2_gram272_run16.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561)) = box36647_2_gram272_run24 := by decide +kernel

private def box36647_2_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run24.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120))).map Grid.toRows)
private def box36647_2_gram272_run32 : Option (Grid 11) := box36647_2_gram272_run32Rows.map Grid.ofRows
private theorem box36647_2_gram272_run32_eq : (box36647_2_gram272_run24.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120)) = box36647_2_gram272_run32 := by decide +kernel

private def box36647_2_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run32.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120))).map Grid.toRows)
private def box36647_2_gram272_run40 : Option (Grid 11) := box36647_2_gram272_run40Rows.map Grid.ofRows
private theorem box36647_2_gram272_run40_eq : (box36647_2_gram272_run32.bind (run row36647Orientation.signs 8 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120)) = box36647_2_gram272_run40 := by decide +kernel

private def box36647_2_gram272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run40.bind (run row36647Orientation.signs 8 0xa165618491649154956186a5618491548542956131203210))).map Grid.toRows)
private def box36647_2_gram272_run48 : Option (Grid 11) := box36647_2_gram272_run48Rows.map Grid.ofRows
private theorem box36647_2_gram272_run48_eq : (box36647_2_gram272_run40.bind (run row36647Orientation.signs 8 0xa165618491649154956186a5618491548542956131203210)) = box36647_2_gram272_run48 := by decide +kernel

private def box36647_2_gram272_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_run48.bind (run row36647Orientation.signs 4 0xa165618491649154))).map Grid.toRows)
private def box36647_2_gram272_run56 : Option (Grid 11) := box36647_2_gram272_run56Rows.map Grid.ofRows
private theorem box36647_2_gram272_run56_eq : (box36647_2_gram272_run48.bind (run row36647Orientation.signs 4 0xa165618491649154)) = box36647_2_gram272_run56 := by decide +kernel

private theorem box36647_2_gram272_run : box36647_2_gram270_right.bind (run row36647Orientation.signs 60 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6618481a9a96492a682a642a6a465a265) = box36647_2_gram272_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6618481a9a96492a682a642a6a465a265 box36647_2_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6 box36647_2_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a961 box36647_2_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561 box36647_2_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120 box36647_2_gram272_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120 box36647_2_gram272_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa165618491649154956186a5618491548542956131203210 box36647_2_gram272_run48_eq (box36647_2_gram272_run56_eq)))))))

private def box36647_2_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram272_run56 0 0 4 5 (105126949014548) false).map Grid.toRows)
private def box36647_2_gram272_left : Option (Grid 11) := box36647_2_gram272_leftRows.map Grid.ofRows
private theorem box36647_2_gram272_left_eq : splitChild? row36647Orientation.signs box36647_2_gram272_run56 0 0 4 5 (105126949014548) false = box36647_2_gram272_left := by decide +kernel

private def box36647_2_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram272_run56 0 0 4 5 (105126949014548) true).map Grid.toRows)
private def box36647_2_gram272_right : Option (Grid 11) := box36647_2_gram272_rightRows.map Grid.ofRows
private theorem box36647_2_gram272_right_eq : splitChild? row36647Orientation.signs box36647_2_gram272_run56 0 0 4 5 (105126949014548) true = box36647_2_gram272_right := by decide +kernel

private def box36647_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_left.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462645293a192a1a9619561425131203210))).map Grid.toRows)
private def box36647_2_gram273_run0 : Option (Grid 11) := box36647_2_gram273_run0Rows.map Grid.ofRows
private theorem box36647_2_gram273_run0_eq : (box36647_2_gram272_left.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462645293a192a1a9619561425131203210)) = box36647_2_gram273_run0 := by decide +kernel

private def box36647_2_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram273_run0.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462))).map Grid.toRows)
private def box36647_2_gram273_run8 : Option (Grid 11) := box36647_2_gram273_run8Rows.map Grid.ofRows
private theorem box36647_2_gram273_run8_eq : (box36647_2_gram273_run0.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462)) = box36647_2_gram273_run8 := by decide +kernel

private def box36647_2_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram273_run8.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465))).map Grid.toRows)
private def box36647_2_gram273_run16 : Option (Grid 11) := box36647_2_gram273_run16Rows.map Grid.ofRows
private theorem box36647_2_gram273_run16_eq : (box36647_2_gram273_run8.bind (run row36647Orientation.signs 8 0x534243a1a3914381a4613120321081a95397319742a621a67195a465)) = box36647_2_gram273_run16 := by decide +kernel

private def box36647_2_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram273_run16.bind (run row36647Orientation.signs 6 0x534243a1a3914381a4613120))).map Grid.toRows)
private def box36647_2_gram273_run24 : Option (Grid 11) := box36647_2_gram273_run24Rows.map Grid.ofRows
private theorem box36647_2_gram273_run24_eq : (box36647_2_gram273_run16.bind (run row36647Orientation.signs 6 0x534243a1a3914381a4613120)) = box36647_2_gram273_run24 := by decide +kernel

private theorem box36647_2_gram273_run : box36647_2_gram272_left.bind (run row36647Orientation.signs 30 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462645293a192a1a9619561425131203210) = box36647_2_gram273_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462645293a192a1a9619561425131203210 box36647_2_gram273_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462 box36647_2_gram273_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x534243a1a3914381a4613120321081a95397319742a621a67195a465 box36647_2_gram273_run16_eq (box36647_2_gram273_run24_eq)))

def box36647_2_gram273 : Tree 11 := .close 30 0x534243a1a3914381a4613120321081a95397319742a621a67195a465a16598a495649164915461549562a462645293a192a1a9619561425131203210
private theorem box36647_2_gram273_checked : box36647_2_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram272_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram273_run (by decide +kernel)

private def box36647_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram272_right.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a392956293a192a18691a391a961956142518541))).map Grid.toRows)
private def box36647_2_gram274_run0 : Option (Grid 11) := box36647_2_gram274_run0Rows.map Grid.ofRows
private theorem box36647_2_gram274_run0_eq : (box36647_2_gram272_right.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a392956293a192a18691a391a961956142518541)) = box36647_2_gram274_run0 := by decide +kernel

private def box36647_2_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram274_run0.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a3929562))).map Grid.toRows)
private def box36647_2_gram274_run8 : Option (Grid 11) := box36647_2_gram274_run8Rows.map Grid.ofRows
private theorem box36647_2_gram274_run8_eq : (box36647_2_gram274_run0.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a3929562)) = box36647_2_gram274_run8 := by decide +kernel

private def box36647_2_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram274_run8.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8))).map Grid.toRows)
private def box36647_2_gram274_run16 : Option (Grid 11) := box36647_2_gram274_run16Rows.map Grid.ofRows
private theorem box36647_2_gram274_run16_eq : (box36647_2_gram274_run8.bind (run row36647Orientation.signs 8 0x3210329772a5935431544382a791a96143a8)) = box36647_2_gram274_run16 := by decide +kernel

private def box36647_2_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram274_run16.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_2_gram274_run24 : Option (Grid 11) := box36647_2_gram274_run24Rows.map Grid.ofRows
private theorem box36647_2_gram274_run24_eq : (box36647_2_gram274_run16.bind (run row36647Orientation.signs 1 0x3210)) = box36647_2_gram274_run24 := by decide +kernel

private theorem box36647_2_gram274_run : box36647_2_gram272_right.bind (run row36647Orientation.signs 25 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a392956293a192a18691a391a961956142518541) = box36647_2_gram274_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a392956293a192a18691a391a961956142518541 box36647_2_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a3929562 box36647_2_gram274_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x3210329772a5935431544382a791a96143a8 box36647_2_gram274_run16_eq (box36647_2_gram274_run24_eq)))

def box36647_2_gram274 : Tree 11 := .close 25 0x3210329772a5935431544382a791a96143a8539782a66184825491547154a392956293a192a18691a391a961956142518541
private theorem box36647_2_gram274_checked : box36647_2_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram272_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram274_run (by decide +kernel)

def box36647_2_gram272 : Tree 11 := .split 60 0xa165618491649154956186a561849154854295613120321081a982a686a561849154854295613120321081a982a6a1656184915495613120321081a986a5915498428542a9619561312061848254854181a991549562a96192a491a4a452615242512154425121a6618481a9a96492a682a642a6a465a265 4 5 (105126949014548) box36647_2_gram273 box36647_2_gram274
private theorem box36647_2_gram272_checked : box36647_2_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram272_run box36647_2_gram272_left_eq box36647_2_gram272_right_eq box36647_2_gram273_checked box36647_2_gram274_checked

def box36647_2_gram270 : Tree 11 := .split 0 0x0 5 6 (79303983267751) box36647_2_gram271 box36647_2_gram272
private theorem box36647_2_gram270_checked : box36647_2_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram266_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram270_run box36647_2_gram270_left_eq box36647_2_gram270_right_eq box36647_2_gram271_checked box36647_2_gram272_checked

def box36647_2_gram266 : Tree 11 := .split 3 0x9864a4968694 5 6 (66392500394353) box36647_2_gram267 box36647_2_gram270
private theorem box36647_2_gram266_checked : box36647_2_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram265_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram266_run box36647_2_gram266_left_eq box36647_2_gram266_right_eq box36647_2_gram267_checked box36647_2_gram270_checked

private def box36647_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram265_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564))).map Grid.toRows)
private def box36647_2_gram275_run0 : Option (Grid 11) := box36647_2_gram275_run0Rows.map Grid.ofRows
private theorem box36647_2_gram275_run0_eq : (box36647_2_gram265_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564)) = box36647_2_gram275_run0 := by decide +kernel

private theorem box36647_2_gram275_run : box36647_2_gram265_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564) = box36647_2_gram275_run0 :=
  box36647_2_gram275_run0_eq

private def box36647_2_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram275_run0 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram275_left : Option (Grid 11) := box36647_2_gram275_leftRows.map Grid.ofRows
private theorem box36647_2_gram275_left_eq : splitChild? row36647Orientation.signs box36647_2_gram275_run0 0 0 5 6 (66392500394353) false = box36647_2_gram275_left := by decide +kernel

private def box36647_2_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram275_run0 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram275_right : Option (Grid 11) := box36647_2_gram275_rightRows.map Grid.ofRows
private theorem box36647_2_gram275_right_eq : splitChild? row36647Orientation.signs box36647_2_gram275_run0 0 0 5 6 (66392500394353) true = box36647_2_gram275_right := by decide +kernel

private def box36647_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram275_left.bind (run row36647Orientation.signs 3 0x615461526542))).map Grid.toRows)
private def box36647_2_gram276_run0 : Option (Grid 11) := box36647_2_gram276_run0Rows.map Grid.ofRows
private theorem box36647_2_gram276_run0_eq : (box36647_2_gram275_left.bind (run row36647Orientation.signs 3 0x615461526542)) = box36647_2_gram276_run0 := by decide +kernel

private theorem box36647_2_gram276_run : box36647_2_gram275_left.bind (run row36647Orientation.signs 3 0x615461526542) = box36647_2_gram276_run0 :=
  box36647_2_gram276_run0_eq

def box36647_2_gram276 : Tree 11 := .close 3 0x615461526542
private theorem box36647_2_gram276_checked : box36647_2_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram275_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram276_run (by decide +kernel)

private def box36647_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram275_right.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_2_gram277_run0 : Option (Grid 11) := box36647_2_gram277_run0Rows.map Grid.ofRows
private theorem box36647_2_gram277_run0_eq : (box36647_2_gram275_right.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_2_gram277_run0 := by decide +kernel

private theorem box36647_2_gram277_run : box36647_2_gram275_right.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_2_gram277_run0 :=
  box36647_2_gram277_run0_eq

def box36647_2_gram277 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_2_gram277_checked : box36647_2_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram275_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram277_run (by decide +kernel)

def box36647_2_gram275 : Tree 11 := .split 7 0x425121a661949154615242a69564 5 6 (66392500394353) box36647_2_gram276 box36647_2_gram277
private theorem box36647_2_gram275_checked : box36647_2_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram265_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram275_run box36647_2_gram275_left_eq box36647_2_gram275_right_eq box36647_2_gram276_checked box36647_2_gram277_checked

def box36647_2_gram265 : Tree 11 := .split 1 0x9154 4 6 (-169684363381541) box36647_2_gram266 box36647_2_gram275
private theorem box36647_2_gram265_checked : box36647_2_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram264_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram265_run box36647_2_gram265_left_eq box36647_2_gram265_right_eq box36647_2_gram266_checked box36647_2_gram275_checked

private def box36647_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram264_right.bind (run row36647Orientation.signs 7 0x6152215091547154a45174515041))).map Grid.toRows)
private def box36647_2_gram278_run0 : Option (Grid 11) := box36647_2_gram278_run0Rows.map Grid.ofRows
private theorem box36647_2_gram278_run0_eq : (box36647_2_gram264_right.bind (run row36647Orientation.signs 7 0x6152215091547154a45174515041)) = box36647_2_gram278_run0 := by decide +kernel

private theorem box36647_2_gram278_run : box36647_2_gram264_right.bind (run row36647Orientation.signs 7 0x6152215091547154a45174515041) = box36647_2_gram278_run0 :=
  box36647_2_gram278_run0_eq

private def box36647_2_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram278_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram278_left : Option (Grid 11) := box36647_2_gram278_leftRows.map Grid.ofRows
private theorem box36647_2_gram278_left_eq : splitChild? row36647Orientation.signs box36647_2_gram278_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram278_left := by decide +kernel

private def box36647_2_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram278_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram278_right : Option (Grid 11) := box36647_2_gram278_rightRows.map Grid.ofRows
private theorem box36647_2_gram278_right_eq : splitChild? row36647Orientation.signs box36647_2_gram278_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram278_right := by decide +kernel

private def box36647_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram278_left.bind (run row36647Orientation.signs 8 0x81a995a6a96121a6618481a9a961615221a6618481a9a964986482a6a4968694))).map Grid.toRows)
private def box36647_2_gram279_run0 : Option (Grid 11) := box36647_2_gram279_run0Rows.map Grid.ofRows
private theorem box36647_2_gram279_run0_eq : (box36647_2_gram278_left.bind (run row36647Orientation.signs 8 0x81a995a6a96121a6618481a9a961615221a6618481a9a964986482a6a4968694)) = box36647_2_gram279_run0 := by decide +kernel

private def box36647_2_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram279_run0.bind (run row36647Orientation.signs 8 0x81a995a6a96121a6618481a9a9616152))).map Grid.toRows)
private def box36647_2_gram279_run8 : Option (Grid 11) := box36647_2_gram279_run8Rows.map Grid.ofRows
private theorem box36647_2_gram279_run8_eq : (box36647_2_gram279_run0.bind (run row36647Orientation.signs 8 0x81a995a6a96121a6618481a9a9616152)) = box36647_2_gram279_run8 := by decide +kernel

private theorem box36647_2_gram279_run : box36647_2_gram278_left.bind (run row36647Orientation.signs 16 0x81a995a6a96121a6618481a9a961615221a6618481a9a964986482a6a4968694) = box36647_2_gram279_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x81a995a6a96121a6618481a9a961615221a6618481a9a964986482a6a4968694 box36647_2_gram279_run0_eq (box36647_2_gram279_run8_eq)

private def box36647_2_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram279_run8 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram279_left : Option (Grid 11) := box36647_2_gram279_leftRows.map Grid.ofRows
private theorem box36647_2_gram279_left_eq : splitChild? row36647Orientation.signs box36647_2_gram279_run8 0 0 5 6 (66392500394353) false = box36647_2_gram279_left := by decide +kernel

private def box36647_2_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram279_run8 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram279_right : Option (Grid 11) := box36647_2_gram279_rightRows.map Grid.ofRows
private theorem box36647_2_gram279_right_eq : splitChild? row36647Orientation.signs box36647_2_gram279_run8 0 0 5 6 (66392500394353) true = box36647_2_gram279_right := by decide +kernel

private def box36647_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram279_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_2_gram280_run0 : Option (Grid 11) := box36647_2_gram280_run0Rows.map Grid.ofRows
private theorem box36647_2_gram280_run0_eq : (box36647_2_gram279_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_2_gram280_run0 := by decide +kernel

private theorem box36647_2_gram280_run : box36647_2_gram279_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_2_gram280_run0 :=
  box36647_2_gram280_run0_eq

private def box36647_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram280_run0 0 0 4 5 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram280_left : Option (Grid 11) := box36647_2_gram280_leftRows.map Grid.ofRows
private theorem box36647_2_gram280_left_eq : splitChild? row36647Orientation.signs box36647_2_gram280_run0 0 0 4 5 (130949914761344) false = box36647_2_gram280_left := by decide +kernel

private def box36647_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram280_run0 0 0 4 5 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram280_right : Option (Grid 11) := box36647_2_gram280_rightRows.map Grid.ofRows
private theorem box36647_2_gram280_right_eq : splitChild? row36647Orientation.signs box36647_2_gram280_run0 0 0 4 5 (130949914761344) true = box36647_2_gram280_right := by decide +kernel

private def box36647_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram280_left.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a46521659864a961645182549154615442518541))).map Grid.toRows)
private def box36647_2_gram281_run0 : Option (Grid 11) := box36647_2_gram281_run0Rows.map Grid.ofRows
private theorem box36647_2_gram281_run0_eq : (box36647_2_gram280_left.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a46521659864a961645182549154615442518541)) = box36647_2_gram281_run0 := by decide +kernel

private def box36647_2_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram281_run0.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a4652165))).map Grid.toRows)
private def box36647_2_gram281_run8 : Option (Grid 11) := box36647_2_gram281_run8Rows.map Grid.ofRows
private theorem box36647_2_gram281_run8_eq : (box36647_2_gram281_run0.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a4652165)) = box36647_2_gram281_run8 := by decide +kernel

private def box36647_2_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram281_run8.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a9))).map Grid.toRows)
private def box36647_2_gram281_run16 : Option (Grid 11) := box36647_2_gram281_run16Rows.map Grid.ofRows
private theorem box36647_2_gram281_run16_eq : (box36647_2_gram281_run8.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a9)) = box36647_2_gram281_run16 := by decide +kernel

private def box36647_2_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram281_run16.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a9984250424051))).map Grid.toRows)
private def box36647_2_gram281_run24 : Option (Grid 11) := box36647_2_gram281_run24Rows.map Grid.ofRows
private theorem box36647_2_gram281_run24_eq : (box36647_2_gram281_run16.bind (run row36647Orientation.signs 8 0x97547492745171209564708387929842804270424051804182a998425042405182a9984250424051)) = box36647_2_gram281_run24 := by decide +kernel

private def box36647_2_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram281_run24.bind (run row36647Orientation.signs 8 0x975474927451712095647083879298428042704240518041))).map Grid.toRows)
private def box36647_2_gram281_run32 : Option (Grid 11) := box36647_2_gram281_run32Rows.map Grid.ofRows
private theorem box36647_2_gram281_run32_eq : (box36647_2_gram281_run24.bind (run row36647Orientation.signs 8 0x975474927451712095647083879298428042704240518041)) = box36647_2_gram281_run32 := by decide +kernel

private def box36647_2_gram281_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram281_run32.bind (run row36647Orientation.signs 4 0x9754749274517120))).map Grid.toRows)
private def box36647_2_gram281_run40 : Option (Grid 11) := box36647_2_gram281_run40Rows.map Grid.ofRows
private theorem box36647_2_gram281_run40_eq : (box36647_2_gram281_run32.bind (run row36647Orientation.signs 4 0x9754749274517120)) = box36647_2_gram281_run40 := by decide +kernel

private theorem box36647_2_gram281_run : box36647_2_gram280_left.bind (run row36647Orientation.signs 44 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a46521659864a961645182549154615442518541) = box36647_2_gram281_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a46521659864a961645182549154615442518541 box36647_2_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a4652165 box36647_2_gram281_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a9 box36647_2_gram281_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x97547492745171209564708387929842804270424051804182a998425042405182a9984250424051 box36647_2_gram281_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x975474927451712095647083879298428042704240518041 box36647_2_gram281_run32_eq (box36647_2_gram281_run40_eq)))))

def box36647_2_gram281 : Tree 11 := .close 44 0x97547492745171209564708387929842804270424051804182a998425042405182a998425042405182a981a998425042a9614051502182a942656154984282a992a642a6a46521659864a961645182549154615442518541
private theorem box36647_2_gram281_checked : box36647_2_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram280_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram281_run (by decide +kernel)

private def box36647_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram280_right.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6216576946184865491547154a4517451))).map Grid.toRows)
private def box36647_2_gram282_run0 : Option (Grid 11) := box36647_2_gram282_run0Rows.map Grid.ofRows
private theorem box36647_2_gram282_run0_eq : (box36647_2_gram280_right.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6216576946184865491547154a4517451)) = box36647_2_gram282_run0 := by decide +kernel

private def box36647_2_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram282_run0.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6))).map Grid.toRows)
private def box36647_2_gram282_run8 : Option (Grid 11) := box36647_2_gram282_run8Rows.map Grid.ofRows
private theorem box36647_2_gram282_run8_eq : (box36647_2_gram282_run0.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6)) = box36647_2_gram282_run8 := by decide +kernel

private def box36647_2_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram282_run8.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165))).map Grid.toRows)
private def box36647_2_gram282_run16 : Option (Grid 11) := box36647_2_gram282_run16Rows.map Grid.ofRows
private theorem box36647_2_gram282_run16_eq : (box36647_2_gram282_run8.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165)) = box36647_2_gram282_run16 := by decide +kernel

private def box36647_2_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram282_run16.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154))).map Grid.toRows)
private def box36647_2_gram282_run24 : Option (Grid 11) := box36647_2_gram282_run24Rows.map Grid.ofRows
private theorem box36647_2_gram282_run24_eq : (box36647_2_gram282_run16.bind (run row36647Orientation.signs 8 0x43824372321082a9319792a642a6a4757154)) = box36647_2_gram282_run24 := by decide +kernel

private def box36647_2_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram282_run24.bind (run row36647Orientation.signs 1 0x4382))).map Grid.toRows)
private def box36647_2_gram282_run32 : Option (Grid 11) := box36647_2_gram282_run32Rows.map Grid.ofRows
private theorem box36647_2_gram282_run32_eq : (box36647_2_gram282_run24.bind (run row36647Orientation.signs 1 0x4382)) = box36647_2_gram282_run32 := by decide +kernel

private theorem box36647_2_gram282_run : box36647_2_gram280_right.bind (run row36647Orientation.signs 33 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6216576946184865491547154a4517451) = box36647_2_gram282_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6216576946184865491547154a4517451 box36647_2_gram282_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6 box36647_2_gram282_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165 box36647_2_gram282_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x43824372321082a9319792a642a6a4757154 box36647_2_gram282_run24_eq (box36647_2_gram282_run32_eq))))

def box36647_2_gram282 : Tree 11 := .close 33 0x43824372321082a9319792a642a6a4757154749293a1a9613120321092a674962165825461547691a96142513120321042a6216576946184865491547154a4517451
private theorem box36647_2_gram282_checked : box36647_2_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram280_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram282_run (by decide +kernel)

def box36647_2_gram280 : Tree 11 := .split 2 0xa2656152 4 5 (130949914761344) box36647_2_gram281 box36647_2_gram282
private theorem box36647_2_gram280_checked : box36647_2_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram279_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram280_run box36647_2_gram280_left_eq box36647_2_gram280_right_eq box36647_2_gram281_checked box36647_2_gram282_checked

private def box36647_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram279_right.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a961956192a642a6a26521656184986486546152))).map Grid.toRows)
private def box36647_2_gram283_run0 : Option (Grid 11) := box36647_2_gram283_run0Rows.map Grid.ofRows
private theorem box36647_2_gram283_run0_eq : (box36647_2_gram279_right.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a961956192a642a6a26521656184986486546152)) = box36647_2_gram283_run0 := by decide +kernel

private def box36647_2_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_run0.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a9619561))).map Grid.toRows)
private def box36647_2_gram283_run8 : Option (Grid 11) := box36647_2_gram283_run8Rows.map Grid.ofRows
private theorem box36647_2_gram283_run8_eq : (box36647_2_gram283_run0.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a9619561)) = box36647_2_gram283_run8 := by decide +kernel

private def box36647_2_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_run8.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164))).map Grid.toRows)
private def box36647_2_gram283_run16 : Option (Grid 11) := box36647_2_gram283_run16Rows.map Grid.ofRows
private theorem box36647_2_gram283_run16_eq : (box36647_2_gram283_run8.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164)) = box36647_2_gram283_run16 := by decide +kernel

private def box36647_2_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_run16.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a9613120321021656184))).map Grid.toRows)
private def box36647_2_gram283_run24 : Option (Grid 11) := box36647_2_gram283_run24Rows.map Grid.ofRows
private theorem box36647_2_gram283_run24_eq : (box36647_2_gram283_run16.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6216561848691a9613120321021656184)) = box36647_2_gram283_run24 := by decide +kernel

private def box36647_2_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_run24.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6))).map Grid.toRows)
private def box36647_2_gram283_run32 : Option (Grid 11) := box36647_2_gram283_run32Rows.map Grid.ofRows
private theorem box36647_2_gram283_run32_eq : (box36647_2_gram283_run24.bind (run row36647Orientation.signs 8 0x937272a5a791a96195613120321095a6)) = box36647_2_gram283_run32 := by decide +kernel

private theorem box36647_2_gram283_run : box36647_2_gram279_right.bind (run row36647Orientation.signs 40 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a961956192a642a6a26521656184986486546152) = box36647_2_gram283_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a961956192a642a6a26521656184986486546152 box36647_2_gram283_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a9619561 box36647_2_gram283_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164 box36647_2_gram283_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x937272a5a791a96195613120321095a6216561848691a9613120321021656184 box36647_2_gram283_run24_eq (box36647_2_gram283_run32_eq))))

private def box36647_2_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram283_run32 0 0 4 5 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram283_left : Option (Grid 11) := box36647_2_gram283_leftRows.map Grid.ofRows
private theorem box36647_2_gram283_left_eq : splitChild? row36647Orientation.signs box36647_2_gram283_run32 0 0 4 5 (130949914761344) false = box36647_2_gram283_left := by decide +kernel

private def box36647_2_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram283_run32 0 0 4 5 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram283_right : Option (Grid 11) := box36647_2_gram283_rightRows.map Grid.ofRows
private theorem box36647_2_gram283_right_eq : splitChild? row36647Orientation.signs box36647_2_gram283_run32 0 0 4 5 (130949914761344) true = box36647_2_gram283_right := by decide +kernel

private def box36647_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_left.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a9619561854181a97694825491547154745242518541))).map Grid.toRows)
private def box36647_2_gram284_run0 : Option (Grid 11) := box36647_2_gram284_run0Rows.map Grid.ofRows
private theorem box36647_2_gram284_run0_eq : (box36647_2_gram283_left.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a9619561854181a97694825491547154745242518541)) = box36647_2_gram284_run0 := by decide +kernel

private def box36647_2_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram284_run0.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a96195618541))).map Grid.toRows)
private def box36647_2_gram284_run8 : Option (Grid 11) := box36647_2_gram284_run8Rows.map Grid.ofRows
private theorem box36647_2_gram284_run8_eq : (box36647_2_gram284_run0.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a96195618541)) = box36647_2_gram284_run8 := by decide +kernel

private def box36647_2_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram284_run8.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a5))).map Grid.toRows)
private def box36647_2_gram284_run16 : Option (Grid 11) := box36647_2_gram284_run16Rows.map Grid.ofRows
private theorem box36647_2_gram284_run16_eq : (box36647_2_gram284_run8.bind (run row36647Orientation.signs 8 0x873232103197715474927452874293a182a67496927686a576a5)) = box36647_2_gram284_run16 := by decide +kernel

private def box36647_2_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram284_run16.bind (run row36647Orientation.signs 5 0x87323210319771547492))).map Grid.toRows)
private def box36647_2_gram284_run24 : Option (Grid 11) := box36647_2_gram284_run24Rows.map Grid.ofRows
private theorem box36647_2_gram284_run24_eq : (box36647_2_gram284_run16.bind (run row36647Orientation.signs 5 0x87323210319771547492)) = box36647_2_gram284_run24 := by decide +kernel

private theorem box36647_2_gram284_run : box36647_2_gram283_left.bind (run row36647Orientation.signs 29 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a9619561854181a97694825491547154745242518541) = box36647_2_gram284_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a9619561854181a97694825491547154745242518541 box36647_2_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a96195618541 box36647_2_gram284_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x873232103197715474927452874293a182a67496927686a576a5 box36647_2_gram284_run16_eq (box36647_2_gram284_run24_eq)))

def box36647_2_gram284 : Tree 11 := .close 29 0x873232103197715474927452874293a182a67496927686a576a572a59154a79186917691a9619561854181a97694825491547154745242518541
private theorem box36647_2_gram284_checked : box36647_2_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram283_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram284_run (by decide +kernel)

private def box36647_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram283_right.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051854181a9769491547154745250424251))).map Grid.toRows)
private def box36647_2_gram285_run0 : Option (Grid 11) := box36647_2_gram285_run0Rows.map Grid.ofRows
private theorem box36647_2_gram285_run0_eq : (box36647_2_gram283_right.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051854181a9769491547154745250424251)) = box36647_2_gram285_run0 := by decide +kernel

private def box36647_2_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram285_run0.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051))).map Grid.toRows)
private def box36647_2_gram285_run8 : Option (Grid 11) := box36647_2_gram285_run8Rows.map Grid.ofRows
private theorem box36647_2_gram285_run8_eq : (box36647_2_gram285_run0.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051)) = box36647_2_gram285_run8 := by decide +kernel

private def box36647_2_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram285_run8.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a5))).map Grid.toRows)
private def box36647_2_gram285_run16 : Option (Grid 11) := box36647_2_gram285_run16Rows.map Grid.ofRows
private theorem box36647_2_gram285_run16_eq : (box36647_2_gram285_run8.bind (run row36647Orientation.signs 8 0x749274828732324043a882a67496927676a5)) = box36647_2_gram285_run16 := by decide +kernel

private def box36647_2_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram285_run16.bind (run row36647Orientation.signs 1 0x7492))).map Grid.toRows)
private def box36647_2_gram285_run24 : Option (Grid 11) := box36647_2_gram285_run24Rows.map Grid.ofRows
private theorem box36647_2_gram285_run24_eq : (box36647_2_gram285_run16.bind (run row36647Orientation.signs 1 0x7492)) = box36647_2_gram285_run24 := by decide +kernel

private theorem box36647_2_gram285_run : box36647_2_gram283_right.bind (run row36647Orientation.signs 25 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051854181a9769491547154745250424251) = box36647_2_gram285_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051854181a9769491547154745250424251 box36647_2_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051 box36647_2_gram285_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x749274828732324043a882a67496927676a5 box36647_2_gram285_run16_eq (box36647_2_gram285_run24_eq)))

def box36647_2_gram285 : Tree 11 := .close 25 0x749274828732324043a882a67496927676a572a58254a79186917691a391a9614051854181a9769491547154745250424251
private theorem box36647_2_gram285_checked : box36647_2_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram283_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram285_run (by decide +kernel)

def box36647_2_gram283 : Tree 11 := .split 40 0x937272a5a791a96195613120321095a6216561848691a961312032102165618498649164869131206184986486919164915495619154956195a69154a961956192a642a6a26521656184986486546152 4 5 (130949914761344) box36647_2_gram284 box36647_2_gram285
private theorem box36647_2_gram283_checked : box36647_2_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram279_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram283_run box36647_2_gram283_left_eq box36647_2_gram283_right_eq box36647_2_gram284_checked box36647_2_gram285_checked

def box36647_2_gram279 : Tree 11 := .split 16 0x81a995a6a96121a6618481a9a961615221a6618481a9a964986482a6a4968694 5 6 (66392500394353) box36647_2_gram280 box36647_2_gram283
private theorem box36647_2_gram279_checked : box36647_2_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram278_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram279_run box36647_2_gram279_left_eq box36647_2_gram279_right_eq box36647_2_gram280_checked box36647_2_gram283_checked

private def box36647_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram278_right.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a96121a6615242a621a676946194a9649864))).map Grid.toRows)
private def box36647_2_gram286_run0 : Option (Grid 11) := box36647_2_gram286_run0Rows.map Grid.ofRows
private theorem box36647_2_gram286_run0_eq : (box36647_2_gram278_right.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a96121a6615242a621a676946194a9649864)) = box36647_2_gram286_run0 := by decide +kernel

private def box36647_2_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run0.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a961))).map Grid.toRows)
private def box36647_2_gram286_run8 : Option (Grid 11) := box36647_2_gram286_run8Rows.map Grid.ofRows
private theorem box36647_2_gram286_run8_eq : (box36647_2_gram286_run0.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a961)) = box36647_2_gram286_run8 := by decide +kernel

private def box36647_2_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run8.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a6))).map Grid.toRows)
private def box36647_2_gram286_run16 : Option (Grid 11) := box36647_2_gram286_run16Rows.map Grid.ofRows
private theorem box36647_2_gram286_run16_eq : (box36647_2_gram286_run8.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a6)) = box36647_2_gram286_run16 := by decide +kernel

private def box36647_2_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run16.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a991642154))).map Grid.toRows)
private def box36647_2_gram286_run24 : Option (Grid 11) := box36647_2_gram286_run24Rows.map Grid.ofRows
private theorem box36647_2_gram286_run24_eq : (box36647_2_gram286_run16.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a991642154)) = box36647_2_gram286_run24 := by decide +kernel

private def box36647_2_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run24.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961))).map Grid.toRows)
private def box36647_2_gram286_run32 : Option (Grid 11) := box36647_2_gram286_run32Rows.map Grid.ofRows
private theorem box36647_2_gram286_run32_eq : (box36647_2_gram286_run24.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961)) = box36647_2_gram286_run32 := by decide +kernel

private def box36647_2_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run32.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a661849864))).map Grid.toRows)
private def box36647_2_gram286_run40 : Option (Grid 11) := box36647_2_gram286_run40Rows.map Grid.ofRows
private theorem box36647_2_gram286_run40_eq : (box36647_2_gram286_run32.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a661849864)) = box36647_2_gram286_run40 := by decide +kernel

private def box36647_2_gram286_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run40.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691))).map Grid.toRows)
private def box36647_2_gram286_run48 : Option (Grid 11) := box36647_2_gram286_run48Rows.map Grid.ofRows
private theorem box36647_2_gram286_run48_eq : (box36647_2_gram286_run40.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691)) = box36647_2_gram286_run48 := by decide +kernel

private def box36647_2_gram286_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run48.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a853977165))).map Grid.toRows)
private def box36647_2_gram286_run56 : Option (Grid 11) := box36647_2_gram286_run56Rows.map Grid.ofRows
private theorem box36647_2_gram286_run56_eq : (box36647_2_gram286_run48.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a853977165)) = box36647_2_gram286_run56 := by decide +kernel

private def box36647_2_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run56.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a961))).map Grid.toRows)
private def box36647_2_gram286_run64 : Option (Grid 11) := box36647_2_gram286_run64Rows.map Grid.ofRows
private theorem box36647_2_gram286_run64_eq : (box36647_2_gram286_run56.bind (run row36647Orientation.signs 8 0x32979276317672a56385a265716561546372654293a1a79186917691a961)) = box36647_2_gram286_run64 := by decide +kernel

private def box36647_2_gram286_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_run64.bind (run row36647Orientation.signs 7 0x32979276317672a56385a2657165))).map Grid.toRows)
private def box36647_2_gram286_run72 : Option (Grid 11) := box36647_2_gram286_run72Rows.map Grid.ofRows
private theorem box36647_2_gram286_run72_eq : (box36647_2_gram286_run64.bind (run row36647Orientation.signs 7 0x32979276317672a56385a2657165)) = box36647_2_gram286_run72 := by decide +kernel

private theorem box36647_2_gram286_run : box36647_2_gram278_right.bind (run row36647Orientation.signs 79 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a96121a6615242a621a676946194a9649864) = box36647_2_gram286_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a96121a6615242a621a676946194a9649864 box36647_2_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a961 box36647_2_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a6 box36647_2_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a991642154 box36647_2_gram286_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961 box36647_2_gram286_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a661849864 box36647_2_gram286_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691 box36647_2_gram286_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a853977165 box36647_2_gram286_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x32979276317672a56385a265716561546372654293a1a79186917691a961 box36647_2_gram286_run64_eq (box36647_2_gram286_run72_eq)))))))))

private def box36647_2_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram286_run72 0 0 4 5 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram286_left : Option (Grid 11) := box36647_2_gram286_leftRows.map Grid.ofRows
private theorem box36647_2_gram286_left_eq : splitChild? row36647Orientation.signs box36647_2_gram286_run72 0 0 4 5 (130949914761344) false = box36647_2_gram286_left := by decide +kernel

private def box36647_2_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram286_run72 0 0 4 5 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram286_right : Option (Grid 11) := box36647_2_gram286_rightRows.map Grid.ofRows
private theorem box36647_2_gram286_right_eq : splitChild? row36647Orientation.signs box36647_2_gram286_run72 0 0 4 5 (130949914761344) true = box36647_2_gram286_right := by decide +kernel

private def box36647_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_left.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_2_gram287_run0 : Option (Grid 11) := box36647_2_gram287_run0Rows.map Grid.ofRows
private theorem box36647_2_gram287_run0_eq : (box36647_2_gram286_left.bind (run row36647Orientation.signs 1 0x3210)) = box36647_2_gram287_run0 := by decide +kernel

private theorem box36647_2_gram287_run : box36647_2_gram286_left.bind (run row36647Orientation.signs 1 0x3210) = box36647_2_gram287_run0 :=
  box36647_2_gram287_run0_eq

def box36647_2_gram287 : Tree 11 := .close 1 0x3210
private theorem box36647_2_gram287_checked : box36647_2_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram286_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram287_run (by decide +kernel)

private def box36647_2_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram286_right.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_2_gram288_run0 : Option (Grid 11) := box36647_2_gram288_run0Rows.map Grid.ofRows
private theorem box36647_2_gram288_run0_eq : (box36647_2_gram286_right.bind (run row36647Orientation.signs 1 0x3210)) = box36647_2_gram288_run0 := by decide +kernel

private theorem box36647_2_gram288_run : box36647_2_gram286_right.bind (run row36647Orientation.signs 1 0x3210) = box36647_2_gram288_run0 :=
  box36647_2_gram288_run0_eq

def box36647_2_gram288 : Tree 11 := .close 1 0x3210
private theorem box36647_2_gram288_checked : box36647_2_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram286_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram288_run (by decide +kernel)

def box36647_2_gram286 : Tree 11 := .split 79 0x32979276317672a56385a265716561546372654293a1a79186917691a9614251854165413120321063a8539771652165916481646154615293a186917691a391a96165413120321021a6618498649564916486a981a995a661849164a961312081a961849164615281a9916421546152a961425121a66184615281a921a66184a96181a96184a96181a96152a96121a6615242a621a676946194a9649864 4 5 (130949914761344) box36647_2_gram287 box36647_2_gram288
private theorem box36647_2_gram286_checked : box36647_2_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram278_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram286_run box36647_2_gram286_left_eq box36647_2_gram286_right_eq box36647_2_gram287_checked box36647_2_gram288_checked

def box36647_2_gram278 : Tree 11 := .split 7 0x6152215091547154a45174515041 4 6 (-169684363381541) box36647_2_gram279 box36647_2_gram286
private theorem box36647_2_gram278_checked : box36647_2_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram264_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram278_run box36647_2_gram278_left_eq box36647_2_gram278_right_eq box36647_2_gram279_checked box36647_2_gram286_checked

def box36647_2_gram264 : Tree 11 := .split 1 0xa265 4 5 (118038431887946) box36647_2_gram265 box36647_2_gram278
private theorem box36647_2_gram264_checked : box36647_2_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram264_run box36647_2_gram264_left_eq box36647_2_gram264_right_eq box36647_2_gram265_checked box36647_2_gram278_checked

def box36647_2_gram258 : Tree 11 := .split 2 0xa4968694 5 6 (40569534647557) box36647_2_gram259 box36647_2_gram264
private theorem box36647_2_gram258_checked : box36647_2_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram258_run box36647_2_gram258_left_eq box36647_2_gram258_right_eq box36647_2_gram259_checked box36647_2_gram264_checked

private def box36647_2_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram257_right.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_2_gram289_run0 : Option (Grid 11) := box36647_2_gram289_run0Rows.map Grid.ofRows
private theorem box36647_2_gram289_run0_eq : (box36647_2_gram257_right.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_2_gram289_run0 := by decide +kernel

private theorem box36647_2_gram289_run : box36647_2_gram257_right.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_2_gram289_run0 :=
  box36647_2_gram289_run0_eq

private def box36647_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram289_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram289_left : Option (Grid 11) := box36647_2_gram289_leftRows.map Grid.ofRows
private theorem box36647_2_gram289_left_eq : splitChild? row36647Orientation.signs box36647_2_gram289_run0 0 0 5 6 (40569534647557) false = box36647_2_gram289_left := by decide +kernel

private def box36647_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram289_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram289_right : Option (Grid 11) := box36647_2_gram289_rightRows.map Grid.ofRows
private theorem box36647_2_gram289_right_eq : splitChild? row36647Orientation.signs box36647_2_gram289_run0 0 0 5 6 (40569534647557) true = box36647_2_gram289_right := by decide +kernel

private def box36647_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram289_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_2_gram290_run0 : Option (Grid 11) := box36647_2_gram290_run0Rows.map Grid.ofRows
private theorem box36647_2_gram290_run0_eq : (box36647_2_gram289_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_2_gram290_run0 := by decide +kernel

private theorem box36647_2_gram290_run : box36647_2_gram289_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_2_gram290_run0 :=
  box36647_2_gram290_run0_eq

def box36647_2_gram290 : Tree 11 := .close 2 0x654161a5
private theorem box36647_2_gram290_checked : box36647_2_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram289_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram290_run (by decide +kernel)

private def box36647_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram289_right.bind (run row36647Orientation.signs 4 0x21a6615221a66152))).map Grid.toRows)
private def box36647_2_gram291_run0 : Option (Grid 11) := box36647_2_gram291_run0Rows.map Grid.ofRows
private theorem box36647_2_gram291_run0_eq : (box36647_2_gram289_right.bind (run row36647Orientation.signs 4 0x21a6615221a66152)) = box36647_2_gram291_run0 := by decide +kernel

private theorem box36647_2_gram291_run : box36647_2_gram289_right.bind (run row36647Orientation.signs 4 0x21a6615221a66152) = box36647_2_gram291_run0 :=
  box36647_2_gram291_run0_eq

private def box36647_2_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram291_run0 0 0 4 5 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram291_left : Option (Grid 11) := box36647_2_gram291_leftRows.map Grid.ofRows
private theorem box36647_2_gram291_left_eq : splitChild? row36647Orientation.signs box36647_2_gram291_run0 0 0 4 5 (118038431887946) false = box36647_2_gram291_left := by decide +kernel

private def box36647_2_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram291_run0 0 0 4 5 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram291_right : Option (Grid 11) := box36647_2_gram291_rightRows.map Grid.ofRows
private theorem box36647_2_gram291_right_eq : splitChild? row36647Orientation.signs box36647_2_gram291_run0 0 0 4 5 (118038431887946) true = box36647_2_gram291_right := by decide +kernel

private def box36647_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram291_left.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154615265424251))).map Grid.toRows)
private def box36647_2_gram292_run0 : Option (Grid 11) := box36647_2_gram292_run0Rows.map Grid.ofRows
private theorem box36647_2_gram292_run0_eq : (box36647_2_gram291_left.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154615265424251)) = box36647_2_gram292_run0 := by decide +kernel

private def box36647_2_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram292_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram292_run8 : Option (Grid 11) := box36647_2_gram292_run8Rows.map Grid.ofRows
private theorem box36647_2_gram292_run8_eq : (box36647_2_gram292_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram292_run8 := by decide +kernel

private theorem box36647_2_gram292_run : box36647_2_gram291_left.bind (run row36647Orientation.signs 9 0x425121a6a265426561949154615265424251) = box36647_2_gram292_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a6a265426561949154615265424251 box36647_2_gram292_run0_eq (box36647_2_gram292_run8_eq)

def box36647_2_gram292 : Tree 11 := .close 9 0x425121a6a265426561949154615265424251
private theorem box36647_2_gram292_checked : box36647_2_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram291_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram292_run (by decide +kernel)

private def box36647_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram291_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_2_gram293_run0 : Option (Grid 11) := box36647_2_gram293_run0Rows.map Grid.ofRows
private theorem box36647_2_gram293_run0_eq : (box36647_2_gram291_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451)) = box36647_2_gram293_run0 := by decide +kernel

private theorem box36647_2_gram293_run : box36647_2_gram291_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451) = box36647_2_gram293_run0 :=
  box36647_2_gram293_run0_eq

def box36647_2_gram293 : Tree 11 := .close 8 0x64526542425142a621a661949154a451
private theorem box36647_2_gram293_checked : box36647_2_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram293_run (by decide +kernel)

def box36647_2_gram291 : Tree 11 := .split 4 0x21a6615221a66152 4 5 (118038431887946) box36647_2_gram292 box36647_2_gram293
private theorem box36647_2_gram291_checked : box36647_2_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram289_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram291_run box36647_2_gram291_left_eq box36647_2_gram291_right_eq box36647_2_gram292_checked box36647_2_gram293_checked

def box36647_2_gram289 : Tree 11 := .split 2 0x42a66194 5 6 (40569534647557) box36647_2_gram290 box36647_2_gram291
private theorem box36647_2_gram289_checked : box36647_2_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram257_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram289_run box36647_2_gram289_left_eq box36647_2_gram289_right_eq box36647_2_gram290_checked box36647_2_gram291_checked

def box36647_2_gram257 : Tree 11 := .split 1 0x9154 4 6 (-143861397634744) box36647_2_gram258 box36647_2_gram289
theorem box36647_2_gram257_checked : box36647_2_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram257_run box36647_2_gram257_left_eq box36647_2_gram257_right_eq box36647_2_gram258_checked box36647_2_gram289_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
