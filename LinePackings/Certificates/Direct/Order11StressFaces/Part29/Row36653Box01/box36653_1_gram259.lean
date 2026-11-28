module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_1_gram259_run : box36653_1_gram258_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram258_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram258_left

private def box36653_1_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram258_left 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram259_left : Option (Grid 11) := box36653_1_gram259_leftRows.map Grid.ofRows
private theorem box36653_1_gram259_left_eq : splitChild? row36653Orientation.signs box36653_1_gram258_left 0 0 0 8 (143241407212878) false = box36653_1_gram259_left := by decide +kernel

private def box36653_1_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram258_left 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram259_right : Option (Grid 11) := box36653_1_gram259_rightRows.map Grid.ofRows
private theorem box36653_1_gram259_right_eq : splitChild? row36653Orientation.signs box36653_1_gram258_left 0 0 0 8 (143241407212878) true = box36653_1_gram259_right := by decide +kernel

private def box36653_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram259_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_1_gram260_run0 : Option (Grid 11) := box36653_1_gram260_run0Rows.map Grid.ofRows
private theorem box36653_1_gram260_run0_eq : (box36653_1_gram259_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_1_gram260_run0 := by decide +kernel

private theorem box36653_1_gram260_run : box36653_1_gram259_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_1_gram260_run0 :=
  box36653_1_gram260_run0_eq

private def box36653_1_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram260_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram260_left : Option (Grid 11) := box36653_1_gram260_leftRows.map Grid.ofRows
private theorem box36653_1_gram260_left_eq : splitChild? row36653Orientation.signs box36653_1_gram260_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram260_left := by decide +kernel

private def box36653_1_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram260_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram260_right : Option (Grid 11) := box36653_1_gram260_rightRows.map Grid.ofRows
private theorem box36653_1_gram260_right_eq : splitChild? row36653Orientation.signs box36653_1_gram260_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram260_right := by decide +kernel

private def box36653_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram260_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram261_run0 : Option (Grid 11) := box36653_1_gram261_run0Rows.map Grid.ofRows
private theorem box36653_1_gram261_run0_eq : (box36653_1_gram260_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram261_run0 := by decide +kernel

private theorem box36653_1_gram261_run : box36653_1_gram260_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram261_run0 :=
  box36653_1_gram261_run0_eq

private def box36653_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram261_run0 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram261_left : Option (Grid 11) := box36653_1_gram261_leftRows.map Grid.ofRows
private theorem box36653_1_gram261_left_eq : splitChild? row36653Orientation.signs box36653_1_gram261_run0 0 0 0 5 (117323378788146) false = box36653_1_gram261_left := by decide +kernel

private def box36653_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram261_run0 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram261_right : Option (Grid 11) := box36653_1_gram261_rightRows.map Grid.ofRows
private theorem box36653_1_gram261_right_eq : splitChild? row36653Orientation.signs box36653_1_gram261_run0 0 0 0 5 (117323378788146) true = box36653_1_gram261_right := by decide +kernel

private theorem box36653_1_gram262_run : box36653_1_gram261_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram261_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram261_left

private def box36653_1_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram261_left 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram262_left : Option (Grid 11) := box36653_1_gram262_leftRows.map Grid.ofRows
private theorem box36653_1_gram262_left_eq : splitChild? row36653Orientation.signs box36653_1_gram261_left 0 0 0 8 (117323378788146) false = box36653_1_gram262_left := by decide +kernel

private def box36653_1_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram261_left 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram262_right : Option (Grid 11) := box36653_1_gram262_rightRows.map Grid.ofRows
private theorem box36653_1_gram262_right_eq : splitChild? row36653Orientation.signs box36653_1_gram261_left 0 0 0 8 (117323378788146) true = box36653_1_gram262_right := by decide +kernel

private def box36653_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram262_left.bind (run row36653Orientation.signs 8 0x853053a8a384538043805310408131808150))).map Grid.toRows)
private def box36653_1_gram263_run0 : Option (Grid 11) := box36653_1_gram263_run0Rows.map Grid.ofRows
private theorem box36653_1_gram263_run0_eq : (box36653_1_gram262_left.bind (run row36653Orientation.signs 8 0x853053a8a384538043805310408131808150)) = box36653_1_gram263_run0 := by decide +kernel

private def box36653_1_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram263_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_1_gram263_run8 : Option (Grid 11) := box36653_1_gram263_run8Rows.map Grid.ofRows
private theorem box36653_1_gram263_run8_eq : (box36653_1_gram263_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_1_gram263_run8 := by decide +kernel

private theorem box36653_1_gram263_run : box36653_1_gram262_left.bind (run row36653Orientation.signs 9 0x853053a8a384538043805310408131808150) = box36653_1_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a384538043805310408131808150 box36653_1_gram263_run0_eq (box36653_1_gram263_run8_eq)

def box36653_1_gram263 : Tree 11 := .close 9 0x853053a8a384538043805310408131808150
private theorem box36653_1_gram263_checked : box36653_1_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram263_run (by decide +kernel)

private def box36653_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram262_right.bind (run row36653Orientation.signs 8 0x853053a8a38450835380438053104083408131808150))).map Grid.toRows)
private def box36653_1_gram264_run0 : Option (Grid 11) := box36653_1_gram264_run0Rows.map Grid.ofRows
private theorem box36653_1_gram264_run0_eq : (box36653_1_gram262_right.bind (run row36653Orientation.signs 8 0x853053a8a38450835380438053104083408131808150)) = box36653_1_gram264_run0 := by decide +kernel

private def box36653_1_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram264_run0.bind (run row36653Orientation.signs 3 0x853053a8a384))).map Grid.toRows)
private def box36653_1_gram264_run8 : Option (Grid 11) := box36653_1_gram264_run8Rows.map Grid.ofRows
private theorem box36653_1_gram264_run8_eq : (box36653_1_gram264_run0.bind (run row36653Orientation.signs 3 0x853053a8a384)) = box36653_1_gram264_run8 := by decide +kernel

private theorem box36653_1_gram264_run : box36653_1_gram262_right.bind (run row36653Orientation.signs 11 0x853053a8a38450835380438053104083408131808150) = box36653_1_gram264_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a38450835380438053104083408131808150 box36653_1_gram264_run0_eq (box36653_1_gram264_run8_eq)

def box36653_1_gram264 : Tree 11 := .close 11 0x853053a8a38450835380438053104083408131808150
private theorem box36653_1_gram264_checked : box36653_1_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram264_run (by decide +kernel)

def box36653_1_gram262 : Tree 11 := .split 0 0x0 0 8 (117323378788146) box36653_1_gram263 box36653_1_gram264
private theorem box36653_1_gram262_checked : box36653_1_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram261_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram262_run box36653_1_gram262_left_eq box36653_1_gram262_right_eq box36653_1_gram263_checked box36653_1_gram264_checked

private def box36653_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram261_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_1_gram265_run0 : Option (Grid 11) := box36653_1_gram265_run0Rows.map Grid.ofRows
private theorem box36653_1_gram265_run0_eq : (box36653_1_gram261_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_1_gram265_run0 := by decide +kernel

private theorem box36653_1_gram265_run : box36653_1_gram261_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_1_gram265_run0 :=
  box36653_1_gram265_run0_eq

private def box36653_1_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram265_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram265_left : Option (Grid 11) := box36653_1_gram265_leftRows.map Grid.ofRows
private theorem box36653_1_gram265_left_eq : splitChild? row36653Orientation.signs box36653_1_gram265_run0 0 0 0 8 (117323378788146) false = box36653_1_gram265_left := by decide +kernel

private def box36653_1_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram265_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram265_right : Option (Grid 11) := box36653_1_gram265_rightRows.map Grid.ofRows
private theorem box36653_1_gram265_right_eq : splitChild? row36653Orientation.signs box36653_1_gram265_run0 0 0 0 8 (117323378788146) true = box36653_1_gram265_right := by decide +kernel

private def box36653_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram265_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180))).map Grid.toRows)
private def box36653_1_gram266_run0 : Option (Grid 11) := box36653_1_gram266_run0Rows.map Grid.ofRows
private theorem box36653_1_gram266_run0_eq : (box36653_1_gram265_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180)) = box36653_1_gram266_run0 := by decide +kernel

private theorem box36653_1_gram266_run : box36653_1_gram265_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180) = box36653_1_gram266_run0 :=
  box36653_1_gram266_run0_eq

private def box36653_1_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram266_run0 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram266_left : Option (Grid 11) := box36653_1_gram266_leftRows.map Grid.ofRows
private theorem box36653_1_gram266_left_eq : splitChild? row36653Orientation.signs box36653_1_gram266_run0 0 0 5 8 (-65487321938682) false = box36653_1_gram266_left := by decide +kernel

private def box36653_1_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram266_run0 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram266_right : Option (Grid 11) := box36653_1_gram266_rightRows.map Grid.ofRows
private theorem box36653_1_gram266_right_eq : splitChild? row36653Orientation.signs box36653_1_gram266_run0 0 0 5 8 (-65487321938682) true = box36653_1_gram266_right := by decide +kernel

private def box36653_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram266_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250))).map Grid.toRows)
private def box36653_1_gram267_run0 : Option (Grid 11) := box36653_1_gram267_run0Rows.map Grid.ofRows
private theorem box36653_1_gram267_run0_eq : (box36653_1_gram266_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250)) = box36653_1_gram267_run0 := by decide +kernel

private theorem box36653_1_gram267_run : box36653_1_gram266_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250) = box36653_1_gram267_run0 :=
  box36653_1_gram267_run0_eq

def box36653_1_gram267 : Tree 11 := .close 7 0x83a0a380a340a085a052a2858250
private theorem box36653_1_gram267_checked : box36653_1_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram267_run (by decide +kernel)

private def box36653_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_1_gram268_run0 : Option (Grid 11) := box36653_1_gram268_run0Rows.map Grid.ofRows
private theorem box36653_1_gram268_run0_eq : (box36653_1_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_1_gram268_run0 := by decide +kernel

private theorem box36653_1_gram268_run : box36653_1_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_1_gram268_run0 :=
  box36653_1_gram268_run0_eq

def box36653_1_gram268 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_1_gram268_checked : box36653_1_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram266_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram268_run (by decide +kernel)

def box36653_1_gram266 : Tree 11 := .split 5 0xa0835310a38443803180 5 8 (-65487321938682) box36653_1_gram267 box36653_1_gram268
private theorem box36653_1_gram266_checked : box36653_1_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram265_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram266_run box36653_1_gram266_left_eq box36653_1_gram266_right_eq box36653_1_gram267_checked box36653_1_gram268_checked

private def box36653_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram265_right.bind (run row36653Orientation.signs 8 0x532053a8a384a64343803260321040833180))).map Grid.toRows)
private def box36653_1_gram269_run0 : Option (Grid 11) := box36653_1_gram269_run0Rows.map Grid.ofRows
private theorem box36653_1_gram269_run0_eq : (box36653_1_gram265_right.bind (run row36653Orientation.signs 8 0x532053a8a384a64343803260321040833180)) = box36653_1_gram269_run0 := by decide +kernel

private def box36653_1_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram269_run0.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_1_gram269_run8 : Option (Grid 11) := box36653_1_gram269_run8Rows.map Grid.ofRows
private theorem box36653_1_gram269_run8_eq : (box36653_1_gram269_run0.bind (run row36653Orientation.signs 1 0x5320)) = box36653_1_gram269_run8 := by decide +kernel

private theorem box36653_1_gram269_run : box36653_1_gram265_right.bind (run row36653Orientation.signs 9 0x532053a8a384a64343803260321040833180) = box36653_1_gram269_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x532053a8a384a64343803260321040833180 box36653_1_gram269_run0_eq (box36653_1_gram269_run8_eq)

private def box36653_1_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram269_run8 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram269_left : Option (Grid 11) := box36653_1_gram269_leftRows.map Grid.ofRows
private theorem box36653_1_gram269_left_eq : splitChild? row36653Orientation.signs box36653_1_gram269_run8 0 0 5 8 (-65487321938682) false = box36653_1_gram269_left := by decide +kernel

private def box36653_1_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram269_run8 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram269_right : Option (Grid 11) := box36653_1_gram269_rightRows.map Grid.ofRows
private theorem box36653_1_gram269_right_eq : splitChild? row36653Orientation.signs box36653_1_gram269_run8 0 0 5 8 (-65487321938682) true = box36653_1_gram269_right := by decide +kernel

private def box36653_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram269_left.bind (run row36653Orientation.signs 8 0x805353805360532053a83260605265a8))).map Grid.toRows)
private def box36653_1_gram270_run0 : Option (Grid 11) := box36653_1_gram270_run0Rows.map Grid.ofRows
private theorem box36653_1_gram270_run0_eq : (box36653_1_gram269_left.bind (run row36653Orientation.signs 8 0x805353805360532053a83260605265a8)) = box36653_1_gram270_run0 := by decide +kernel

private theorem box36653_1_gram270_run : box36653_1_gram269_left.bind (run row36653Orientation.signs 8 0x805353805360532053a83260605265a8) = box36653_1_gram270_run0 :=
  box36653_1_gram270_run0_eq

def box36653_1_gram270 : Tree 11 := .close 8 0x805353805360532053a83260605265a8
private theorem box36653_1_gram270_checked : box36653_1_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram269_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram270_run (by decide +kernel)

private def box36653_1_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram269_right.bind (run row36653Orientation.signs 3 0x508380535380))).map Grid.toRows)
private def box36653_1_gram271_run0 : Option (Grid 11) := box36653_1_gram271_run0Rows.map Grid.ofRows
private theorem box36653_1_gram271_run0_eq : (box36653_1_gram269_right.bind (run row36653Orientation.signs 3 0x508380535380)) = box36653_1_gram271_run0 := by decide +kernel

private theorem box36653_1_gram271_run : box36653_1_gram269_right.bind (run row36653Orientation.signs 3 0x508380535380) = box36653_1_gram271_run0 :=
  box36653_1_gram271_run0_eq

def box36653_1_gram271 : Tree 11 := .close 3 0x508380535380
private theorem box36653_1_gram271_checked : box36653_1_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram269_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram271_run (by decide +kernel)

def box36653_1_gram269 : Tree 11 := .split 9 0x532053a8a384a64343803260321040833180 5 8 (-65487321938682) box36653_1_gram270 box36653_1_gram271
private theorem box36653_1_gram269_checked : box36653_1_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram265_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram269_run box36653_1_gram269_left_eq box36653_1_gram269_right_eq box36653_1_gram270_checked box36653_1_gram271_checked

def box36653_1_gram265 : Tree 11 := .split 2 0x40512150 0 8 (117323378788146) box36653_1_gram266 box36653_1_gram269
private theorem box36653_1_gram265_checked : box36653_1_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram261_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram265_run box36653_1_gram265_left_eq box36653_1_gram265_right_eq box36653_1_gram266_checked box36653_1_gram269_checked

def box36653_1_gram261 : Tree 11 := .split 1 0x53a8 0 5 (117323378788146) box36653_1_gram262 box36653_1_gram265
private theorem box36653_1_gram261_checked : box36653_1_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram260_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram261_run box36653_1_gram261_left_eq box36653_1_gram261_right_eq box36653_1_gram262_checked box36653_1_gram265_checked

private def box36653_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram260_right.bind (run row36653Orientation.signs 3 0x405154a853a8))).map Grid.toRows)
private def box36653_1_gram272_run0 : Option (Grid 11) := box36653_1_gram272_run0Rows.map Grid.ofRows
private theorem box36653_1_gram272_run0_eq : (box36653_1_gram260_right.bind (run row36653Orientation.signs 3 0x405154a853a8)) = box36653_1_gram272_run0 := by decide +kernel

private theorem box36653_1_gram272_run : box36653_1_gram260_right.bind (run row36653Orientation.signs 3 0x405154a853a8) = box36653_1_gram272_run0 :=
  box36653_1_gram272_run0_eq

private def box36653_1_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram272_run0 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram272_left : Option (Grid 11) := box36653_1_gram272_leftRows.map Grid.ofRows
private theorem box36653_1_gram272_left_eq : splitChild? row36653Orientation.signs box36653_1_gram272_run0 0 0 0 5 (117323378788146) false = box36653_1_gram272_left := by decide +kernel

private def box36653_1_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram272_run0 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram272_right : Option (Grid 11) := box36653_1_gram272_rightRows.map Grid.ofRows
private theorem box36653_1_gram272_right_eq : splitChild? row36653Orientation.signs box36653_1_gram272_run0 0 0 0 5 (117323378788146) true = box36653_1_gram272_right := by decide +kernel

private def box36653_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram272_left.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140a385a285405154805380825021505310))).map Grid.toRows)
private def box36653_1_gram273_run0 : Option (Grid 11) := box36653_1_gram273_run0Rows.map Grid.ofRows
private theorem box36653_1_gram273_run0_eq : (box36653_1_gram272_left.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140a385a285405154805380825021505310)) = box36653_1_gram273_run0 := by decide +kernel

private def box36653_1_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram273_run0.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140))).map Grid.toRows)
private def box36653_1_gram273_run8 : Option (Grid 11) := box36653_1_gram273_run8Rows.map Grid.ofRows
private theorem box36653_1_gram273_run8_eq : (box36653_1_gram273_run0.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140)) = box36653_1_gram273_run8 := by decide +kernel

private def box36653_1_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram273_run8.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210))).map Grid.toRows)
private def box36653_1_gram273_run16 : Option (Grid 11) := box36653_1_gram273_run16Rows.map Grid.ofRows
private theorem box36653_1_gram273_run16_eq : (box36653_1_gram273_run8.bind (run row36653Orientation.signs 8 0x4362425154a0438032404286a08354a14251405154a0a34082103210)) = box36653_1_gram273_run16 := by decide +kernel

private def box36653_1_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram273_run16.bind (run row36653Orientation.signs 6 0x4362425154a0438032404286))).map Grid.toRows)
private def box36653_1_gram273_run24 : Option (Grid 11) := box36653_1_gram273_run24Rows.map Grid.ofRows
private theorem box36653_1_gram273_run24_eq : (box36653_1_gram273_run16.bind (run row36653Orientation.signs 6 0x4362425154a0438032404286)) = box36653_1_gram273_run24 := by decide +kernel

private theorem box36653_1_gram273_run : box36653_1_gram272_left.bind (run row36653Orientation.signs 30 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140a385a285405154805380825021505310) = box36653_1_gram273_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140a385a285405154805380825021505310 box36653_1_gram273_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140 box36653_1_gram273_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x4362425154a0438032404286a08354a14251405154a0a34082103210 box36653_1_gram273_run16_eq (box36653_1_gram273_run24_eq)))

def box36653_1_gram273 : Tree 11 := .close 30 0x4362425154a0438032404286a08354a14251405154a0a34082103210a18531846483a083a052438081508140a385a285405154805380825021505310
private theorem box36653_1_gram273_checked : box36653_1_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram273_run (by decide +kernel)

private def box36653_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram272_right.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052438081508140a2856052405182502150))).map Grid.toRows)
private def box36653_1_gram274_run0 : Option (Grid 11) := box36653_1_gram274_run0Rows.map Grid.ofRows
private theorem box36653_1_gram274_run0_eq : (box36653_1_gram272_right.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052438081508140a2856052405182502150)) = box36653_1_gram274_run0 := by decide +kernel

private def box36653_1_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram274_run0.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052))).map Grid.toRows)
private def box36653_1_gram274_run8 : Option (Grid 11) := box36653_1_gram274_run8Rows.map Grid.ofRows
private theorem box36653_1_gram274_run8_eq : (box36653_1_gram274_run0.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052)) = box36653_1_gram274_run8 := by decide +kernel

private def box36653_1_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram274_run8.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a0834051))).map Grid.toRows)
private def box36653_1_gram274_run16 : Option (Grid 11) := box36653_1_gram274_run16Rows.map Grid.ofRows
private theorem box36653_1_gram274_run16_eq : (box36653_1_gram274_run8.bind (run row36653Orientation.signs 8 0x6320326460434251405164a054a04380428680a4a0834051)) = box36653_1_gram274_run16 := by decide +kernel

private def box36653_1_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram274_run16.bind (run row36653Orientation.signs 4 0x6320326460434251))).map Grid.toRows)
private def box36653_1_gram274_run24 : Option (Grid 11) := box36653_1_gram274_run24Rows.map Grid.ofRows
private theorem box36653_1_gram274_run24_eq : (box36653_1_gram274_run16.bind (run row36653Orientation.signs 4 0x6320326460434251)) = box36653_1_gram274_run24 := by decide +kernel

private theorem box36653_1_gram274_run : box36653_1_gram272_right.bind (run row36653Orientation.signs 28 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052438081508140a2856052405182502150) = box36653_1_gram274_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052438081508140a2856052405182502150 box36653_1_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052 box36653_1_gram274_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6320326460434251405164a054a04380428680a4a0834051 box36653_1_gram274_run16_eq (box36653_1_gram274_run24_eq)))

def box36653_1_gram274 : Tree 11 := .close 28 0x6320326460434251405164a054a04380428680a4a083405164a054a0a340a08354a1a340a185a052438081508140a2856052405182502150
private theorem box36653_1_gram274_checked : box36653_1_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram274_run (by decide +kernel)

def box36653_1_gram272 : Tree 11 := .split 3 0x405154a853a8 0 5 (117323378788146) box36653_1_gram273 box36653_1_gram274
private theorem box36653_1_gram272_checked : box36653_1_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram272_run box36653_1_gram272_left_eq box36653_1_gram272_right_eq box36653_1_gram273_checked box36653_1_gram274_checked

def box36653_1_gram260 : Tree 11 := .split 2 0xa0833180 5 8 (-39569293513950) box36653_1_gram261 box36653_1_gram272
private theorem box36653_1_gram260_checked : box36653_1_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram259_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram260_run box36653_1_gram260_left_eq box36653_1_gram260_right_eq box36653_1_gram261_checked box36653_1_gram272_checked

private def box36653_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram259_right.bind (run row36653Orientation.signs 4 0x5310408331808130))).map Grid.toRows)
private def box36653_1_gram275_run0 : Option (Grid 11) := box36653_1_gram275_run0Rows.map Grid.ofRows
private theorem box36653_1_gram275_run0_eq : (box36653_1_gram259_right.bind (run row36653Orientation.signs 4 0x5310408331808130)) = box36653_1_gram275_run0 := by decide +kernel

private theorem box36653_1_gram275_run : box36653_1_gram259_right.bind (run row36653Orientation.signs 4 0x5310408331808130) = box36653_1_gram275_run0 :=
  box36653_1_gram275_run0_eq

private def box36653_1_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram275_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram275_left : Option (Grid 11) := box36653_1_gram275_leftRows.map Grid.ofRows
private theorem box36653_1_gram275_left_eq : splitChild? row36653Orientation.signs box36653_1_gram275_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram275_left := by decide +kernel

private def box36653_1_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram275_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram275_right : Option (Grid 11) := box36653_1_gram275_rightRows.map Grid.ofRows
private theorem box36653_1_gram275_right_eq : splitChild? row36653Orientation.signs box36653_1_gram275_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram275_right := by decide +kernel

private theorem box36653_1_gram276_run : box36653_1_gram275_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram275_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram275_left

private def box36653_1_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram275_left 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram276_left : Option (Grid 11) := box36653_1_gram276_leftRows.map Grid.ofRows
private theorem box36653_1_gram276_left_eq : splitChild? row36653Orientation.signs box36653_1_gram275_left 0 0 0 5 (117323378788146) false = box36653_1_gram276_left := by decide +kernel

private def box36653_1_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram275_left 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram276_right : Option (Grid 11) := box36653_1_gram276_rightRows.map Grid.ofRows
private theorem box36653_1_gram276_right_eq : splitChild? row36653Orientation.signs box36653_1_gram275_left 0 0 0 5 (117323378788146) true = box36653_1_gram276_right := by decide +kernel

private def box36653_1_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram276_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram277_run0 : Option (Grid 11) := box36653_1_gram277_run0Rows.map Grid.ofRows
private theorem box36653_1_gram277_run0_eq : (box36653_1_gram276_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram277_run0 := by decide +kernel

private theorem box36653_1_gram277_run : box36653_1_gram276_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram277_run0 :=
  box36653_1_gram277_run0_eq

private def box36653_1_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram277_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram277_left : Option (Grid 11) := box36653_1_gram277_leftRows.map Grid.ofRows
private theorem box36653_1_gram277_left_eq : splitChild? row36653Orientation.signs box36653_1_gram277_run0 0 0 0 8 (169159435637610) false = box36653_1_gram277_left := by decide +kernel

private def box36653_1_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram277_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram277_right : Option (Grid 11) := box36653_1_gram277_rightRows.map Grid.ofRows
private theorem box36653_1_gram277_right_eq : splitChild? row36653Orientation.signs box36653_1_gram277_run0 0 0 0 8 (169159435637610) true = box36653_1_gram277_right := by decide +kernel

private def box36653_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram277_left.bind (run row36653Orientation.signs 8 0x853053a8a35453805410531053a8a384408343803180))).map Grid.toRows)
private def box36653_1_gram278_run0 : Option (Grid 11) := box36653_1_gram278_run0Rows.map Grid.ofRows
private theorem box36653_1_gram278_run0_eq : (box36653_1_gram277_left.bind (run row36653Orientation.signs 8 0x853053a8a35453805410531053a8a384408343803180)) = box36653_1_gram278_run0 := by decide +kernel

private def box36653_1_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram278_run0.bind (run row36653Orientation.signs 3 0x853053a8a354))).map Grid.toRows)
private def box36653_1_gram278_run8 : Option (Grid 11) := box36653_1_gram278_run8Rows.map Grid.ofRows
private theorem box36653_1_gram278_run8_eq : (box36653_1_gram278_run0.bind (run row36653Orientation.signs 3 0x853053a8a354)) = box36653_1_gram278_run8 := by decide +kernel

private theorem box36653_1_gram278_run : box36653_1_gram277_left.bind (run row36653Orientation.signs 11 0x853053a8a35453805410531053a8a384408343803180) = box36653_1_gram278_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a35453805410531053a8a384408343803180 box36653_1_gram278_run0_eq (box36653_1_gram278_run8_eq)

def box36653_1_gram278 : Tree 11 := .close 11 0x853053a8a35453805410531053a8a384408343803180
private theorem box36653_1_gram278_checked : box36653_1_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram277_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram278_run (by decide +kernel)

private def box36653_1_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram277_right.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a3545431326031505410531053a8a285a38460834380318081308210))).map Grid.toRows)
private def box36653_1_gram279_run0 : Option (Grid 11) := box36653_1_gram279_run0Rows.map Grid.ofRows
private theorem box36653_1_gram279_run0_eq : (box36653_1_gram277_right.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a3545431326031505410531053a8a285a38460834380318081308210)) = box36653_1_gram279_run0 := by decide +kernel

private def box36653_1_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram279_run0.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a35454313260315054105310))).map Grid.toRows)
private def box36653_1_gram279_run8 : Option (Grid 11) := box36653_1_gram279_run8Rows.map Grid.ofRows
private theorem box36653_1_gram279_run8_eq : (box36653_1_gram279_run0.bind (run row36653Orientation.signs 8 0x83508530532053a832a8a35454313260315054105310)) = box36653_1_gram279_run8 := by decide +kernel

private def box36653_1_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram279_run8.bind (run row36653Orientation.signs 3 0x835085305320))).map Grid.toRows)
private def box36653_1_gram279_run16 : Option (Grid 11) := box36653_1_gram279_run16Rows.map Grid.ofRows
private theorem box36653_1_gram279_run16_eq : (box36653_1_gram279_run8.bind (run row36653Orientation.signs 3 0x835085305320)) = box36653_1_gram279_run16 := by decide +kernel

private theorem box36653_1_gram279_run : box36653_1_gram277_right.bind (run row36653Orientation.signs 19 0x83508530532053a832a8a3545431326031505410531053a8a285a38460834380318081308210) = box36653_1_gram279_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x83508530532053a832a8a3545431326031505410531053a8a285a38460834380318081308210 box36653_1_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x83508530532053a832a8a35454313260315054105310 box36653_1_gram279_run8_eq (box36653_1_gram279_run16_eq))

def box36653_1_gram279 : Tree 11 := .close 19 0x83508530532053a832a8a3545431326031505410531053a8a285a38460834380318081308210
private theorem box36653_1_gram279_checked : box36653_1_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram277_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram279_run (by decide +kernel)

def box36653_1_gram277 : Tree 11 := .split 1 0x2150 0 8 (169159435637610) box36653_1_gram278 box36653_1_gram279
private theorem box36653_1_gram277_checked : box36653_1_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram276_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram277_run box36653_1_gram277_left_eq box36653_1_gram277_right_eq box36653_1_gram278_checked box36653_1_gram279_checked

private def box36653_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram276_right.bind (run row36653Orientation.signs 6 0x541053a84083438040512150))).map Grid.toRows)
private def box36653_1_gram280_run0 : Option (Grid 11) := box36653_1_gram280_run0Rows.map Grid.ofRows
private theorem box36653_1_gram280_run0_eq : (box36653_1_gram276_right.bind (run row36653Orientation.signs 6 0x541053a84083438040512150)) = box36653_1_gram280_run0 := by decide +kernel

private theorem box36653_1_gram280_run : box36653_1_gram276_right.bind (run row36653Orientation.signs 6 0x541053a84083438040512150) = box36653_1_gram280_run0 :=
  box36653_1_gram280_run0_eq

private def box36653_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram280_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram280_left : Option (Grid 11) := box36653_1_gram280_leftRows.map Grid.ofRows
private theorem box36653_1_gram280_left_eq : splitChild? row36653Orientation.signs box36653_1_gram280_run0 0 0 0 8 (169159435637610) false = box36653_1_gram280_left := by decide +kernel

private def box36653_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram280_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram280_right : Option (Grid 11) := box36653_1_gram280_rightRows.map Grid.ofRows
private theorem box36653_1_gram280_right_eq : splitChild? row36653Orientation.signs box36653_1_gram280_run0 0 0 0 8 (169159435637610) true = box36653_1_gram280_right := by decide +kernel

private def box36653_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram280_left.bind (run row36653Orientation.signs 8 0x4086408564538053605254315380536031508530653053a8a3546052534053a8a384654343803180))).map Grid.toRows)
private def box36653_1_gram281_run0 : Option (Grid 11) := box36653_1_gram281_run0Rows.map Grid.ofRows
private theorem box36653_1_gram281_run0_eq : (box36653_1_gram280_left.bind (run row36653Orientation.signs 8 0x4086408564538053605254315380536031508530653053a8a3546052534053a8a384654343803180)) = box36653_1_gram281_run0 := by decide +kernel

private def box36653_1_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram281_run0.bind (run row36653Orientation.signs 8 0x4086408564538053605254315380536031508530653053a8))).map Grid.toRows)
private def box36653_1_gram281_run8 : Option (Grid 11) := box36653_1_gram281_run8Rows.map Grid.ofRows
private theorem box36653_1_gram281_run8_eq : (box36653_1_gram281_run0.bind (run row36653Orientation.signs 8 0x4086408564538053605254315380536031508530653053a8)) = box36653_1_gram281_run8 := by decide +kernel

private def box36653_1_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram281_run8.bind (run row36653Orientation.signs 4 0x4086408564538053))).map Grid.toRows)
private def box36653_1_gram281_run16 : Option (Grid 11) := box36653_1_gram281_run16Rows.map Grid.ofRows
private theorem box36653_1_gram281_run16_eq : (box36653_1_gram281_run8.bind (run row36653Orientation.signs 4 0x4086408564538053)) = box36653_1_gram281_run16 := by decide +kernel

private theorem box36653_1_gram281_run : box36653_1_gram280_left.bind (run row36653Orientation.signs 20 0x4086408564538053605254315380536031508530653053a8a3546052534053a8a384654343803180) = box36653_1_gram281_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x4086408564538053605254315380536031508530653053a8a3546052534053a8a384654343803180 box36653_1_gram281_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x4086408564538053605254315380536031508530653053a8 box36653_1_gram281_run8_eq (box36653_1_gram281_run16_eq))

def box36653_1_gram281 : Tree 11 := .close 20 0x4086408564538053605254315380536031508530653053a8a3546052534053a8a384654343803180
private theorem box36653_1_gram281_checked : box36653_1_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram280_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram281_run (by decide +kernel)

private def box36653_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram280_right.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a38461846483608340834380318081308210))).map Grid.toRows)
private def box36653_1_gram282_run0 : Option (Grid 11) := box36653_1_gram282_run0Rows.map Grid.ofRows
private theorem box36653_1_gram282_run0_eq : (box36653_1_gram280_right.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a38461846483608340834380318081308210)) = box36653_1_gram282_run0 := by decide +kernel

private def box36653_1_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram282_run0.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a384))).map Grid.toRows)
private def box36653_1_gram282_run8 : Option (Grid 11) := box36653_1_gram282_run8Rows.map Grid.ofRows
private theorem box36653_1_gram282_run8_eq : (box36653_1_gram282_run0.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a384)) = box36653_1_gram282_run8 := by decide +kernel

private def box36653_1_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram282_run8.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a2546143643154314380))).map Grid.toRows)
private def box36653_1_gram282_run16 : Option (Grid 11) := box36653_1_gram282_run16Rows.map Grid.ofRows
private theorem box36653_1_gram282_run16_eq : (box36653_1_gram282_run8.bind (run row36653Orientation.signs 8 0x50625032653132503150532053a832a8a354a2546143643154314380)) = box36653_1_gram282_run16 := by decide +kernel

private def box36653_1_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram282_run16.bind (run row36653Orientation.signs 6 0x506250326531325031505320))).map Grid.toRows)
private def box36653_1_gram282_run24 : Option (Grid 11) := box36653_1_gram282_run24Rows.map Grid.ofRows
private theorem box36653_1_gram282_run24_eq : (box36653_1_gram282_run16.bind (run row36653Orientation.signs 6 0x506250326531325031505320)) = box36653_1_gram282_run24 := by decide +kernel

private theorem box36653_1_gram282_run : box36653_1_gram280_right.bind (run row36653Orientation.signs 30 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a38461846483608340834380318081308210) = box36653_1_gram282_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a38461846483608340834380318081308210 box36653_1_gram282_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a384 box36653_1_gram282_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x50625032653132503150532053a832a8a354a2546143643154314380 box36653_1_gram282_run16_eq (box36653_1_gram282_run24_eq)))

def box36653_1_gram282 : Tree 11 := .close 30 0x50625032653132503150532053a832a8a354a25461436431543143803260315053406120421053a84286a38461846483608340834380318081308210
private theorem box36653_1_gram282_checked : box36653_1_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram280_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram282_run (by decide +kernel)

def box36653_1_gram280 : Tree 11 := .split 6 0x541053a84083438040512150 0 8 (169159435637610) box36653_1_gram281 box36653_1_gram282
private theorem box36653_1_gram280_checked : box36653_1_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram276_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram280_run box36653_1_gram280_left_eq box36653_1_gram280_right_eq box36653_1_gram281_checked box36653_1_gram282_checked

def box36653_1_gram276 : Tree 11 := .split 0 0x0 0 5 (117323378788146) box36653_1_gram277 box36653_1_gram280
private theorem box36653_1_gram276_checked : box36653_1_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram275_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram276_run box36653_1_gram276_left_eq box36653_1_gram276_right_eq box36653_1_gram277_checked box36653_1_gram280_checked

private def box36653_1_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram275_right.bind (run row36653Orientation.signs 8 0x60436052405150836543438553a4a35453404385a38443805340541040834380405154a853a8))).map Grid.toRows)
private def box36653_1_gram283_run0 : Option (Grid 11) := box36653_1_gram283_run0Rows.map Grid.ofRows
private theorem box36653_1_gram283_run0_eq : (box36653_1_gram275_right.bind (run row36653Orientation.signs 8 0x60436052405150836543438553a4a35453404385a38443805340541040834380405154a853a8)) = box36653_1_gram283_run0 := by decide +kernel

private def box36653_1_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram283_run0.bind (run row36653Orientation.signs 8 0x60436052405150836543438553a4a35453404385a384))).map Grid.toRows)
private def box36653_1_gram283_run8 : Option (Grid 11) := box36653_1_gram283_run8Rows.map Grid.ofRows
private theorem box36653_1_gram283_run8_eq : (box36653_1_gram283_run0.bind (run row36653Orientation.signs 8 0x60436052405150836543438553a4a35453404385a384)) = box36653_1_gram283_run8 := by decide +kernel

private def box36653_1_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram283_run8.bind (run row36653Orientation.signs 3 0x604360524051))).map Grid.toRows)
private def box36653_1_gram283_run16 : Option (Grid 11) := box36653_1_gram283_run16Rows.map Grid.ofRows
private theorem box36653_1_gram283_run16_eq : (box36653_1_gram283_run8.bind (run row36653Orientation.signs 3 0x604360524051)) = box36653_1_gram283_run16 := by decide +kernel

private theorem box36653_1_gram283_run : box36653_1_gram275_right.bind (run row36653Orientation.signs 19 0x60436052405150836543438553a4a35453404385a38443805340541040834380405154a853a8) = box36653_1_gram283_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x60436052405150836543438553a4a35453404385a38443805340541040834380405154a853a8 box36653_1_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60436052405150836543438553a4a35453404385a384 box36653_1_gram283_run8_eq (box36653_1_gram283_run16_eq))

def box36653_1_gram283 : Tree 11 := .close 19 0x60436052405150836543438553a4a35453404385a38443805340541040834380405154a853a8
private theorem box36653_1_gram283_checked : box36653_1_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram275_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram283_run (by decide +kernel)

def box36653_1_gram275 : Tree 11 := .split 4 0x5310408331808130 5 8 (-39569293513950) box36653_1_gram276 box36653_1_gram283
private theorem box36653_1_gram275_checked : box36653_1_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram259_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram275_run box36653_1_gram275_left_eq box36653_1_gram275_right_eq box36653_1_gram276_checked box36653_1_gram283_checked

def box36653_1_gram259 : Tree 11 := .split 0 0x0 0 8 (143241407212878) box36653_1_gram260 box36653_1_gram275
theorem box36653_1_gram259_checked : box36653_1_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram258_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram259_run box36653_1_gram259_left_eq box36653_1_gram259_right_eq box36653_1_gram260_checked box36653_1_gram275_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
