module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram102_right.bind (run row27758Orientation.signs 2 0x43966194))).map Grid.toRows)
private def box27758_13_gram136_run0 : Option (Grid 12) := box27758_13_gram136_run0Rows.map Grid.ofRows
private theorem box27758_13_gram136_run0_eq : (box27758_13_gram102_right.bind (run row27758Orientation.signs 2 0x43966194)) = box27758_13_gram136_run0 := by decide +kernel

private theorem box27758_13_gram136_run : box27758_13_gram102_right.bind (run row27758Orientation.signs 2 0x43966194) = box27758_13_gram136_run0 :=
  box27758_13_gram136_run0_eq

private def box27758_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram136_run0 0 0 1 9 (170760264365659) false).map Grid.toRows)
private def box27758_13_gram136_left : Option (Grid 12) := box27758_13_gram136_leftRows.map Grid.ofRows
private theorem box27758_13_gram136_left_eq : splitChild? row27758Orientation.signs box27758_13_gram136_run0 0 0 1 9 (170760264365659) false = box27758_13_gram136_left := by decide +kernel

private def box27758_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram136_run0 0 0 1 9 (170760264365659) true).map Grid.toRows)
private def box27758_13_gram136_right : Option (Grid 12) := box27758_13_gram136_rightRows.map Grid.ofRows
private theorem box27758_13_gram136_right_eq : splitChild? row27758Orientation.signs box27758_13_gram136_run0 0 0 1 9 (170760264365659) true = box27758_13_gram136_right := by decide +kernel

private def box27758_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram136_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_13_gram137_run0 : Option (Grid 12) := box27758_13_gram137_run0Rows.map Grid.ofRows
private theorem box27758_13_gram137_run0_eq : (box27758_13_gram136_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_13_gram137_run0 := by decide +kernel

private theorem box27758_13_gram137_run : box27758_13_gram136_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_13_gram137_run0 :=
  box27758_13_gram137_run0_eq

private def box27758_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram137_run0 0 0 4 6 (-53843290103757) false).map Grid.toRows)
private def box27758_13_gram137_left : Option (Grid 12) := box27758_13_gram137_leftRows.map Grid.ofRows
private theorem box27758_13_gram137_left_eq : splitChild? row27758Orientation.signs box27758_13_gram137_run0 0 0 4 6 (-53843290103757) false = box27758_13_gram137_left := by decide +kernel

private def box27758_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram137_run0 0 0 4 6 (-53843290103757) true).map Grid.toRows)
private def box27758_13_gram137_right : Option (Grid 12) := box27758_13_gram137_rightRows.map Grid.ofRows
private theorem box27758_13_gram137_right_eq : splitChild? row27758Orientation.signs box27758_13_gram137_run0 0 0 4 6 (-53843290103757) true = box27758_13_gram137_right := by decide +kernel

private def box27758_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram137_left.bind (run row27758Orientation.signs 2 0x53414396))).map Grid.toRows)
private def box27758_13_gram138_run0 : Option (Grid 12) := box27758_13_gram138_run0Rows.map Grid.ofRows
private theorem box27758_13_gram138_run0_eq : (box27758_13_gram137_left.bind (run row27758Orientation.signs 2 0x53414396)) = box27758_13_gram138_run0 := by decide +kernel

private theorem box27758_13_gram138_run : box27758_13_gram137_left.bind (run row27758Orientation.signs 2 0x53414396) = box27758_13_gram138_run0 :=
  box27758_13_gram138_run0_eq

private def box27758_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram138_run0 0 0 1 9 (151660403630702) false).map Grid.toRows)
private def box27758_13_gram138_left : Option (Grid 12) := box27758_13_gram138_leftRows.map Grid.ofRows
private theorem box27758_13_gram138_left_eq : splitChild? row27758Orientation.signs box27758_13_gram138_run0 0 0 1 9 (151660403630702) false = box27758_13_gram138_left := by decide +kernel

private def box27758_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram138_run0 0 0 1 9 (151660403630702) true).map Grid.toRows)
private def box27758_13_gram138_right : Option (Grid 12) := box27758_13_gram138_rightRows.map Grid.ofRows
private theorem box27758_13_gram138_right_eq : splitChild? row27758Orientation.signs box27758_13_gram138_run0 0 0 1 9 (151660403630702) true = box27758_13_gram138_right := by decide +kernel

private def box27758_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram138_left.bind (run row27758Orientation.signs 9 0x618465938493854161948193439150919541))).map Grid.toRows)
private def box27758_13_gram139_run0 : Option (Grid 12) := box27758_13_gram139_run0Rows.map Grid.ofRows
private theorem box27758_13_gram139_run0_eq : (box27758_13_gram138_left.bind (run row27758Orientation.signs 9 0x618465938493854161948193439150919541)) = box27758_13_gram139_run0 := by decide +kernel

private theorem box27758_13_gram139_run : box27758_13_gram138_left.bind (run row27758Orientation.signs 9 0x618465938493854161948193439150919541) = box27758_13_gram139_run0 :=
  box27758_13_gram139_run0_eq

private def box27758_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram139_run0 0 0 4 6 (-64923054084601) false).map Grid.toRows)
private def box27758_13_gram139_left : Option (Grid 12) := box27758_13_gram139_leftRows.map Grid.ofRows
private theorem box27758_13_gram139_left_eq : splitChild? row27758Orientation.signs box27758_13_gram139_run0 0 0 4 6 (-64923054084601) false = box27758_13_gram139_left := by decide +kernel

private def box27758_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram139_run0 0 0 4 6 (-64923054084601) true).map Grid.toRows)
private def box27758_13_gram139_right : Option (Grid 12) := box27758_13_gram139_rightRows.map Grid.ofRows
private theorem box27758_13_gram139_right_eq : splitChild? row27758Orientation.signs box27758_13_gram139_run0 0 0 4 6 (-64923054084601) true = box27758_13_gram139_right := by decide +kernel

private def box27758_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram139_left.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085a6a48686a5a165a184a084a0646593a861a451534185ba4396a18686a5a861a840a165a461a061864165416031a16563946094b584618485936593849380438641654153414031439663946194))).map Grid.toRows)
private def box27758_13_gram140_run0 : Option (Grid 12) := box27758_13_gram140_run0Rows.map Grid.ofRows
private theorem box27758_13_gram140_run0_eq : (box27758_13_gram139_left.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085a6a48686a5a165a184a084a0646593a861a451534185ba4396a18686a5a861a840a165a461a061864165416031a16563946094b584618485936593849380438641654153414031439663946194)) = box27758_13_gram140_run0 := by decide +kernel

private def box27758_13_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram140_run0.bind (run row27758Orientation.signs 11 0x84a1a4818451a45085a6a48686a5a165a184a084a064))).map Grid.toRows)
private def box27758_13_gram140_run32 : Option (Grid 12) := box27758_13_gram140_run32Rows.map Grid.ofRows
private theorem box27758_13_gram140_run32_eq : (box27758_13_gram140_run0.bind (run row27758Orientation.signs 11 0x84a1a4818451a45085a6a48686a5a165a184a084a064)) = box27758_13_gram140_run32 := by decide +kernel

private theorem box27758_13_gram140_run : box27758_13_gram139_left.bind (run row27758Orientation.signs 43 0x84a1a4818451a45085a6a48686a5a165a184a084a0646593a861a451534185ba4396a18686a5a861a840a165a461a061864165416031a16563946094b584618485936593849380438641654153414031439663946194) = box27758_13_gram140_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x84a1a4818451a45085a6a48686a5a165a184a084a0646593a861a451534185ba4396a18686a5a861a840a165a461a061864165416031a16563946094b584618485936593849380438641654153414031439663946194 box27758_13_gram140_run0_eq (box27758_13_gram140_run32_eq)

def box27758_13_gram140 : Tree 12 := .close 43 0x84a1a4818451a45085a6a48686a5a165a184a084a0646593a861a451534185ba4396a18686a5a861a840a165a461a061864165416031a16563946094b584618485936593849380438641654153414031439663946194
private theorem box27758_13_gram140_checked : box27758_13_gram140.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram140_run (by decide +kernel)

private def box27758_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram139_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541))).map Grid.toRows)
private def box27758_13_gram141_run0 : Option (Grid 12) := box27758_13_gram141_run0Rows.map Grid.ofRows
private theorem box27758_13_gram141_run0_eq : (box27758_13_gram139_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541)) = box27758_13_gram141_run0 := by decide +kernel

private theorem box27758_13_gram141_run : box27758_13_gram139_right.bind (run row27758Orientation.signs 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541) = box27758_13_gram141_run0 :=
  box27758_13_gram141_run0_eq

def box27758_13_gram141 : Tree 12 := .close 17 0x85a68694859365938493a8718741654153414396a165639471946194618497646541
private theorem box27758_13_gram141_checked : box27758_13_gram141.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram141_run (by decide +kernel)

def box27758_13_gram139 : Tree 12 := .split 9 0x618465938493854161948193439150919541 4 6 (-64923054084601) box27758_13_gram140 box27758_13_gram141
private theorem box27758_13_gram139_checked : box27758_13_gram139.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram139_run box27758_13_gram139_left_eq box27758_13_gram139_right_eq box27758_13_gram140_checked box27758_13_gram141_checked

private def box27758_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram138_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541))).map Grid.toRows)
private def box27758_13_gram142_run0 : Option (Grid 12) := box27758_13_gram142_run0Rows.map Grid.ofRows
private theorem box27758_13_gram142_run0_eq : (box27758_13_gram138_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541)) = box27758_13_gram142_run0 := by decide +kernel

private theorem box27758_13_gram142_run : box27758_13_gram138_right.bind (run row27758Orientation.signs 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541) = box27758_13_gram142_run0 :=
  box27758_13_gram142_run0_eq

def box27758_13_gram142 : Tree 12 := .close 17 0x85a685936593a841864165415341a495a16561946184659384938193654343919541
private theorem box27758_13_gram142_checked : box27758_13_gram142.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram142_run (by decide +kernel)

def box27758_13_gram138 : Tree 12 := .split 2 0x53414396 1 9 (151660403630702) box27758_13_gram139 box27758_13_gram142
private theorem box27758_13_gram138_checked : box27758_13_gram138.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram138_run box27758_13_gram138_left_eq box27758_13_gram138_right_eq box27758_13_gram139_checked box27758_13_gram142_checked

private def box27758_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram137_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_13_gram143_run0 : Option (Grid 12) := box27758_13_gram143_run0Rows.map Grid.ofRows
private theorem box27758_13_gram143_run0_eq : (box27758_13_gram137_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_13_gram143_run0 := by decide +kernel

private theorem box27758_13_gram143_run : box27758_13_gram137_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_13_gram143_run0 :=
  box27758_13_gram143_run0_eq

def box27758_13_gram143 : Tree 12 := .close 2 0x94314396
private theorem box27758_13_gram143_checked : box27758_13_gram143.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram143_run (by decide +kernel)

def box27758_13_gram137 : Tree 12 := .split 1 0x4391 4 6 (-53843290103757) box27758_13_gram138 box27758_13_gram143
private theorem box27758_13_gram137_checked : box27758_13_gram137.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram136_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram137_run box27758_13_gram137_left_eq box27758_13_gram137_right_eq box27758_13_gram138_checked box27758_13_gram143_checked

private def box27758_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram136_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391))).map Grid.toRows)
private def box27758_13_gram144_run0 : Option (Grid 12) := box27758_13_gram144_run0Rows.map Grid.ofRows
private theorem box27758_13_gram144_run0_eq : (box27758_13_gram136_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391)) = box27758_13_gram144_run0 := by decide +kernel

private theorem box27758_13_gram144_run : box27758_13_gram136_right.bind (run row27758Orientation.signs 6 0x109661848493819391434391) = box27758_13_gram144_run0 :=
  box27758_13_gram144_run0_eq

def box27758_13_gram144 : Tree 12 := .close 6 0x109661848493819391434391
private theorem box27758_13_gram144_checked : box27758_13_gram144.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram136_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram144_run (by decide +kernel)

def box27758_13_gram136 : Tree 12 := .split 2 0x43966194 1 9 (170760264365659) box27758_13_gram137 box27758_13_gram144
theorem box27758_13_gram136_checked : box27758_13_gram136.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram136_run box27758_13_gram136_left_eq box27758_13_gram136_right_eq box27758_13_gram137_checked box27758_13_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
