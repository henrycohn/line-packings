module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram520_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_13_gram521_run0 : Option (Grid 11) := box36653_13_gram521_run0Rows.map Grid.ofRows
private theorem box36653_13_gram521_run0_eq : (box36653_13_gram520_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_13_gram521_run0 := by decide +kernel

private theorem box36653_13_gram521_run : box36653_13_gram520_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_13_gram521_run0 :=
  box36653_13_gram521_run0_eq

private def box36653_13_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_run0 0 0 0 8 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram521_left : Option (Grid 11) := box36653_13_gram521_leftRows.map Grid.ofRows
private theorem box36653_13_gram521_left_eq : splitChild? row36653Orientation.signs box36653_13_gram521_run0 0 0 0 8 (150724620255937) false = box36653_13_gram521_left := by decide +kernel

private def box36653_13_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_run0 0 0 0 8 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram521_right : Option (Grid 11) := box36653_13_gram521_rightRows.map Grid.ofRows
private theorem box36653_13_gram521_right_eq : splitChild? row36653Orientation.signs box36653_13_gram521_run0 0 0 0 8 (150724620255937) true = box36653_13_gram521_right := by decide +kernel

private theorem box36653_13_gram522_run : box36653_13_gram521_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram521_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram521_left

private def box36653_13_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_left 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram522_left : Option (Grid 11) := box36653_13_gram522_leftRows.map Grid.ofRows
private theorem box36653_13_gram522_left_eq : splitChild? row36653Orientation.signs box36653_13_gram521_left 0 0 5 8 (-51702171059240) false = box36653_13_gram522_left := by decide +kernel

private def box36653_13_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_left 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram522_right : Option (Grid 11) := box36653_13_gram522_rightRows.map Grid.ofRows
private theorem box36653_13_gram522_right_eq : splitChild? row36653Orientation.signs box36653_13_gram521_left 0 0 5 8 (-51702171059240) true = box36653_13_gram522_right := by decide +kernel

private def box36653_13_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram522_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram523_run0 : Option (Grid 11) := box36653_13_gram523_run0Rows.map Grid.ofRows
private theorem box36653_13_gram523_run0_eq : (box36653_13_gram522_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram523_run0 := by decide +kernel

private theorem box36653_13_gram523_run : box36653_13_gram522_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram523_run0 :=
  box36653_13_gram523_run0_eq

private def box36653_13_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram523_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram523_left : Option (Grid 11) := box36653_13_gram523_leftRows.map Grid.ofRows
private theorem box36653_13_gram523_left_eq : splitChild? row36653Orientation.signs box36653_13_gram523_run0 0 0 0 5 (125969007956762) false = box36653_13_gram523_left := by decide +kernel

private def box36653_13_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram523_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram523_right : Option (Grid 11) := box36653_13_gram523_rightRows.map Grid.ofRows
private theorem box36653_13_gram523_right_eq : splitChild? row36653Orientation.signs box36653_13_gram523_run0 0 0 0 5 (125969007956762) true = box36653_13_gram523_right := by decide +kernel

private def box36653_13_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram523_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram524_run0 : Option (Grid 11) := box36653_13_gram524_run0Rows.map Grid.ofRows
private theorem box36653_13_gram524_run0_eq : (box36653_13_gram523_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram524_run0 := by decide +kernel

private theorem box36653_13_gram524_run : box36653_13_gram523_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram524_run0 :=
  box36653_13_gram524_run0_eq

private def box36653_13_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram524_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram524_left : Option (Grid 11) := box36653_13_gram524_leftRows.map Grid.ofRows
private theorem box36653_13_gram524_left_eq : splitChild? row36653Orientation.signs box36653_13_gram524_run0 0 0 0 8 (125969007956762) false = box36653_13_gram524_left := by decide +kernel

private def box36653_13_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram524_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram524_right : Option (Grid 11) := box36653_13_gram524_rightRows.map Grid.ofRows
private theorem box36653_13_gram524_right_eq : splitChild? row36653Orientation.signs box36653_13_gram524_run0 0 0 0 8 (125969007956762) true = box36653_13_gram524_right := by decide +kernel

private def box36653_13_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram524_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram525_run0 : Option (Grid 11) := box36653_13_gram525_run0Rows.map Grid.ofRows
private theorem box36653_13_gram525_run0_eq : (box36653_13_gram524_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram525_run0 := by decide +kernel

private theorem box36653_13_gram525_run : box36653_13_gram524_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram525_run0 :=
  box36653_13_gram525_run0_eq

private def box36653_13_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram525_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram525_left : Option (Grid 11) := box36653_13_gram525_leftRows.map Grid.ofRows
private theorem box36653_13_gram525_left_eq : splitChild? row36653Orientation.signs box36653_13_gram525_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram525_left := by decide +kernel

private def box36653_13_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram525_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram525_right : Option (Grid 11) := box36653_13_gram525_rightRows.map Grid.ofRows
private theorem box36653_13_gram525_right_eq : splitChild? row36653Orientation.signs box36653_13_gram525_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram525_right := by decide +kernel

private def box36653_13_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram525_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_13_gram526_run0 : Option (Grid 11) := box36653_13_gram526_run0Rows.map Grid.ofRows
private theorem box36653_13_gram526_run0_eq : (box36653_13_gram525_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_13_gram526_run0 := by decide +kernel

private theorem box36653_13_gram526_run : box36653_13_gram525_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_13_gram526_run0 :=
  box36653_13_gram526_run0_eq

def box36653_13_gram526 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_13_gram526_checked : box36653_13_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram525_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram526_run (by decide +kernel)

private def box36653_13_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram525_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram527_run0 : Option (Grid 11) := box36653_13_gram527_run0Rows.map Grid.ofRows
private theorem box36653_13_gram527_run0_eq : (box36653_13_gram525_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram527_run0 := by decide +kernel

private theorem box36653_13_gram527_run : box36653_13_gram525_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram527_run0 :=
  box36653_13_gram527_run0_eq

def box36653_13_gram527 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram527_checked : box36653_13_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram525_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram527_run (by decide +kernel)

def box36653_13_gram525 : Tree 11 := .split 3 0x531031808150 5 8 (-76457783358415) box36653_13_gram526 box36653_13_gram527
private theorem box36653_13_gram525_checked : box36653_13_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram524_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram525_run box36653_13_gram525_left_eq box36653_13_gram525_right_eq box36653_13_gram526_checked box36653_13_gram527_checked

private def box36653_13_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram524_right.bind (run row36653Orientation.signs 3 0x531040833180))).map Grid.toRows)
private def box36653_13_gram528_run0 : Option (Grid 11) := box36653_13_gram528_run0Rows.map Grid.ofRows
private theorem box36653_13_gram528_run0_eq : (box36653_13_gram524_right.bind (run row36653Orientation.signs 3 0x531040833180)) = box36653_13_gram528_run0 := by decide +kernel

private theorem box36653_13_gram528_run : box36653_13_gram524_right.bind (run row36653Orientation.signs 3 0x531040833180) = box36653_13_gram528_run0 :=
  box36653_13_gram528_run0_eq

private def box36653_13_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram528_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram528_left : Option (Grid 11) := box36653_13_gram528_leftRows.map Grid.ofRows
private theorem box36653_13_gram528_left_eq : splitChild? row36653Orientation.signs box36653_13_gram528_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram528_left := by decide +kernel

private def box36653_13_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram528_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram528_right : Option (Grid 11) := box36653_13_gram528_rightRows.map Grid.ofRows
private theorem box36653_13_gram528_right_eq : splitChild? row36653Orientation.signs box36653_13_gram528_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram528_right := by decide +kernel

private def box36653_13_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram528_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram529_run0 : Option (Grid 11) := box36653_13_gram529_run0Rows.map Grid.ofRows
private theorem box36653_13_gram529_run0_eq : (box36653_13_gram528_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram529_run0 := by decide +kernel

private theorem box36653_13_gram529_run : box36653_13_gram528_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram529_run0 :=
  box36653_13_gram529_run0_eq

private def box36653_13_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram529_run0 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram529_left : Option (Grid 11) := box36653_13_gram529_leftRows.map Grid.ofRows
private theorem box36653_13_gram529_left_eq : splitChild? row36653Orientation.signs box36653_13_gram529_run0 0 0 0 8 (138346814106349) false = box36653_13_gram529_left := by decide +kernel

private def box36653_13_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram529_run0 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram529_right : Option (Grid 11) := box36653_13_gram529_rightRows.map Grid.ofRows
private theorem box36653_13_gram529_right_eq : splitChild? row36653Orientation.signs box36653_13_gram529_run0 0 0 0 8 (138346814106349) true = box36653_13_gram529_right := by decide +kernel

private def box36653_13_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram529_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052a3424380421053a84286a285a3846483408153804380825081508210))).map Grid.toRows)
private def box36653_13_gram530_run0 : Option (Grid 11) := box36653_13_gram530_run0Rows.map Grid.ofRows
private theorem box36653_13_gram530_run0_eq : (box36653_13_gram529_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052a3424380421053a84286a285a3846483408153804380825081508210)) = box36653_13_gram530_run0 := by decide +kernel

private def box36653_13_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram530_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052a3424380421053a84286a285))).map Grid.toRows)
private def box36653_13_gram530_run8 : Option (Grid 11) := box36653_13_gram530_run8Rows.map Grid.ofRows
private theorem box36653_13_gram530_run8_eq : (box36653_13_gram530_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052a3424380421053a84286a285)) = box36653_13_gram530_run8 := by decide +kernel

private def box36653_13_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram530_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_13_gram530_run16 : Option (Grid 11) := box36653_13_gram530_run16Rows.map Grid.ofRows
private theorem box36653_13_gram530_run16_eq : (box36653_13_gram530_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_13_gram530_run16 := by decide +kernel

private theorem box36653_13_gram530_run : box36653_13_gram529_left.bind (run row36653Orientation.signs 19 0x80a5a085a0835083a052a3424380421053a84286a285a3846483408153804380825081508210) = box36653_13_gram530_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80a5a085a0835083a052a3424380421053a84286a285a3846483408153804380825081508210 box36653_13_gram530_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a085a0835083a052a3424380421053a84286a285 box36653_13_gram530_run8_eq (box36653_13_gram530_run16_eq))

def box36653_13_gram530 : Tree 11 := .close 19 0x80a5a085a0835083a052a3424380421053a84286a285a3846483408153804380825081508210
private theorem box36653_13_gram530_checked : box36653_13_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram529_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram530_run (by decide +kernel)

private def box36653_13_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram529_right.bind (run row36653Orientation.signs 8 0x53a8a3424380326042104286a28564834083538043808210))).map Grid.toRows)
private def box36653_13_gram531_run0 : Option (Grid 11) := box36653_13_gram531_run0Rows.map Grid.ofRows
private theorem box36653_13_gram531_run0_eq : (box36653_13_gram529_right.bind (run row36653Orientation.signs 8 0x53a8a3424380326042104286a28564834083538043808210)) = box36653_13_gram531_run0 := by decide +kernel

private def box36653_13_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram531_run0.bind (run row36653Orientation.signs 4 0x53a8a34243803260))).map Grid.toRows)
private def box36653_13_gram531_run8 : Option (Grid 11) := box36653_13_gram531_run8Rows.map Grid.ofRows
private theorem box36653_13_gram531_run8_eq : (box36653_13_gram531_run0.bind (run row36653Orientation.signs 4 0x53a8a34243803260)) = box36653_13_gram531_run8 := by decide +kernel

private theorem box36653_13_gram531_run : box36653_13_gram529_right.bind (run row36653Orientation.signs 12 0x53a8a3424380326042104286a28564834083538043808210) = box36653_13_gram531_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3424380326042104286a28564834083538043808210 box36653_13_gram531_run0_eq (box36653_13_gram531_run8_eq)

def box36653_13_gram531 : Tree 11 := .close 12 0x53a8a3424380326042104286a28564834083538043808210
private theorem box36653_13_gram531_checked : box36653_13_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram529_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram531_run (by decide +kernel)

def box36653_13_gram529 : Tree 11 := .split 3 0x531031808150 0 8 (138346814106349) box36653_13_gram530 box36653_13_gram531
private theorem box36653_13_gram529_checked : box36653_13_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram528_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram529_run box36653_13_gram529_left_eq box36653_13_gram529_right_eq box36653_13_gram530_checked box36653_13_gram531_checked

private def box36653_13_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram528_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram532_run0 : Option (Grid 11) := box36653_13_gram532_run0Rows.map Grid.ofRows
private theorem box36653_13_gram532_run0_eq : (box36653_13_gram528_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram532_run0 := by decide +kernel

private theorem box36653_13_gram532_run : box36653_13_gram528_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram532_run0 :=
  box36653_13_gram532_run0_eq

def box36653_13_gram532 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram532_checked : box36653_13_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram528_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram532_run (by decide +kernel)

def box36653_13_gram528 : Tree 11 := .split 3 0x531040833180 5 8 (-76457783358415) box36653_13_gram529 box36653_13_gram532
private theorem box36653_13_gram528_checked : box36653_13_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram524_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram528_run box36653_13_gram528_left_eq box36653_13_gram528_right_eq box36653_13_gram529_checked box36653_13_gram532_checked

def box36653_13_gram524 : Tree 11 := .split 1 0x2150 0 8 (125969007956762) box36653_13_gram525 box36653_13_gram528
private theorem box36653_13_gram524_checked : box36653_13_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram523_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram524_run box36653_13_gram524_left_eq box36653_13_gram524_right_eq box36653_13_gram525_checked box36653_13_gram528_checked

private def box36653_13_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram523_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram533_run0 : Option (Grid 11) := box36653_13_gram533_run0Rows.map Grid.ofRows
private theorem box36653_13_gram533_run0_eq : (box36653_13_gram523_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram533_run0 := by decide +kernel

private theorem box36653_13_gram533_run : box36653_13_gram523_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram533_run0 :=
  box36653_13_gram533_run0_eq

private def box36653_13_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram533_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram533_left : Option (Grid 11) := box36653_13_gram533_leftRows.map Grid.ofRows
private theorem box36653_13_gram533_left_eq : splitChild? row36653Orientation.signs box36653_13_gram533_run0 0 0 0 8 (125969007956762) false = box36653_13_gram533_left := by decide +kernel

private def box36653_13_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram533_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram533_right : Option (Grid 11) := box36653_13_gram533_rightRows.map Grid.ofRows
private theorem box36653_13_gram533_right_eq : splitChild? row36653Orientation.signs box36653_13_gram533_run0 0 0 0 8 (125969007956762) true = box36653_13_gram533_right := by decide +kernel

private def box36653_13_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram533_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_13_gram534_run0 : Option (Grid 11) := box36653_13_gram534_run0Rows.map Grid.ofRows
private theorem box36653_13_gram534_run0_eq : (box36653_13_gram533_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_13_gram534_run0 := by decide +kernel

private theorem box36653_13_gram534_run : box36653_13_gram533_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_13_gram534_run0 :=
  box36653_13_gram534_run0_eq

private def box36653_13_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram534_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram534_left : Option (Grid 11) := box36653_13_gram534_leftRows.map Grid.ofRows
private theorem box36653_13_gram534_left_eq : splitChild? row36653Orientation.signs box36653_13_gram534_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram534_left := by decide +kernel

private def box36653_13_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram534_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram534_right : Option (Grid 11) := box36653_13_gram534_rightRows.map Grid.ofRows
private theorem box36653_13_gram534_right_eq : splitChild? row36653Orientation.signs box36653_13_gram534_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram534_right := by decide +kernel

private theorem box36653_13_gram535_run : box36653_13_gram534_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram534_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram534_left

private def box36653_13_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram534_left 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram535_left : Option (Grid 11) := box36653_13_gram535_leftRows.map Grid.ofRows
private theorem box36653_13_gram535_left_eq : splitChild? row36653Orientation.signs box36653_13_gram534_left 0 0 0 5 (138346814106349) false = box36653_13_gram535_left := by decide +kernel

private def box36653_13_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram534_left 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram535_right : Option (Grid 11) := box36653_13_gram535_rightRows.map Grid.ofRows
private theorem box36653_13_gram535_right_eq : splitChild? row36653Orientation.signs box36653_13_gram534_left 0 0 0 5 (138346814106349) true = box36653_13_gram535_right := by decide +kernel

private def box36653_13_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram535_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_13_gram536_run0 : Option (Grid 11) := box36653_13_gram536_run0Rows.map Grid.ofRows
private theorem box36653_13_gram536_run0_eq : (box36653_13_gram535_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_13_gram536_run0 := by decide +kernel

private def box36653_13_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram536_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_13_gram536_run8 : Option (Grid 11) := box36653_13_gram536_run8Rows.map Grid.ofRows
private theorem box36653_13_gram536_run8_eq : (box36653_13_gram536_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_13_gram536_run8 := by decide +kernel

private theorem box36653_13_gram536_run : box36653_13_gram535_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_13_gram536_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_13_gram536_run0_eq (box36653_13_gram536_run8_eq)

def box36653_13_gram536 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_13_gram536_checked : box36653_13_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram535_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram536_run (by decide +kernel)

private def box36653_13_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram535_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_13_gram537_run0 : Option (Grid 11) := box36653_13_gram537_run0Rows.map Grid.ofRows
private theorem box36653_13_gram537_run0_eq : (box36653_13_gram535_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a05253805310a285318082508150)) = box36653_13_gram537_run0 := by decide +kernel

private def box36653_13_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram537_run0.bind (run row36653Orientation.signs 6 0x83a0a380a34080a5a083a350))).map Grid.toRows)
private def box36653_13_gram537_run8 : Option (Grid 11) := box36653_13_gram537_run8Rows.map Grid.ofRows
private theorem box36653_13_gram537_run8_eq : (box36653_13_gram537_run0.bind (run row36653Orientation.signs 6 0x83a0a380a34080a5a083a350)) = box36653_13_gram537_run8 := by decide +kernel

private theorem box36653_13_gram537_run : box36653_13_gram535_right.bind (run row36653Orientation.signs 14 0x83a0a380a34080a5a083a350a085a05253805310a285318082508150) = box36653_13_gram537_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x83a0a380a34080a5a083a350a085a05253805310a285318082508150 box36653_13_gram537_run0_eq (box36653_13_gram537_run8_eq)

def box36653_13_gram537 : Tree 11 := .close 14 0x83a0a380a34080a5a083a350a085a05253805310a285318082508150
private theorem box36653_13_gram537_checked : box36653_13_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram535_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram537_run (by decide +kernel)

def box36653_13_gram535 : Tree 11 := .split 0 0x0 0 5 (138346814106349) box36653_13_gram536 box36653_13_gram537
private theorem box36653_13_gram535_checked : box36653_13_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram534_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram535_run box36653_13_gram535_left_eq box36653_13_gram535_right_eq box36653_13_gram536_checked box36653_13_gram537_checked

private def box36653_13_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram534_right.bind (run row36653Orientation.signs 8 0xa38553a8a38553a8a38553a8a3855380531053a8a285318082508150))).map Grid.toRows)
private def box36653_13_gram538_run0 : Option (Grid 11) := box36653_13_gram538_run0Rows.map Grid.ofRows
private theorem box36653_13_gram538_run0_eq : (box36653_13_gram534_right.bind (run row36653Orientation.signs 8 0xa38553a8a38553a8a38553a8a3855380531053a8a285318082508150)) = box36653_13_gram538_run0 := by decide +kernel

private def box36653_13_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram538_run0.bind (run row36653Orientation.signs 6 0xa38553a8a38553a8a38553a8))).map Grid.toRows)
private def box36653_13_gram538_run8 : Option (Grid 11) := box36653_13_gram538_run8Rows.map Grid.ofRows
private theorem box36653_13_gram538_run8_eq : (box36653_13_gram538_run0.bind (run row36653Orientation.signs 6 0xa38553a8a38553a8a38553a8)) = box36653_13_gram538_run8 := by decide +kernel

private theorem box36653_13_gram538_run : box36653_13_gram534_right.bind (run row36653Orientation.signs 14 0xa38553a8a38553a8a38553a8a3855380531053a8a285318082508150) = box36653_13_gram538_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa38553a8a38553a8a38553a8a3855380531053a8a285318082508150 box36653_13_gram538_run0_eq (box36653_13_gram538_run8_eq)

private def box36653_13_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram538_run8 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram538_left : Option (Grid 11) := box36653_13_gram538_leftRows.map Grid.ofRows
private theorem box36653_13_gram538_left_eq : splitChild? row36653Orientation.signs box36653_13_gram538_run8 0 0 0 5 (138346814106349) false = box36653_13_gram538_left := by decide +kernel

private def box36653_13_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram538_run8 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram538_right : Option (Grid 11) := box36653_13_gram538_rightRows.map Grid.ofRows
private theorem box36653_13_gram538_right_eq : splitChild? row36653Orientation.signs box36653_13_gram538_run8 0 0 0 5 (138346814106349) true = box36653_13_gram538_right := by decide +kernel

private def box36653_13_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram538_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150))).map Grid.toRows)
private def box36653_13_gram539_run0 : Option (Grid 11) := box36653_13_gram539_run0Rows.map Grid.ofRows
private theorem box36653_13_gram539_run0_eq : (box36653_13_gram538_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150)) = box36653_13_gram539_run0 := by decide +kernel

private theorem box36653_13_gram539_run : box36653_13_gram538_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150) = box36653_13_gram539_run0 :=
  box36653_13_gram539_run0_eq

def box36653_13_gram539 : Tree 11 := .close 7 0xa083a340a085a083a05240818150
private theorem box36653_13_gram539_checked : box36653_13_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram538_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram539_run (by decide +kernel)

private def box36653_13_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram538_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a385a085a083a052408153808150))).map Grid.toRows)
private def box36653_13_gram540_run0 : Option (Grid 11) := box36653_13_gram540_run0Rows.map Grid.ofRows
private theorem box36653_13_gram540_run0_eq : (box36653_13_gram538_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a385a085a083a052408153808150)) = box36653_13_gram540_run0 := by decide +kernel

private def box36653_13_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram540_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_13_gram540_run8 : Option (Grid 11) := box36653_13_gram540_run8Rows.map Grid.ofRows
private theorem box36653_13_gram540_run8_eq : (box36653_13_gram540_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_13_gram540_run8 := by decide +kernel

private theorem box36653_13_gram540_run : box36653_13_gram538_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a385a085a083a052408153808150) = box36653_13_gram540_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a385a085a083a052408153808150 box36653_13_gram540_run0_eq (box36653_13_gram540_run8_eq)

def box36653_13_gram540 : Tree 11 := .close 10 0x80a5a083a340a385a085a083a052408153808150
private theorem box36653_13_gram540_checked : box36653_13_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram538_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram540_run (by decide +kernel)

def box36653_13_gram538 : Tree 11 := .split 14 0xa38553a8a38553a8a38553a8a3855380531053a8a285318082508150 0 5 (138346814106349) box36653_13_gram539 box36653_13_gram540
private theorem box36653_13_gram538_checked : box36653_13_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram534_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram538_run box36653_13_gram538_left_eq box36653_13_gram538_right_eq box36653_13_gram539_checked box36653_13_gram540_checked

def box36653_13_gram534 : Tree 11 := .split 1 0x4380 5 8 (-76457783358415) box36653_13_gram535 box36653_13_gram538
private theorem box36653_13_gram534_checked : box36653_13_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram533_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram534_run box36653_13_gram534_left_eq box36653_13_gram534_right_eq box36653_13_gram535_checked box36653_13_gram538_checked

private def box36653_13_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram533_right.bind (run row36653Orientation.signs 5 0xa083a384648343804083))).map Grid.toRows)
private def box36653_13_gram541_run0 : Option (Grid 11) := box36653_13_gram541_run0Rows.map Grid.ofRows
private theorem box36653_13_gram541_run0_eq : (box36653_13_gram533_right.bind (run row36653Orientation.signs 5 0xa083a384648343804083)) = box36653_13_gram541_run0 := by decide +kernel

private theorem box36653_13_gram541_run : box36653_13_gram533_right.bind (run row36653Orientation.signs 5 0xa083a384648343804083) = box36653_13_gram541_run0 :=
  box36653_13_gram541_run0_eq

private def box36653_13_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram541_left : Option (Grid 11) := box36653_13_gram541_leftRows.map Grid.ofRows
private theorem box36653_13_gram541_left_eq : splitChild? row36653Orientation.signs box36653_13_gram541_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram541_left := by decide +kernel

private def box36653_13_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram541_right : Option (Grid 11) := box36653_13_gram541_rightRows.map Grid.ofRows
private theorem box36653_13_gram541_right_eq : splitChild? row36653Orientation.signs box36653_13_gram541_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram541_right := by decide +kernel

private theorem box36653_13_gram542_run : box36653_13_gram541_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram541_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram541_left

private def box36653_13_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_left 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram542_left : Option (Grid 11) := box36653_13_gram542_leftRows.map Grid.ofRows
private theorem box36653_13_gram542_left_eq : splitChild? row36653Orientation.signs box36653_13_gram541_left 0 0 0 5 (138346814106349) false = box36653_13_gram542_left := by decide +kernel

private def box36653_13_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_left 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram542_right : Option (Grid 11) := box36653_13_gram542_rightRows.map Grid.ofRows
private theorem box36653_13_gram542_right_eq : splitChild? row36653Orientation.signs box36653_13_gram541_left 0 0 0 5 (138346814106349) true = box36653_13_gram542_right := by decide +kernel

private def box36653_13_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram542_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320821042103210a1853180825081502150))).map Grid.toRows)
private def box36653_13_gram543_run0 : Option (Grid 11) := box36653_13_gram543_run0Rows.map Grid.ofRows
private theorem box36653_13_gram543_run0_eq : (box36653_13_gram542_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320821042103210a1853180825081502150)) = box36653_13_gram543_run0 := by decide +kernel

private def box36653_13_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram543_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320))).map Grid.toRows)
private def box36653_13_gram543_run8 : Option (Grid 11) := box36653_13_gram543_run8Rows.map Grid.ofRows
private theorem box36653_13_gram543_run8_eq : (box36653_13_gram543_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320)) = box36653_13_gram543_run8 := by decide +kernel

private def box36653_13_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram543_run8.bind (run row36653Orientation.signs 6 0x80a5a085a054a08350835431))).map Grid.toRows)
private def box36653_13_gram543_run16 : Option (Grid 11) := box36653_13_gram543_run16Rows.map Grid.ofRows
private theorem box36653_13_gram543_run16_eq : (box36653_13_gram543_run8.bind (run row36653Orientation.signs 6 0x80a5a085a054a08350835431)) = box36653_13_gram543_run16 := by decide +kernel

private theorem box36653_13_gram543_run : box36653_13_gram542_left.bind (run row36653Orientation.signs 22 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320821042103210a1853180825081502150) = box36653_13_gram543_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320821042103210a1853180825081502150 box36653_13_gram543_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320 box36653_13_gram543_run8_eq (box36653_13_gram543_run16_eq))

def box36653_13_gram543 : Tree 11 := .close 22 0x80a5a085a054a08350835431a321315053a8a3424286a28553805320821042103210a1853180825081502150
private theorem box36653_13_gram543_checked : box36653_13_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram542_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram543_run (by decide +kernel)

private def box36653_13_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram542_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a354543153a8a38453804380532032104051318081502150))).map Grid.toRows)
private def box36653_13_gram544_run0 : Option (Grid 11) := box36653_13_gram544_run0Rows.map Grid.ofRows
private theorem box36653_13_gram544_run0_eq : (box36653_13_gram542_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a354543153a8a38453804380532032104051318081502150)) = box36653_13_gram544_run0 := by decide +kernel

private def box36653_13_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram544_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a354543153a8a384))).map Grid.toRows)
private def box36653_13_gram544_run8 : Option (Grid 11) := box36653_13_gram544_run8Rows.map Grid.ofRows
private theorem box36653_13_gram544_run8_eq : (box36653_13_gram544_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a354543153a8a384)) = box36653_13_gram544_run8 := by decide +kernel

private theorem box36653_13_gram544_run : box36653_13_gram542_right.bind (run row36653Orientation.signs 16 0x53213250315053a8a354543153a8a38453804380532032104051318081502150) = box36653_13_gram544_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53213250315053a8a354543153a8a38453804380532032104051318081502150 box36653_13_gram544_run0_eq (box36653_13_gram544_run8_eq)

def box36653_13_gram544 : Tree 11 := .close 16 0x53213250315053a8a354543153a8a38453804380532032104051318081502150
private theorem box36653_13_gram544_checked : box36653_13_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram542_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram544_run (by decide +kernel)

def box36653_13_gram542 : Tree 11 := .split 0 0x0 0 5 (138346814106349) box36653_13_gram543 box36653_13_gram544
private theorem box36653_13_gram542_checked : box36653_13_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram541_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram542_run box36653_13_gram542_left_eq box36653_13_gram542_right_eq box36653_13_gram543_checked box36653_13_gram544_checked

private theorem box36653_13_gram545_run : box36653_13_gram541_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram541_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram541_right

private def box36653_13_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_right 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram545_left : Option (Grid 11) := box36653_13_gram545_leftRows.map Grid.ofRows
private theorem box36653_13_gram545_left_eq : splitChild? row36653Orientation.signs box36653_13_gram541_right 0 0 0 5 (138346814106349) false = box36653_13_gram545_left := by decide +kernel

private def box36653_13_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram541_right 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram545_right : Option (Grid 11) := box36653_13_gram545_rightRows.map Grid.ofRows
private theorem box36653_13_gram545_right_eq : splitChild? row36653Orientation.signs box36653_13_gram541_right 0 0 0 5 (138346814106349) true = box36653_13_gram545_right := by decide +kernel

private def box36653_13_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram545_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_13_gram546_run0 : Option (Grid 11) := box36653_13_gram546_run0Rows.map Grid.ofRows
private theorem box36653_13_gram546_run0_eq : (box36653_13_gram545_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_13_gram546_run0 := by decide +kernel

private theorem box36653_13_gram546_run : box36653_13_gram545_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_13_gram546_run0 :=
  box36653_13_gram546_run0_eq

def box36653_13_gram546 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_13_gram546_checked : box36653_13_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram545_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram546_run (by decide +kernel)

private def box36653_13_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram545_right.bind (run row36653Orientation.signs 8 0x853053a8a354543153a8a340a0525380438053203210a28540513180825081502150))).map Grid.toRows)
private def box36653_13_gram547_run0 : Option (Grid 11) := box36653_13_gram547_run0Rows.map Grid.ofRows
private theorem box36653_13_gram547_run0_eq : (box36653_13_gram545_right.bind (run row36653Orientation.signs 8 0x853053a8a354543153a8a340a0525380438053203210a28540513180825081502150)) = box36653_13_gram547_run0 := by decide +kernel

private def box36653_13_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram547_run0.bind (run row36653Orientation.signs 8 0x853053a8a354543153a8a340a05253804380))).map Grid.toRows)
private def box36653_13_gram547_run8 : Option (Grid 11) := box36653_13_gram547_run8Rows.map Grid.ofRows
private theorem box36653_13_gram547_run8_eq : (box36653_13_gram547_run0.bind (run row36653Orientation.signs 8 0x853053a8a354543153a8a340a05253804380)) = box36653_13_gram547_run8 := by decide +kernel

private def box36653_13_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram547_run8.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_13_gram547_run16 : Option (Grid 11) := box36653_13_gram547_run16Rows.map Grid.ofRows
private theorem box36653_13_gram547_run16_eq : (box36653_13_gram547_run8.bind (run row36653Orientation.signs 1 0x8530)) = box36653_13_gram547_run16 := by decide +kernel

private theorem box36653_13_gram547_run : box36653_13_gram545_right.bind (run row36653Orientation.signs 17 0x853053a8a354543153a8a340a0525380438053203210a28540513180825081502150) = box36653_13_gram547_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x853053a8a354543153a8a340a0525380438053203210a28540513180825081502150 box36653_13_gram547_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x853053a8a354543153a8a340a05253804380 box36653_13_gram547_run8_eq (box36653_13_gram547_run16_eq))

def box36653_13_gram547 : Tree 11 := .close 17 0x853053a8a354543153a8a340a0525380438053203210a28540513180825081502150
private theorem box36653_13_gram547_checked : box36653_13_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram545_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram547_run (by decide +kernel)

def box36653_13_gram545 : Tree 11 := .split 0 0x0 0 5 (138346814106349) box36653_13_gram546 box36653_13_gram547
private theorem box36653_13_gram545_checked : box36653_13_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram541_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram545_run box36653_13_gram545_left_eq box36653_13_gram545_right_eq box36653_13_gram546_checked box36653_13_gram547_checked

def box36653_13_gram541 : Tree 11 := .split 5 0xa083a384648343804083 5 8 (-76457783358415) box36653_13_gram542 box36653_13_gram545
private theorem box36653_13_gram541_checked : box36653_13_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram533_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram541_run box36653_13_gram541_left_eq box36653_13_gram541_right_eq box36653_13_gram542_checked box36653_13_gram545_checked

def box36653_13_gram533 : Tree 11 := .split 1 0x4051 0 8 (125969007956762) box36653_13_gram534 box36653_13_gram541
private theorem box36653_13_gram533_checked : box36653_13_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram523_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram533_run box36653_13_gram533_left_eq box36653_13_gram533_right_eq box36653_13_gram534_checked box36653_13_gram541_checked

def box36653_13_gram523 : Tree 11 := .split 1 0x53a8 0 5 (125969007956762) box36653_13_gram524 box36653_13_gram533
private theorem box36653_13_gram523_checked : box36653_13_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram522_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram523_run box36653_13_gram523_left_eq box36653_13_gram523_right_eq box36653_13_gram524_checked box36653_13_gram533_checked

private theorem box36653_13_gram548_run : box36653_13_gram522_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram522_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram522_right

private def box36653_13_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram522_right 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram548_left : Option (Grid 11) := box36653_13_gram548_leftRows.map Grid.ofRows
private theorem box36653_13_gram548_left_eq : splitChild? row36653Orientation.signs box36653_13_gram522_right 0 0 5 8 (-26946558760065) false = box36653_13_gram548_left := by decide +kernel

private def box36653_13_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram522_right 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram548_right : Option (Grid 11) := box36653_13_gram548_rightRows.map Grid.ofRows
private theorem box36653_13_gram548_right_eq : splitChild? row36653Orientation.signs box36653_13_gram522_right 0 0 5 8 (-26946558760065) true = box36653_13_gram548_right := by decide +kernel

private theorem box36653_13_gram549_run : box36653_13_gram548_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram548_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram548_left

private def box36653_13_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram548_left 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram549_left : Option (Grid 11) := box36653_13_gram549_leftRows.map Grid.ofRows
private theorem box36653_13_gram549_left_eq : splitChild? row36653Orientation.signs box36653_13_gram548_left 0 0 0 5 (125969007956762) false = box36653_13_gram549_left := by decide +kernel

private def box36653_13_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram548_left 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram549_right : Option (Grid 11) := box36653_13_gram549_rightRows.map Grid.ofRows
private theorem box36653_13_gram549_right_eq : splitChild? row36653Orientation.signs box36653_13_gram548_left 0 0 0 5 (125969007956762) true = box36653_13_gram549_right := by decide +kernel

private theorem box36653_13_gram550_run : box36653_13_gram549_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram549_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram549_left

private def box36653_13_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram549_left 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram550_left : Option (Grid 11) := box36653_13_gram550_leftRows.map Grid.ofRows
private theorem box36653_13_gram550_left_eq : splitChild? row36653Orientation.signs box36653_13_gram549_left 0 0 0 8 (125969007956762) false = box36653_13_gram550_left := by decide +kernel

private def box36653_13_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram549_left 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram550_right : Option (Grid 11) := box36653_13_gram550_rightRows.map Grid.ofRows
private theorem box36653_13_gram550_right_eq : splitChild? row36653Orientation.signs box36653_13_gram549_left 0 0 0 8 (125969007956762) true = box36653_13_gram550_right := by decide +kernel

private def box36653_13_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram550_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram551_run0 : Option (Grid 11) := box36653_13_gram551_run0Rows.map Grid.ofRows
private theorem box36653_13_gram551_run0_eq : (box36653_13_gram550_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram551_run0 := by decide +kernel

private theorem box36653_13_gram551_run : box36653_13_gram550_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram551_run0 :=
  box36653_13_gram551_run0_eq

def box36653_13_gram551 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram551_checked : box36653_13_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram550_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram551_run (by decide +kernel)

private def box36653_13_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram550_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram552_run0 : Option (Grid 11) := box36653_13_gram552_run0Rows.map Grid.ofRows
private theorem box36653_13_gram552_run0_eq : (box36653_13_gram550_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram552_run0 := by decide +kernel

private theorem box36653_13_gram552_run : box36653_13_gram550_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram552_run0 :=
  box36653_13_gram552_run0_eq

def box36653_13_gram552 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram552_checked : box36653_13_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram550_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram552_run (by decide +kernel)

def box36653_13_gram550 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram551 box36653_13_gram552
private theorem box36653_13_gram550_checked : box36653_13_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram549_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram550_run box36653_13_gram550_left_eq box36653_13_gram550_right_eq box36653_13_gram551_checked box36653_13_gram552_checked

private def box36653_13_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram549_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram553_run0 : Option (Grid 11) := box36653_13_gram553_run0Rows.map Grid.ofRows
private theorem box36653_13_gram553_run0_eq : (box36653_13_gram549_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram553_run0 := by decide +kernel

private theorem box36653_13_gram553_run : box36653_13_gram549_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram553_run0 :=
  box36653_13_gram553_run0_eq

private def box36653_13_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram553_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram553_left : Option (Grid 11) := box36653_13_gram553_leftRows.map Grid.ofRows
private theorem box36653_13_gram553_left_eq : splitChild? row36653Orientation.signs box36653_13_gram553_run0 0 0 0 8 (125969007956762) false = box36653_13_gram553_left := by decide +kernel

private def box36653_13_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram553_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram553_right : Option (Grid 11) := box36653_13_gram553_rightRows.map Grid.ofRows
private theorem box36653_13_gram553_right_eq : splitChild? row36653Orientation.signs box36653_13_gram553_run0 0 0 0 8 (125969007956762) true = box36653_13_gram553_right := by decide +kernel

private def box36653_13_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram553_left.bind (run row36653Orientation.signs 8 0x853053a85380a340a0524380a285405154808250))).map Grid.toRows)
private def box36653_13_gram554_run0 : Option (Grid 11) := box36653_13_gram554_run0Rows.map Grid.ofRows
private theorem box36653_13_gram554_run0_eq : (box36653_13_gram553_left.bind (run row36653Orientation.signs 8 0x853053a85380a340a0524380a285405154808250)) = box36653_13_gram554_run0 := by decide +kernel

private def box36653_13_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram554_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_13_gram554_run8 : Option (Grid 11) := box36653_13_gram554_run8Rows.map Grid.ofRows
private theorem box36653_13_gram554_run8_eq : (box36653_13_gram554_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_13_gram554_run8 := by decide +kernel

private theorem box36653_13_gram554_run : box36653_13_gram553_left.bind (run row36653Orientation.signs 10 0x853053a85380a340a0524380a285405154808250) = box36653_13_gram554_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a85380a340a0524380a285405154808250 box36653_13_gram554_run0_eq (box36653_13_gram554_run8_eq)

def box36653_13_gram554 : Tree 11 := .close 10 0x853053a85380a340a0524380a285405154808250
private theorem box36653_13_gram554_checked : box36653_13_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram553_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram554_run (by decide +kernel)

private def box36653_13_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram553_right.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8a385a285408340815380438082508150))).map Grid.toRows)
private def box36653_13_gram555_run0 : Option (Grid 11) := box36653_13_gram555_run0Rows.map Grid.ofRows
private theorem box36653_13_gram555_run0_eq : (box36653_13_gram553_right.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8a385a285408340815380438082508150)) = box36653_13_gram555_run0 := by decide +kernel

private def box36653_13_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram555_run0.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8))).map Grid.toRows)
private def box36653_13_gram555_run8 : Option (Grid 11) := box36653_13_gram555_run8Rows.map Grid.ofRows
private theorem box36653_13_gram555_run8_eq : (box36653_13_gram555_run0.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8)) = box36653_13_gram555_run8 := by decide +kernel

private def box36653_13_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram555_run8.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150))).map Grid.toRows)
private def box36653_13_gram555_run16 : Option (Grid 11) := box36653_13_gram555_run16Rows.map Grid.ofRows
private theorem box36653_13_gram555_run16_eq : (box36653_13_gram555_run8.bind (run row36653Orientation.signs 8 0x853053a850835380a34053a843855083a05240818150)) = box36653_13_gram555_run16 := by decide +kernel

private def box36653_13_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram555_run16.bind (run row36653Orientation.signs 3 0x853053a85083))).map Grid.toRows)
private def box36653_13_gram555_run24 : Option (Grid 11) := box36653_13_gram555_run24Rows.map Grid.ofRows
private theorem box36653_13_gram555_run24_eq : (box36653_13_gram555_run16.bind (run row36653Orientation.signs 3 0x853053a85083)) = box36653_13_gram555_run24 := by decide +kernel

private theorem box36653_13_gram555_run : box36653_13_gram553_right.bind (run row36653Orientation.signs 27 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8a385a285408340815380438082508150) = box36653_13_gram555_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8a385a285408340815380438082508150 box36653_13_gram555_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8 box36653_13_gram555_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x853053a850835380a34053a843855083a05240818150 box36653_13_gram555_run16_eq (box36653_13_gram555_run24_eq)))

def box36653_13_gram555 : Tree 11 := .close 27 0x853053a850835380a34053a843855083a05240818150a34053a8a3854385a0835083a05253a8a385a285408340815380438082508150
private theorem box36653_13_gram555_checked : box36653_13_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram553_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram555_run (by decide +kernel)

def box36653_13_gram553 : Tree 11 := .split 1 0x4051 0 8 (125969007956762) box36653_13_gram554 box36653_13_gram555
private theorem box36653_13_gram553_checked : box36653_13_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram549_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram553_run box36653_13_gram553_left_eq box36653_13_gram553_right_eq box36653_13_gram554_checked box36653_13_gram555_checked

def box36653_13_gram549 : Tree 11 := .split 0 0x0 0 5 (125969007956762) box36653_13_gram550 box36653_13_gram553
private theorem box36653_13_gram549_checked : box36653_13_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram548_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram549_run box36653_13_gram549_left_eq box36653_13_gram549_right_eq box36653_13_gram550_checked box36653_13_gram553_checked

private def box36653_13_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram548_right.bind (run row36653Orientation.signs 8 0xa08364a0a340a083a34053404380a052405154a853a8a285))).map Grid.toRows)
private def box36653_13_gram556_run0 : Option (Grid 11) := box36653_13_gram556_run0Rows.map Grid.ofRows
private theorem box36653_13_gram556_run0_eq : (box36653_13_gram548_right.bind (run row36653Orientation.signs 8 0xa08364a0a340a083a34053404380a052405154a853a8a285)) = box36653_13_gram556_run0 := by decide +kernel

private def box36653_13_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram556_run0.bind (run row36653Orientation.signs 4 0xa08364a0a340a083))).map Grid.toRows)
private def box36653_13_gram556_run8 : Option (Grid 11) := box36653_13_gram556_run8Rows.map Grid.ofRows
private theorem box36653_13_gram556_run8_eq : (box36653_13_gram556_run0.bind (run row36653Orientation.signs 4 0xa08364a0a340a083)) = box36653_13_gram556_run8 := by decide +kernel

private theorem box36653_13_gram556_run : box36653_13_gram548_right.bind (run row36653Orientation.signs 12 0xa08364a0a340a083a34053404380a052405154a853a8a285) = box36653_13_gram556_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa08364a0a340a083a34053404380a052405154a853a8a285 box36653_13_gram556_run0_eq (box36653_13_gram556_run8_eq)

private def box36653_13_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram556_run8 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram556_left : Option (Grid 11) := box36653_13_gram556_leftRows.map Grid.ofRows
private theorem box36653_13_gram556_left_eq : splitChild? row36653Orientation.signs box36653_13_gram556_run8 0 0 0 5 (125969007956762) false = box36653_13_gram556_left := by decide +kernel

private def box36653_13_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram556_run8 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram556_right : Option (Grid 11) := box36653_13_gram556_rightRows.map Grid.ofRows
private theorem box36653_13_gram556_right_eq : splitChild? row36653Orientation.signs box36653_13_gram556_run8 0 0 0 5 (125969007956762) true = box36653_13_gram556_right := by decide +kernel

private def box36653_13_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram556_left.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185a0524251405154a05380825081502150))).map Grid.toRows)
private def box36653_13_gram557_run0 : Option (Grid 11) := box36653_13_gram557_run0Rows.map Grid.ofRows
private theorem box36653_13_gram557_run0_eq : (box36653_13_gram556_left.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185a0524251405154a05380825081502150)) = box36653_13_gram557_run0 := by decide +kernel

private def box36653_13_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram557_run0.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185))).map Grid.toRows)
private def box36653_13_gram557_run8 : Option (Grid 11) := box36653_13_gram557_run8Rows.map Grid.ofRows
private theorem box36653_13_gram557_run8_eq : (box36653_13_gram557_run0.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185)) = box36653_13_gram557_run8 := by decide +kernel

private def box36653_13_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram557_run8.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251))).map Grid.toRows)
private def box36653_13_gram557_run16 : Option (Grid 11) := box36653_13_gram557_run16Rows.map Grid.ofRows
private theorem box36653_13_gram557_run16_eq : (box36653_13_gram557_run8.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251)) = box36653_13_gram557_run16 := by decide +kernel

private def box36653_13_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram557_run16.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0))).map Grid.toRows)
private def box36653_13_gram557_run24 : Option (Grid 11) := box36653_13_gram557_run24Rows.map Grid.ofRows
private theorem box36653_13_gram557_run24_eq : (box36653_13_gram557_run16.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385618442636043605264324251405154a0)) = box36653_13_gram557_run24 := by decide +kernel

private def box36653_13_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram557_run24.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385))).map Grid.toRows)
private def box36653_13_gram557_run32 : Option (Grid 11) := box36653_13_gram557_run32Rows.map Grid.ofRows
private theorem box36653_13_gram557_run32_eq : (box36653_13_gram557_run24.bind (run row36653Orientation.signs 8 0x643242514360216063403240542021a54385)) = box36653_13_gram557_run32 := by decide +kernel

private def box36653_13_gram557_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram557_run32.bind (run row36653Orientation.signs 1 0x6432))).map Grid.toRows)
private def box36653_13_gram557_run40 : Option (Grid 11) := box36653_13_gram557_run40Rows.map Grid.ofRows
private theorem box36653_13_gram557_run40_eq : (box36653_13_gram557_run32.bind (run row36653Orientation.signs 1 0x6432)) = box36653_13_gram557_run40 := by decide +kernel

private theorem box36653_13_gram557_run : box36653_13_gram556_left.bind (run row36653Orientation.signs 41 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185a0524251405154a05380825081502150) = box36653_13_gram557_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185a0524251405154a05380825081502150 box36653_13_gram557_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185 box36653_13_gram557_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251 box36653_13_gram557_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x643242514360216063403240542021a54385618442636043605264324251405154a0 box36653_13_gram557_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x643242514360216063403240542021a54385 box36653_13_gram557_run32_eq (box36653_13_gram557_run40_eq)))))

def box36653_13_gram557 : Tree 11 := .close 41 0x643242514360216063403240542021a54385618442636043605264324251405154a0a24032406584a0834263643254a14251405154a0a150a340324042864385a185a0524251405154a05380825081502150
private theorem box36653_13_gram557_checked : box36653_13_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram556_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram557_run (by decide +kernel)

private def box36653_13_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram556_right.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a3404385a285a18540515380825081502150))).map Grid.toRows)
private def box36653_13_gram558_run0 : Option (Grid 11) := box36653_13_gram558_run0Rows.map Grid.ofRows
private theorem box36653_13_gram558_run0_eq : (box36653_13_gram556_right.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a3404385a285a18540515380825081502150)) = box36653_13_gram558_run0 := by decide +kernel

private def box36653_13_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram558_run0.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a340))).map Grid.toRows)
private def box36653_13_gram558_run8 : Option (Grid 11) := box36653_13_gram558_run8Rows.map Grid.ofRows
private theorem box36653_13_gram558_run8_eq : (box36653_13_gram558_run0.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a340)) = box36653_13_gram558_run8 := by decide +kernel

private def box36653_13_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram558_run8.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260))).map Grid.toRows)
private def box36653_13_gram558_run16 : Option (Grid 11) := box36653_13_gram558_run16Rows.map Grid.ofRows
private theorem box36653_13_gram558_run16_eq : (box36653_13_gram558_run8.bind (run row36653Orientation.signs 8 0x6043405154a04286405164a054a03260)) = box36653_13_gram558_run16 := by decide +kernel

private theorem box36653_13_gram558_run : box36653_13_gram556_right.bind (run row36653Orientation.signs 24 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a3404385a285a18540515380825081502150) = box36653_13_gram558_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a3404385a285a18540515380825081502150 box36653_13_gram558_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a340 box36653_13_gram558_run8_eq (box36653_13_gram558_run16_eq))

private def box36653_13_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram558_run16 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram558_left : Option (Grid 11) := box36653_13_gram558_leftRows.map Grid.ofRows
private theorem box36653_13_gram558_left_eq : splitChild? row36653Orientation.signs box36653_13_gram558_run16 0 0 0 8 (125969007956762) false = box36653_13_gram558_left := by decide +kernel

private def box36653_13_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram558_run16 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram558_right : Option (Grid 11) := box36653_13_gram558_rightRows.map Grid.ofRows
private theorem box36653_13_gram558_right_eq : splitChild? row36653Orientation.signs box36653_13_gram558_run16 0 0 0 8 (125969007956762) true = box36653_13_gram558_right := by decide +kernel

private def box36653_13_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram558_left.bind (run row36653Orientation.signs 8 0x5420426354a14051a15032405420428664856584a08365436432405154a0538043808250425032406520))).map Grid.toRows)
private def box36653_13_gram559_run0 : Option (Grid 11) := box36653_13_gram559_run0Rows.map Grid.ofRows
private theorem box36653_13_gram559_run0_eq : (box36653_13_gram558_left.bind (run row36653Orientation.signs 8 0x5420426354a14051a15032405420428664856584a08365436432405154a0538043808250425032406520)) = box36653_13_gram559_run0 := by decide +kernel

private def box36653_13_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram559_run0.bind (run row36653Orientation.signs 8 0x5420426354a14051a15032405420428664856584a08365436432))).map Grid.toRows)
private def box36653_13_gram559_run8 : Option (Grid 11) := box36653_13_gram559_run8Rows.map Grid.ofRows
private theorem box36653_13_gram559_run8_eq : (box36653_13_gram559_run0.bind (run row36653Orientation.signs 8 0x5420426354a14051a15032405420428664856584a08365436432)) = box36653_13_gram559_run8 := by decide +kernel

private def box36653_13_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram559_run8.bind (run row36653Orientation.signs 5 0x5420426354a14051a150))).map Grid.toRows)
private def box36653_13_gram559_run16 : Option (Grid 11) := box36653_13_gram559_run16Rows.map Grid.ofRows
private theorem box36653_13_gram559_run16_eq : (box36653_13_gram559_run8.bind (run row36653Orientation.signs 5 0x5420426354a14051a150)) = box36653_13_gram559_run16 := by decide +kernel

private theorem box36653_13_gram559_run : box36653_13_gram558_left.bind (run row36653Orientation.signs 21 0x5420426354a14051a15032405420428664856584a08365436432405154a0538043808250425032406520) = box36653_13_gram559_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x5420426354a14051a15032405420428664856584a08365436432405154a0538043808250425032406520 box36653_13_gram559_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5420426354a14051a15032405420428664856584a08365436432 box36653_13_gram559_run8_eq (box36653_13_gram559_run16_eq))

def box36653_13_gram559 : Tree 11 := .close 21 0x5420426354a14051a15032405420428664856584a08365436432405154a0538043808250425032406520
private theorem box36653_13_gram559_checked : box36653_13_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram558_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram559_run (by decide +kernel)

private def box36653_13_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram558_right.bind (run row36653Orientation.signs 8 0x215454634263436232406520541042104286608340836043405164a054a0a680a480538043808250))).map Grid.toRows)
private def box36653_13_gram560_run0 : Option (Grid 11) := box36653_13_gram560_run0Rows.map Grid.ofRows
private theorem box36653_13_gram560_run0_eq : (box36653_13_gram558_right.bind (run row36653Orientation.signs 8 0x215454634263436232406520541042104286608340836043405164a054a0a680a480538043808250)) = box36653_13_gram560_run0 := by decide +kernel

private def box36653_13_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram560_run0.bind (run row36653Orientation.signs 8 0x215454634263436232406520541042104286608340836043))).map Grid.toRows)
private def box36653_13_gram560_run8 : Option (Grid 11) := box36653_13_gram560_run8Rows.map Grid.ofRows
private theorem box36653_13_gram560_run8_eq : (box36653_13_gram560_run0.bind (run row36653Orientation.signs 8 0x215454634263436232406520541042104286608340836043)) = box36653_13_gram560_run8 := by decide +kernel

private def box36653_13_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram560_run8.bind (run row36653Orientation.signs 4 0x2154546342634362))).map Grid.toRows)
private def box36653_13_gram560_run16 : Option (Grid 11) := box36653_13_gram560_run16Rows.map Grid.ofRows
private theorem box36653_13_gram560_run16_eq : (box36653_13_gram560_run8.bind (run row36653Orientation.signs 4 0x2154546342634362)) = box36653_13_gram560_run16 := by decide +kernel

private theorem box36653_13_gram560_run : box36653_13_gram558_right.bind (run row36653Orientation.signs 20 0x215454634263436232406520541042104286608340836043405164a054a0a680a480538043808250) = box36653_13_gram560_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x215454634263436232406520541042104286608340836043405164a054a0a680a480538043808250 box36653_13_gram560_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x215454634263436232406520541042104286608340836043 box36653_13_gram560_run8_eq (box36653_13_gram560_run16_eq))

def box36653_13_gram560 : Tree 11 := .close 20 0x215454634263436232406520541042104286608340836043405164a054a0a680a480538043808250
private theorem box36653_13_gram560_checked : box36653_13_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram558_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram560_run (by decide +kernel)

def box36653_13_gram558 : Tree 11 := .split 24 0x6043405154a04286405164a054a03260a0836043a05254a14251405154a0a3404385a285a18540515380825081502150 0 8 (125969007956762) box36653_13_gram559 box36653_13_gram560
private theorem box36653_13_gram558_checked : box36653_13_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram556_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram558_run box36653_13_gram558_left_eq box36653_13_gram558_right_eq box36653_13_gram559_checked box36653_13_gram560_checked

def box36653_13_gram556 : Tree 11 := .split 12 0xa08364a0a340a083a34053404380a052405154a853a8a285 0 5 (125969007956762) box36653_13_gram557 box36653_13_gram558
private theorem box36653_13_gram556_checked : box36653_13_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram548_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram556_run box36653_13_gram556_left_eq box36653_13_gram556_right_eq box36653_13_gram557_checked box36653_13_gram558_checked

def box36653_13_gram548 : Tree 11 := .split 0 0x0 5 8 (-26946558760065) box36653_13_gram549 box36653_13_gram556
private theorem box36653_13_gram548_checked : box36653_13_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram522_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram548_run box36653_13_gram548_left_eq box36653_13_gram548_right_eq box36653_13_gram549_checked box36653_13_gram556_checked

def box36653_13_gram522 : Tree 11 := .split 0 0x0 5 8 (-51702171059240) box36653_13_gram523 box36653_13_gram548
private theorem box36653_13_gram522_checked : box36653_13_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram521_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram522_run box36653_13_gram522_left_eq box36653_13_gram522_right_eq box36653_13_gram523_checked box36653_13_gram548_checked

private theorem box36653_13_gram561_run : box36653_13_gram521_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram521_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram521_right

private def box36653_13_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_right 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram561_left : Option (Grid 11) := box36653_13_gram561_leftRows.map Grid.ofRows
private theorem box36653_13_gram561_left_eq : splitChild? row36653Orientation.signs box36653_13_gram521_right 0 0 5 8 (-51702171059240) false = box36653_13_gram561_left := by decide +kernel

private def box36653_13_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram521_right 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram561_right : Option (Grid 11) := box36653_13_gram561_rightRows.map Grid.ofRows
private theorem box36653_13_gram561_right_eq : splitChild? row36653Orientation.signs box36653_13_gram521_right 0 0 5 8 (-51702171059240) true = box36653_13_gram561_right := by decide +kernel

private theorem box36653_13_gram562_run : box36653_13_gram561_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram561_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram561_left

private def box36653_13_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram561_left 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram562_left : Option (Grid 11) := box36653_13_gram562_leftRows.map Grid.ofRows
private theorem box36653_13_gram562_left_eq : splitChild? row36653Orientation.signs box36653_13_gram561_left 0 0 0 8 (175480232555112) false = box36653_13_gram562_left := by decide +kernel

private def box36653_13_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram561_left 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram562_right : Option (Grid 11) := box36653_13_gram562_rightRows.map Grid.ofRows
private theorem box36653_13_gram562_right_eq : splitChild? row36653Orientation.signs box36653_13_gram561_left 0 0 0 8 (175480232555112) true = box36653_13_gram562_right := by decide +kernel

private def box36653_13_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram562_left.bind (run row36653Orientation.signs 4 0xa384438040834380))).map Grid.toRows)
private def box36653_13_gram563_run0 : Option (Grid 11) := box36653_13_gram563_run0Rows.map Grid.ofRows
private theorem box36653_13_gram563_run0_eq : (box36653_13_gram562_left.bind (run row36653Orientation.signs 4 0xa384438040834380)) = box36653_13_gram563_run0 := by decide +kernel

private theorem box36653_13_gram563_run : box36653_13_gram562_left.bind (run row36653Orientation.signs 4 0xa384438040834380) = box36653_13_gram563_run0 :=
  box36653_13_gram563_run0_eq

private def box36653_13_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram563_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram563_left : Option (Grid 11) := box36653_13_gram563_leftRows.map Grid.ofRows
private theorem box36653_13_gram563_left_eq : splitChild? row36653Orientation.signs box36653_13_gram563_run0 0 0 0 5 (125969007956762) false = box36653_13_gram563_left := by decide +kernel

private def box36653_13_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram563_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram563_right : Option (Grid 11) := box36653_13_gram563_rightRows.map Grid.ofRows
private theorem box36653_13_gram563_right_eq : splitChild? row36653Orientation.signs box36653_13_gram563_run0 0 0 0 5 (125969007956762) true = box36653_13_gram563_right := by decide +kernel

private def box36653_13_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram563_left.bind (run row36653Orientation.signs 6 0x531031808152821042102150))).map Grid.toRows)
private def box36653_13_gram564_run0 : Option (Grid 11) := box36653_13_gram564_run0Rows.map Grid.ofRows
private theorem box36653_13_gram564_run0_eq : (box36653_13_gram563_left.bind (run row36653Orientation.signs 6 0x531031808152821042102150)) = box36653_13_gram564_run0 := by decide +kernel

private theorem box36653_13_gram564_run : box36653_13_gram563_left.bind (run row36653Orientation.signs 6 0x531031808152821042102150) = box36653_13_gram564_run0 :=
  box36653_13_gram564_run0_eq

private def box36653_13_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram564_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram564_left : Option (Grid 11) := box36653_13_gram564_leftRows.map Grid.ofRows
private theorem box36653_13_gram564_left_eq : splitChild? row36653Orientation.signs box36653_13_gram564_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram564_left := by decide +kernel

private def box36653_13_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram564_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram564_right : Option (Grid 11) := box36653_13_gram564_rightRows.map Grid.ofRows
private theorem box36653_13_gram564_right_eq : splitChild? row36653Orientation.signs box36653_13_gram564_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram564_right := by decide +kernel

private def box36653_13_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram564_left.bind (run row36653Orientation.signs 8 0x325053a8a354325154313150312053a83285a34253805360326053a860524286a285658282108150))).map Grid.toRows)
private def box36653_13_gram565_run0 : Option (Grid 11) := box36653_13_gram565_run0Rows.map Grid.ofRows
private theorem box36653_13_gram565_run0_eq : (box36653_13_gram564_left.bind (run row36653Orientation.signs 8 0x325053a8a354325154313150312053a83285a34253805360326053a860524286a285658282108150)) = box36653_13_gram565_run0 := by decide +kernel

private def box36653_13_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram565_run0.bind (run row36653Orientation.signs 8 0x325053a8a354325154313150312053a83285a34253805360))).map Grid.toRows)
private def box36653_13_gram565_run8 : Option (Grid 11) := box36653_13_gram565_run8Rows.map Grid.ofRows
private theorem box36653_13_gram565_run8_eq : (box36653_13_gram565_run0.bind (run row36653Orientation.signs 8 0x325053a8a354325154313150312053a83285a34253805360)) = box36653_13_gram565_run8 := by decide +kernel

private def box36653_13_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram565_run8.bind (run row36653Orientation.signs 4 0x325053a8a3543251))).map Grid.toRows)
private def box36653_13_gram565_run16 : Option (Grid 11) := box36653_13_gram565_run16Rows.map Grid.ofRows
private theorem box36653_13_gram565_run16_eq : (box36653_13_gram565_run8.bind (run row36653Orientation.signs 4 0x325053a8a3543251)) = box36653_13_gram565_run16 := by decide +kernel

private theorem box36653_13_gram565_run : box36653_13_gram564_left.bind (run row36653Orientation.signs 20 0x325053a8a354325154313150312053a83285a34253805360326053a860524286a285658282108150) = box36653_13_gram565_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x325053a8a354325154313150312053a83285a34253805360326053a860524286a285658282108150 box36653_13_gram565_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x325053a8a354325154313150312053a83285a34253805360 box36653_13_gram565_run8_eq (box36653_13_gram565_run16_eq))

def box36653_13_gram565 : Tree 11 := .close 20 0x325053a8a354325154313150312053a83285a34253805360326053a860524286a285658282108150
private theorem box36653_13_gram565_checked : box36653_13_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram564_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram565_run (by decide +kernel)

private def box36653_13_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram564_right.bind (run row36653Orientation.signs 8 0x8350853053a8a3215380215031203285508353a8a285a18553808150))).map Grid.toRows)
private def box36653_13_gram566_run0 : Option (Grid 11) := box36653_13_gram566_run0Rows.map Grid.ofRows
private theorem box36653_13_gram566_run0_eq : (box36653_13_gram564_right.bind (run row36653Orientation.signs 8 0x8350853053a8a3215380215031203285508353a8a285a18553808150)) = box36653_13_gram566_run0 := by decide +kernel

private def box36653_13_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram566_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a32153802150))).map Grid.toRows)
private def box36653_13_gram566_run8 : Option (Grid 11) := box36653_13_gram566_run8Rows.map Grid.ofRows
private theorem box36653_13_gram566_run8_eq : (box36653_13_gram566_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a32153802150)) = box36653_13_gram566_run8 := by decide +kernel

private theorem box36653_13_gram566_run : box36653_13_gram564_right.bind (run row36653Orientation.signs 14 0x8350853053a8a3215380215031203285508353a8a285a18553808150) = box36653_13_gram566_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a3215380215031203285508353a8a285a18553808150 box36653_13_gram566_run0_eq (box36653_13_gram566_run8_eq)

def box36653_13_gram566 : Tree 11 := .close 14 0x8350853053a8a3215380215031203285508353a8a285a18553808150
private theorem box36653_13_gram566_checked : box36653_13_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram564_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram566_run (by decide +kernel)

def box36653_13_gram564 : Tree 11 := .split 6 0x531031808152821042102150 5 8 (-76457783358415) box36653_13_gram565 box36653_13_gram566
private theorem box36653_13_gram564_checked : box36653_13_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram563_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram564_run box36653_13_gram564_left_eq box36653_13_gram564_right_eq box36653_13_gram565_checked box36653_13_gram566_checked

private def box36653_13_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram563_right.bind (run row36653Orientation.signs 8 0xa384438053405410408343808130821040512150))).map Grid.toRows)
private def box36653_13_gram567_run0 : Option (Grid 11) := box36653_13_gram567_run0Rows.map Grid.ofRows
private theorem box36653_13_gram567_run0_eq : (box36653_13_gram563_right.bind (run row36653Orientation.signs 8 0xa384438053405410408343808130821040512150)) = box36653_13_gram567_run0 := by decide +kernel

private def box36653_13_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram567_run0.bind (run row36653Orientation.signs 2 0xa3844380))).map Grid.toRows)
private def box36653_13_gram567_run8 : Option (Grid 11) := box36653_13_gram567_run8Rows.map Grid.ofRows
private theorem box36653_13_gram567_run8_eq : (box36653_13_gram567_run0.bind (run row36653Orientation.signs 2 0xa3844380)) = box36653_13_gram567_run8 := by decide +kernel

private theorem box36653_13_gram567_run : box36653_13_gram563_right.bind (run row36653Orientation.signs 10 0xa384438053405410408343808130821040512150) = box36653_13_gram567_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa384438053405410408343808130821040512150 box36653_13_gram567_run0_eq (box36653_13_gram567_run8_eq)

private def box36653_13_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram567_run8 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram567_left : Option (Grid 11) := box36653_13_gram567_leftRows.map Grid.ofRows
private theorem box36653_13_gram567_left_eq : splitChild? row36653Orientation.signs box36653_13_gram567_run8 0 0 5 8 (-76457783358415) false = box36653_13_gram567_left := by decide +kernel

private def box36653_13_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram567_run8 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram567_right : Option (Grid 11) := box36653_13_gram567_rightRows.map Grid.ofRows
private theorem box36653_13_gram567_right_eq : splitChild? row36653Orientation.signs box36653_13_gram567_run8 0 0 5 8 (-76457783358415) true = box36653_13_gram567_right := by decide +kernel

private def box36653_13_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram567_left.bind (run row36653Orientation.signs 8 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a3545431536032606520821053a86052658031808150))).map Grid.toRows)
private def box36653_13_gram568_run0 : Option (Grid 11) := box36653_13_gram568_run0Rows.map Grid.ofRows
private theorem box36653_13_gram568_run0_eq : (box36653_13_gram567_left.bind (run row36653Orientation.signs 8 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a3545431536032606520821053a86052658031808150)) = box36653_13_gram568_run0 := by decide +kernel

private def box36653_13_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram568_run0.bind (run row36653Orientation.signs 8 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a35454315360))).map Grid.toRows)
private def box36653_13_gram568_run8 : Option (Grid 11) := box36653_13_gram568_run8Rows.map Grid.ofRows
private theorem box36653_13_gram568_run8_eq : (box36653_13_gram568_run0.bind (run row36653Orientation.signs 8 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a35454315360)) = box36653_13_gram568_run8 := by decide +kernel

private def box36653_13_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram568_run8.bind (run row36653Orientation.signs 8 0x3260325053a8a3855063635260526532325163503150))).map Grid.toRows)
private def box36653_13_gram568_run16 : Option (Grid 11) := box36653_13_gram568_run16Rows.map Grid.ofRows
private theorem box36653_13_gram568_run16_eq : (box36653_13_gram568_run8.bind (run row36653Orientation.signs 8 0x3260325053a8a3855063635260526532325163503150)) = box36653_13_gram568_run16 := by decide +kernel

private def box36653_13_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram568_run16.bind (run row36653Orientation.signs 3 0x3260325053a8))).map Grid.toRows)
private def box36653_13_gram568_run24 : Option (Grid 11) := box36653_13_gram568_run24Rows.map Grid.ofRows
private theorem box36653_13_gram568_run24_eq : (box36653_13_gram568_run16.bind (run row36653Orientation.signs 3 0x3260325053a8)) = box36653_13_gram568_run24 := by decide +kernel

private theorem box36653_13_gram568_run : box36653_13_gram567_left.bind (run row36653Orientation.signs 27 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a3545431536032606520821053a86052658031808150) = box36653_13_gram568_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a3545431536032606520821053a86052658031808150 box36653_13_gram568_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a35454315360 box36653_13_gram568_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x3260325053a8a3855063635260526532325163503150 box36653_13_gram568_run16_eq (box36653_13_gram568_run24_eq)))

def box36653_13_gram568 : Tree 11 := .close 27 0x3260325053a8a38550636352605265323251635031506530532053a832a8a285a3545431536032606520821053a86052658031808150
private theorem box36653_13_gram568_checked : box36653_13_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram567_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram568_run (by decide +kernel)

private def box36653_13_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram567_right.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a3545431534053a8a354543153a8a354318053a88152))).map Grid.toRows)
private def box36653_13_gram569_run0 : Option (Grid 11) := box36653_13_gram569_run0Rows.map Grid.ofRows
private theorem box36653_13_gram569_run0_eq : (box36653_13_gram567_right.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a3545431534053a8a354543153a8a354318053a88152)) = box36653_13_gram569_run0 := by decide +kernel

private def box36653_13_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run0.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a35454315340))).map Grid.toRows)
private def box36653_13_gram569_run8 : Option (Grid 11) := box36653_13_gram569_run8Rows.map Grid.ofRows
private theorem box36653_13_gram569_run8_eq : (box36653_13_gram569_run0.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a35454315340)) = box36653_13_gram569_run8 := by decide +kernel

private def box36653_13_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run8.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a354654354315340))).map Grid.toRows)
private def box36653_13_gram569_run16 : Option (Grid 11) := box36653_13_gram569_run16Rows.map Grid.ofRows
private theorem box36653_13_gram569_run16_eq : (box36653_13_gram569_run8.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a354654354315340)) = box36653_13_gram569_run16 := by decide +kernel

private def box36653_13_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run16.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a3546543))).map Grid.toRows)
private def box36653_13_gram569_run24 : Option (Grid 11) := box36653_13_gram569_run24Rows.map Grid.ofRows
private theorem box36653_13_gram569_run24_eq : (box36653_13_gram569_run16.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a3546543)) = box36653_13_gram569_run24 := by decide +kernel

private def box36653_13_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run24.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a354))).map Grid.toRows)
private def box36653_13_gram569_run32 : Option (Grid 11) := box36653_13_gram569_run32Rows.map Grid.ofRows
private theorem box36653_13_gram569_run32_eq : (box36653_13_gram569_run24.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a354)) = box36653_13_gram569_run32 := by decide +kernel

private def box36653_13_gram569_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run32.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a35465436052))).map Grid.toRows)
private def box36653_13_gram569_run40 : Option (Grid 11) := box36653_13_gram569_run40Rows.map Grid.ofRows
private theorem box36653_13_gram569_run40_eq : (box36653_13_gram569_run32.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251543132603150653053a8a35465436052)) = box36653_13_gram569_run40 := by decide +kernel

private def box36653_13_gram569_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run40.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251))).map Grid.toRows)
private def box36653_13_gram569_run48 : Option (Grid 11) := box36653_13_gram569_run48Rows.map Grid.ofRows
private theorem box36653_13_gram569_run48_eq : (box36653_13_gram569_run40.bind (run row36653Orientation.signs 8 0x634131505320612043856153215360523251)) = box36653_13_gram569_run48 := by decide +kernel

private def box36653_13_gram569_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram569_run48.bind (run row36653Orientation.signs 1 0x6341))).map Grid.toRows)
private def box36653_13_gram569_run56 : Option (Grid 11) := box36653_13_gram569_run56Rows.map Grid.ofRows
private theorem box36653_13_gram569_run56_eq : (box36653_13_gram569_run48.bind (run row36653Orientation.signs 1 0x6341)) = box36653_13_gram569_run56 := by decide +kernel

private theorem box36653_13_gram569_run : box36653_13_gram567_right.bind (run row36653Orientation.signs 57 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a3545431534053a8a354543153a8a354318053a88152) = box36653_13_gram569_run56 :=
  run_from_eq row36653Orientation.signs 8 49 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a3545431534053a8a354543153a8a354318053a88152 box36653_13_gram569_run0_eq (run_from_eq row36653Orientation.signs 8 41 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a35454315340 box36653_13_gram569_run8_eq (run_from_eq row36653Orientation.signs 8 33 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a354654354315340 box36653_13_gram569_run16_eq (run_from_eq row36653Orientation.signs 8 25 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a3546543 box36653_13_gram569_run24_eq (run_from_eq row36653Orientation.signs 8 17 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a354 box36653_13_gram569_run32_eq (run_from_eq row36653Orientation.signs 8 9 0x634131505320612043856153215360523251543132603150653053a8a35465436052 box36653_13_gram569_run40_eq (run_from_eq row36653Orientation.signs 8 1 0x634131505320612043856153215360523251 box36653_13_gram569_run48_eq (box36653_13_gram569_run56_eq)))))))

def box36653_13_gram569 : Tree 11 := .close 57 0x634131505320612043856153215360523251543132603150653053a8a3546543605253805360654360525431536053a8a3546543605254315360312053a8a354654360525431534053a8a35465435431534053a8a3545431534053a8a3545431534053a8a354543153a8a354318053a88152
private theorem box36653_13_gram569_checked : box36653_13_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram567_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram569_run (by decide +kernel)

def box36653_13_gram567 : Tree 11 := .split 10 0xa384438053405410408343808130821040512150 5 8 (-76457783358415) box36653_13_gram568 box36653_13_gram569
private theorem box36653_13_gram567_checked : box36653_13_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram563_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram567_run box36653_13_gram567_left_eq box36653_13_gram567_right_eq box36653_13_gram568_checked box36653_13_gram569_checked

def box36653_13_gram563 : Tree 11 := .split 4 0xa384438040834380 0 5 (125969007956762) box36653_13_gram564 box36653_13_gram567
private theorem box36653_13_gram563_checked : box36653_13_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram562_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram563_run box36653_13_gram563_left_eq box36653_13_gram563_right_eq box36653_13_gram564_checked box36653_13_gram567_checked

private def box36653_13_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram562_right.bind (run row36653Orientation.signs 8 0xa3844083438053a8a384408343804083))).map Grid.toRows)
private def box36653_13_gram570_run0 : Option (Grid 11) := box36653_13_gram570_run0Rows.map Grid.ofRows
private theorem box36653_13_gram570_run0_eq : (box36653_13_gram562_right.bind (run row36653Orientation.signs 8 0xa3844083438053a8a384408343804083)) = box36653_13_gram570_run0 := by decide +kernel

private theorem box36653_13_gram570_run : box36653_13_gram562_right.bind (run row36653Orientation.signs 8 0xa3844083438053a8a384408343804083) = box36653_13_gram570_run0 :=
  box36653_13_gram570_run0_eq

private def box36653_13_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram570_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram570_left : Option (Grid 11) := box36653_13_gram570_leftRows.map Grid.ofRows
private theorem box36653_13_gram570_left_eq : splitChild? row36653Orientation.signs box36653_13_gram570_run0 0 0 0 5 (125969007956762) false = box36653_13_gram570_left := by decide +kernel

private def box36653_13_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram570_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram570_right : Option (Grid 11) := box36653_13_gram570_rightRows.map Grid.ofRows
private theorem box36653_13_gram570_right_eq : splitChild? row36653Orientation.signs box36653_13_gram570_run0 0 0 0 5 (125969007956762) true = box36653_13_gram570_right := by decide +kernel

private def box36653_13_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram570_left.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a35454315320312053a832a8a3424286a285821042102150))).map Grid.toRows)
private def box36653_13_gram571_run0 : Option (Grid 11) := box36653_13_gram571_run0Rows.map Grid.ofRows
private theorem box36653_13_gram571_run0_eq : (box36653_13_gram570_left.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a35454315320312053a832a8a3424286a285821042102150)) = box36653_13_gram571_run0 := by decide +kernel

private def box36653_13_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram571_run0.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120))).map Grid.toRows)
private def box36653_13_gram571_run8 : Option (Grid 11) := box36653_13_gram571_run8Rows.map Grid.ofRows
private theorem box36653_13_gram571_run8_eq : (box36653_13_gram571_run0.bind (run row36653Orientation.signs 8 0x20535032325053a832a8a354543153203120)) = box36653_13_gram571_run8 := by decide +kernel

private def box36653_13_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram571_run8.bind (run row36653Orientation.signs 1 0x2053))).map Grid.toRows)
private def box36653_13_gram571_run16 : Option (Grid 11) := box36653_13_gram571_run16Rows.map Grid.ofRows
private theorem box36653_13_gram571_run16_eq : (box36653_13_gram571_run8.bind (run row36653Orientation.signs 1 0x2053)) = box36653_13_gram571_run16 := by decide +kernel

private theorem box36653_13_gram571_run : box36653_13_gram570_left.bind (run row36653Orientation.signs 17 0x20535032325053a832a8a35454315320312053a832a8a3424286a285821042102150) = box36653_13_gram571_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x20535032325053a832a8a35454315320312053a832a8a3424286a285821042102150 box36653_13_gram571_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x20535032325053a832a8a354543153203120 box36653_13_gram571_run8_eq (box36653_13_gram571_run16_eq))

def box36653_13_gram571 : Tree 11 := .close 17 0x20535032325053a832a8a35454315320312053a832a8a3424286a285821042102150
private theorem box36653_13_gram571_checked : box36653_13_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram570_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram571_run (by decide +kernel)

private def box36653_13_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram570_right.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a35440838152438053608260326064306520541061526052405165802150))).map Grid.toRows)
private def box36653_13_gram572_run0 : Option (Grid 11) := box36653_13_gram572_run0Rows.map Grid.ofRows
private theorem box36653_13_gram572_run0_eq : (box36653_13_gram570_right.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a35440838152438053608260326064306520541061526052405165802150)) = box36653_13_gram572_run0 := by decide +kernel

private def box36653_13_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram572_run0.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a354408381524380536082603260))).map Grid.toRows)
private def box36653_13_gram572_run8 : Option (Grid 11) := box36653_13_gram572_run8Rows.map Grid.ofRows
private theorem box36653_13_gram572_run8_eq : (box36653_13_gram572_run0.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a354408381524380536082603260)) = box36653_13_gram572_run8 := by decide +kernel

private def box36653_13_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram572_run8.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a285))).map Grid.toRows)
private def box36653_13_gram572_run16 : Option (Grid 11) := box36653_13_gram572_run16Rows.map Grid.ofRows
private theorem box36653_13_gram572_run16_eq : (box36653_13_gram572_run8.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a285)) = box36653_13_gram572_run16 := by decide +kernel

private def box36653_13_gram572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram572_run16.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a3546143605254314380))).map Grid.toRows)
private def box36653_13_gram572_run24 : Option (Grid 11) := box36653_13_gram572_run24Rows.map Grid.ofRows
private theorem box36653_13_gram572_run24_eq : (box36653_13_gram572_run16.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520532043856584a3546143605254314380)) = box36653_13_gram572_run24 := by decide +kernel

private def box36653_13_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram572_run24.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520))).map Grid.toRows)
private def box36653_13_gram572_run32 : Option (Grid 11) := box36653_13_gram572_run32Rows.map Grid.ofRows
private theorem box36653_13_gram572_run32_eq : (box36653_13_gram572_run24.bind (run row36653Orientation.signs 8 0x4385436585a453a454a3a453543131606520)) = box36653_13_gram572_run32 := by decide +kernel

private def box36653_13_gram572_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram572_run32.bind (run row36653Orientation.signs 1 0x4385))).map Grid.toRows)
private def box36653_13_gram572_run40 : Option (Grid 11) := box36653_13_gram572_run40Rows.map Grid.ofRows
private theorem box36653_13_gram572_run40_eq : (box36653_13_gram572_run32.bind (run row36653Orientation.signs 1 0x4385)) = box36653_13_gram572_run40 := by decide +kernel

private theorem box36653_13_gram572_run : box36653_13_gram570_right.bind (run row36653Orientation.signs 41 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a35440838152438053608260326064306520541061526052405165802150) = box36653_13_gram572_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a35440838152438053608260326064306520541061526052405165802150 box36653_13_gram572_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a354408381524380536082603260 box36653_13_gram572_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a285 box36653_13_gram572_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x4385436585a453a454a3a453543131606520532043856584a3546143605254314380 box36653_13_gram572_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x4385436585a453a454a3a453543131606520 box36653_13_gram572_run32_eq (box36653_13_gram572_run40_eq)))))

def box36653_13_gram572 : Tree 11 := .close 41 0x4385436585a453a454a3a453543131606520532043856584a35461436052543143803250315065305320312053a832a8a2856184a35440838152438053608260326064306520541061526052405165802150
private theorem box36653_13_gram572_checked : box36653_13_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram570_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram572_run (by decide +kernel)

def box36653_13_gram570 : Tree 11 := .split 8 0xa3844083438053a8a384408343804083 0 5 (125969007956762) box36653_13_gram571 box36653_13_gram572
private theorem box36653_13_gram570_checked : box36653_13_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram562_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram570_run box36653_13_gram570_left_eq box36653_13_gram570_right_eq box36653_13_gram571_checked box36653_13_gram572_checked

def box36653_13_gram562 : Tree 11 := .split 0 0x0 0 8 (175480232555112) box36653_13_gram563 box36653_13_gram570
private theorem box36653_13_gram562_checked : box36653_13_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram561_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram562_run box36653_13_gram562_left_eq box36653_13_gram562_right_eq box36653_13_gram563_checked box36653_13_gram570_checked

private def box36653_13_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram561_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram573_run0 : Option (Grid 11) := box36653_13_gram573_run0Rows.map Grid.ofRows
private theorem box36653_13_gram573_run0_eq : (box36653_13_gram561_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram573_run0 := by decide +kernel

private theorem box36653_13_gram573_run : box36653_13_gram561_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram573_run0 :=
  box36653_13_gram573_run0_eq

private def box36653_13_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram573_run0 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram573_left : Option (Grid 11) := box36653_13_gram573_leftRows.map Grid.ofRows
private theorem box36653_13_gram573_left_eq : splitChild? row36653Orientation.signs box36653_13_gram573_run0 0 0 0 8 (175480232555112) false = box36653_13_gram573_left := by decide +kernel

private def box36653_13_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram573_run0 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram573_right : Option (Grid 11) := box36653_13_gram573_rightRows.map Grid.ofRows
private theorem box36653_13_gram573_right_eq : splitChild? row36653Orientation.signs box36653_13_gram573_run0 0 0 0 8 (175480232555112) true = box36653_13_gram573_right := by decide +kernel

private def box36653_13_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram573_left.bind (run row36653Orientation.signs 4 0x4380408353103180))).map Grid.toRows)
private def box36653_13_gram574_run0 : Option (Grid 11) := box36653_13_gram574_run0Rows.map Grid.ofRows
private theorem box36653_13_gram574_run0_eq : (box36653_13_gram573_left.bind (run row36653Orientation.signs 4 0x4380408353103180)) = box36653_13_gram574_run0 := by decide +kernel

private theorem box36653_13_gram574_run : box36653_13_gram573_left.bind (run row36653Orientation.signs 4 0x4380408353103180) = box36653_13_gram574_run0 :=
  box36653_13_gram574_run0_eq

private def box36653_13_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram574_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram574_left : Option (Grid 11) := box36653_13_gram574_leftRows.map Grid.ofRows
private theorem box36653_13_gram574_left_eq : splitChild? row36653Orientation.signs box36653_13_gram574_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram574_left := by decide +kernel

private def box36653_13_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram574_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram574_right : Option (Grid 11) := box36653_13_gram574_rightRows.map Grid.ofRows
private theorem box36653_13_gram574_right_eq : splitChild? row36653Orientation.signs box36653_13_gram574_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram574_right := by decide +kernel

private theorem box36653_13_gram575_run : box36653_13_gram574_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram574_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram574_left

private def box36653_13_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram574_left 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram575_left : Option (Grid 11) := box36653_13_gram575_leftRows.map Grid.ofRows
private theorem box36653_13_gram575_left_eq : splitChild? row36653Orientation.signs box36653_13_gram574_left 0 0 0 5 (125969007956762) false = box36653_13_gram575_left := by decide +kernel

private def box36653_13_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram574_left 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram575_right : Option (Grid 11) := box36653_13_gram575_rightRows.map Grid.ofRows
private theorem box36653_13_gram575_right_eq : splitChild? row36653Orientation.signs box36653_13_gram574_left 0 0 0 5 (125969007956762) true = box36653_13_gram575_right := by decide +kernel

private def box36653_13_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram575_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram576_run0 : Option (Grid 11) := box36653_13_gram576_run0Rows.map Grid.ofRows
private theorem box36653_13_gram576_run0_eq : (box36653_13_gram575_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram576_run0 := by decide +kernel

private theorem box36653_13_gram576_run : box36653_13_gram575_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram576_run0 :=
  box36653_13_gram576_run0_eq

def box36653_13_gram576 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram576_checked : box36653_13_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram575_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram576_run (by decide +kernel)

private def box36653_13_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram575_right.bind (run row36653Orientation.signs 8 0x83505083805353a8a354541053a8a38440835380438053404051))).map Grid.toRows)
private def box36653_13_gram577_run0 : Option (Grid 11) := box36653_13_gram577_run0Rows.map Grid.ofRows
private theorem box36653_13_gram577_run0_eq : (box36653_13_gram575_right.bind (run row36653Orientation.signs 8 0x83505083805353a8a354541053a8a38440835380438053404051)) = box36653_13_gram577_run0 := by decide +kernel

private def box36653_13_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram577_run0.bind (run row36653Orientation.signs 5 0x83505083805353a8a354))).map Grid.toRows)
private def box36653_13_gram577_run8 : Option (Grid 11) := box36653_13_gram577_run8Rows.map Grid.ofRows
private theorem box36653_13_gram577_run8_eq : (box36653_13_gram577_run0.bind (run row36653Orientation.signs 5 0x83505083805353a8a354)) = box36653_13_gram577_run8 := by decide +kernel

private theorem box36653_13_gram577_run : box36653_13_gram575_right.bind (run row36653Orientation.signs 13 0x83505083805353a8a354541053a8a38440835380438053404051) = box36653_13_gram577_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x83505083805353a8a354541053a8a38440835380438053404051 box36653_13_gram577_run0_eq (box36653_13_gram577_run8_eq)

def box36653_13_gram577 : Tree 11 := .close 13 0x83505083805353a8a354541053a8a38440835380438053404051
private theorem box36653_13_gram577_checked : box36653_13_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram575_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram577_run (by decide +kernel)

def box36653_13_gram575 : Tree 11 := .split 0 0x0 0 5 (125969007956762) box36653_13_gram576 box36653_13_gram577
private theorem box36653_13_gram575_checked : box36653_13_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram574_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram575_run box36653_13_gram575_left_eq box36653_13_gram575_right_eq box36653_13_gram576_checked box36653_13_gram577_checked

private def box36653_13_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram574_right.bind (run row36653Orientation.signs 8 0x40535041543154a0314053a4a0544083a043504143805410a3854083a052405154a853a84385a2855380))).map Grid.toRows)
private def box36653_13_gram578_run0 : Option (Grid 11) := box36653_13_gram578_run0Rows.map Grid.ofRows
private theorem box36653_13_gram578_run0_eq : (box36653_13_gram574_right.bind (run row36653Orientation.signs 8 0x40535041543154a0314053a4a0544083a043504143805410a3854083a052405154a853a84385a2855380)) = box36653_13_gram578_run0 := by decide +kernel

private def box36653_13_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram578_run0.bind (run row36653Orientation.signs 8 0x40535041543154a0314053a4a0544083a043504143805410a385))).map Grid.toRows)
private def box36653_13_gram578_run8 : Option (Grid 11) := box36653_13_gram578_run8Rows.map Grid.ofRows
private theorem box36653_13_gram578_run8_eq : (box36653_13_gram578_run0.bind (run row36653Orientation.signs 8 0x40535041543154a0314053a4a0544083a043504143805410a385)) = box36653_13_gram578_run8 := by decide +kernel

private def box36653_13_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram578_run8.bind (run row36653Orientation.signs 5 0x40535041543154a03140))).map Grid.toRows)
private def box36653_13_gram578_run16 : Option (Grid 11) := box36653_13_gram578_run16Rows.map Grid.ofRows
private theorem box36653_13_gram578_run16_eq : (box36653_13_gram578_run8.bind (run row36653Orientation.signs 5 0x40535041543154a03140)) = box36653_13_gram578_run16 := by decide +kernel

private theorem box36653_13_gram578_run : box36653_13_gram574_right.bind (run row36653Orientation.signs 21 0x40535041543154a0314053a4a0544083a043504143805410a3854083a052405154a853a84385a2855380) = box36653_13_gram578_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x40535041543154a0314053a4a0544083a043504143805410a3854083a052405154a853a84385a2855380 box36653_13_gram578_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x40535041543154a0314053a4a0544083a043504143805410a385 box36653_13_gram578_run8_eq (box36653_13_gram578_run16_eq))

def box36653_13_gram578 : Tree 11 := .close 21 0x40535041543154a0314053a4a0544083a043504143805410a3854083a052405154a853a84385a2855380
private theorem box36653_13_gram578_checked : box36653_13_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram574_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram578_run (by decide +kernel)

def box36653_13_gram574 : Tree 11 := .split 4 0x4380408353103180 5 8 (-26946558760065) box36653_13_gram575 box36653_13_gram578
private theorem box36653_13_gram574_checked : box36653_13_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram573_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram574_run box36653_13_gram574_left_eq box36653_13_gram574_right_eq box36653_13_gram575_checked box36653_13_gram578_checked

private def box36653_13_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram573_right.bind (run row36653Orientation.signs 8 0xa384438054104083438040834380408343806120531060834083318081308210))).map Grid.toRows)
private def box36653_13_gram579_run0 : Option (Grid 11) := box36653_13_gram579_run0Rows.map Grid.ofRows
private theorem box36653_13_gram579_run0_eq : (box36653_13_gram573_right.bind (run row36653Orientation.signs 8 0xa384438054104083438040834380408343806120531060834083318081308210)) = box36653_13_gram579_run0 := by decide +kernel

private def box36653_13_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram579_run0.bind (run row36653Orientation.signs 8 0xa3844380541040834380408343804083))).map Grid.toRows)
private def box36653_13_gram579_run8 : Option (Grid 11) := box36653_13_gram579_run8Rows.map Grid.ofRows
private theorem box36653_13_gram579_run8_eq : (box36653_13_gram579_run0.bind (run row36653Orientation.signs 8 0xa3844380541040834380408343804083)) = box36653_13_gram579_run8 := by decide +kernel

private theorem box36653_13_gram579_run : box36653_13_gram573_right.bind (run row36653Orientation.signs 16 0xa384438054104083438040834380408343806120531060834083318081308210) = box36653_13_gram579_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa384438054104083438040834380408343806120531060834083318081308210 box36653_13_gram579_run0_eq (box36653_13_gram579_run8_eq)

private def box36653_13_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram579_run8 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram579_left : Option (Grid 11) := box36653_13_gram579_leftRows.map Grid.ofRows
private theorem box36653_13_gram579_left_eq : splitChild? row36653Orientation.signs box36653_13_gram579_run8 0 0 5 8 (-26946558760065) false = box36653_13_gram579_left := by decide +kernel

private def box36653_13_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram579_run8 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram579_right : Option (Grid 11) := box36653_13_gram579_rightRows.map Grid.ofRows
private theorem box36653_13_gram579_right_eq : splitChild? row36653Orientation.signs box36653_13_gram579_run8 0 0 5 8 (-26946558760065) true = box36653_13_gram579_right := by decide +kernel

private def box36653_13_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram579_left.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a3846582543182304385536053a865826580))).map Grid.toRows)
private def box36653_13_gram580_run0 : Option (Grid 11) := box36653_13_gram580_run0Rows.map Grid.ofRows
private theorem box36653_13_gram580_run0_eq : (box36653_13_gram579_left.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a3846582543182304385536053a865826580)) = box36653_13_gram580_run0 := by decide +kernel

private def box36653_13_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run0.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a384))).map Grid.toRows)
private def box36653_13_gram580_run8 : Option (Grid 11) := box36653_13_gram580_run8Rows.map Grid.ofRows
private theorem box36653_13_gram580_run8_eq : (box36653_13_gram580_run0.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a384)) = box36653_13_gram580_run8 := by decide +kernel

private def box36653_13_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run8.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285))).map Grid.toRows)
private def box36653_13_gram580_run16 : Option (Grid 11) := box36653_13_gram580_run16Rows.map Grid.ofRows
private theorem box36653_13_gram580_run16_eq : (box36653_13_gram580_run8.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285)) = box36653_13_gram580_run16 := by decide +kernel

private def box36653_13_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run16.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a8438532856584))).map Grid.toRows)
private def box36653_13_gram580_run24 : Option (Grid 11) := box36653_13_gram580_run24Rows.map Grid.ofRows
private theorem box36653_13_gram580_run24_eq : (box36653_13_gram580_run16.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a8438532856584)) = box36653_13_gram580_run24 := by decide +kernel

private def box36653_13_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run24.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052))).map Grid.toRows)
private def box36653_13_gram580_run32 : Option (Grid 11) := box36653_13_gram580_run32Rows.map Grid.ofRows
private theorem box36653_13_gram580_run32_eq : (box36653_13_gram580_run24.bind (run row36653Orientation.signs 8 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052)) = box36653_13_gram580_run32 := by decide +kernel

private def box36653_13_gram580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run32.bind (run row36653Orientation.signs 8 0x42969285428595a49864956342636453654364315431316082305320))).map Grid.toRows)
private def box36653_13_gram580_run40 : Option (Grid 11) := box36653_13_gram580_run40Rows.map Grid.ofRows
private theorem box36653_13_gram580_run40_eq : (box36653_13_gram580_run32.bind (run row36653Orientation.signs 8 0x42969285428595a49864956342636453654364315431316082305320)) = box36653_13_gram580_run40 := by decide +kernel

private def box36653_13_gram580_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram580_run40.bind (run row36653Orientation.signs 6 0x42969285428595a498649563))).map Grid.toRows)
private def box36653_13_gram580_run48 : Option (Grid 11) := box36653_13_gram580_run48Rows.map Grid.ofRows
private theorem box36653_13_gram580_run48_eq : (box36653_13_gram580_run40.bind (run row36653Orientation.signs 6 0x42969285428595a498649563)) = box36653_13_gram580_run48 := by decide +kernel

private theorem box36653_13_gram580_run : box36653_13_gram579_left.bind (run row36653Orientation.signs 54 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a3846582543182304385536053a865826580) = box36653_13_gram580_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a3846582543182304385536053a865826580 box36653_13_gram580_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a384 box36653_13_gram580_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285 box36653_13_gram580_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a8438532856584 box36653_13_gram580_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052 box36653_13_gram580_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x42969285428595a49864956342636453654364315431316082305320 box36653_13_gram580_run40_eq (box36653_13_gram580_run48_eq))))))

def box36653_13_gram580 : Tree 11 := .close 54 0x42969285428595a4986495634263645365436431543131608230532093a743853285a3546153614365826052543165308230532053a84385328565846184a35464535431823053a843853285a35454315360823053a843853285a3846582543182304385536053a865826580
private theorem box36653_13_gram580_checked : box36653_13_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram579_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram580_run (by decide +kernel)

private def box36653_13_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram579_right.bind (run row36653Orientation.signs 8 0xa054a0434380a3405410a084a0834051504154a8))).map Grid.toRows)
private def box36653_13_gram581_run0 : Option (Grid 11) := box36653_13_gram581_run0Rows.map Grid.ofRows
private theorem box36653_13_gram581_run0_eq : (box36653_13_gram579_right.bind (run row36653Orientation.signs 8 0xa054a0434380a3405410a084a0834051504154a8)) = box36653_13_gram581_run0 := by decide +kernel

private def box36653_13_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram581_run0.bind (run row36653Orientation.signs 2 0xa054a043))).map Grid.toRows)
private def box36653_13_gram581_run8 : Option (Grid 11) := box36653_13_gram581_run8Rows.map Grid.ofRows
private theorem box36653_13_gram581_run8_eq : (box36653_13_gram581_run0.bind (run row36653Orientation.signs 2 0xa054a043)) = box36653_13_gram581_run8 := by decide +kernel

private theorem box36653_13_gram581_run : box36653_13_gram579_right.bind (run row36653Orientation.signs 10 0xa054a0434380a3405410a084a0834051504154a8) = box36653_13_gram581_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a0434380a3405410a084a0834051504154a8 box36653_13_gram581_run0_eq (box36653_13_gram581_run8_eq)

def box36653_13_gram581 : Tree 11 := .close 10 0xa054a0434380a3405410a084a0834051504154a8
private theorem box36653_13_gram581_checked : box36653_13_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram579_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram581_run (by decide +kernel)

def box36653_13_gram579 : Tree 11 := .split 16 0xa384438054104083438040834380408343806120531060834083318081308210 5 8 (-26946558760065) box36653_13_gram580 box36653_13_gram581
private theorem box36653_13_gram579_checked : box36653_13_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram573_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram579_run box36653_13_gram579_left_eq box36653_13_gram579_right_eq box36653_13_gram580_checked box36653_13_gram581_checked

def box36653_13_gram573 : Tree 11 := .split 1 0x53a8 0 8 (175480232555112) box36653_13_gram574 box36653_13_gram579
private theorem box36653_13_gram573_checked : box36653_13_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram561_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram573_run box36653_13_gram573_left_eq box36653_13_gram573_right_eq box36653_13_gram574_checked box36653_13_gram579_checked

def box36653_13_gram561 : Tree 11 := .split 0 0x0 5 8 (-51702171059240) box36653_13_gram562 box36653_13_gram573
private theorem box36653_13_gram561_checked : box36653_13_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram521_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram561_run box36653_13_gram561_left_eq box36653_13_gram561_right_eq box36653_13_gram562_checked box36653_13_gram573_checked

def box36653_13_gram521 : Tree 11 := .split 1 0x5320 0 8 (150724620255937) box36653_13_gram522 box36653_13_gram561
theorem box36653_13_gram521_checked : box36653_13_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram520_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram521_run box36653_13_gram521_left_eq box36653_13_gram521_right_eq box36653_13_gram522_checked box36653_13_gram561_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
