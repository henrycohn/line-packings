module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram109_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_26_gram133_run0 : Option (Grid 12) := box30328_26_gram133_run0Rows.map Grid.ofRows
private theorem box30328_26_gram133_run0_eq : (box30328_26_gram109_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_26_gram133_run0 := by decide +kernel

private theorem box30328_26_gram133_run : box30328_26_gram109_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_26_gram133_run0 :=
  box30328_26_gram133_run0_eq

private def box30328_26_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram133_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram133_left : Option (Grid 12) := box30328_26_gram133_leftRows.map Grid.ofRows
private theorem box30328_26_gram133_left_eq : splitChild? row30328Orientation.signs box30328_26_gram133_run0 0 0 0 5 (95592158019744) false = box30328_26_gram133_left := by decide +kernel

private def box30328_26_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram133_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram133_right : Option (Grid 12) := box30328_26_gram133_rightRows.map Grid.ofRows
private theorem box30328_26_gram133_right_eq : splitChild? row30328Orientation.signs box30328_26_gram133_run0 0 0 0 5 (95592158019744) true = box30328_26_gram133_right := by decide +kernel

private def box30328_26_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram133_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram134_run0 : Option (Grid 12) := box30328_26_gram134_run0Rows.map Grid.ofRows
private theorem box30328_26_gram134_run0_eq : (box30328_26_gram133_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram134_run0 := by decide +kernel

private theorem box30328_26_gram134_run : box30328_26_gram133_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram134_run0 :=
  box30328_26_gram134_run0_eq

private def box30328_26_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram134_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram134_left : Option (Grid 12) := box30328_26_gram134_leftRows.map Grid.ofRows
private theorem box30328_26_gram134_left_eq : splitChild? row30328Orientation.signs box30328_26_gram134_run0 0 0 0 7 (140865401964689) false = box30328_26_gram134_left := by decide +kernel

private def box30328_26_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram134_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram134_right : Option (Grid 12) := box30328_26_gram134_rightRows.map Grid.ofRows
private theorem box30328_26_gram134_right_eq : splitChild? row30328Orientation.signs box30328_26_gram134_run0 0 0 0 7 (140865401964689) true = box30328_26_gram134_right := by decide +kernel

private def box30328_26_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram134_left.bind (run row30328Orientation.signs 5 0xa1b771a5a1b771a57120))).map Grid.toRows)
private def box30328_26_gram135_run0 : Option (Grid 12) := box30328_26_gram135_run0Rows.map Grid.ofRows
private theorem box30328_26_gram135_run0_eq : (box30328_26_gram134_left.bind (run row30328Orientation.signs 5 0xa1b771a5a1b771a57120)) = box30328_26_gram135_run0 := by decide +kernel

private theorem box30328_26_gram135_run : box30328_26_gram134_left.bind (run row30328Orientation.signs 5 0xa1b771a5a1b771a57120) = box30328_26_gram135_run0 :=
  box30328_26_gram135_run0_eq

private def box30328_26_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram135_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram135_left : Option (Grid 12) := box30328_26_gram135_leftRows.map Grid.ofRows
private theorem box30328_26_gram135_left_eq : splitChild? row30328Orientation.signs box30328_26_gram135_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram135_left := by decide +kernel

private def box30328_26_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram135_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram135_right : Option (Grid 12) := box30328_26_gram135_rightRows.map Grid.ofRows
private theorem box30328_26_gram135_right_eq : splitChild? row30328Orientation.signs box30328_26_gram135_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram135_right := by decide +kernel

private def box30328_26_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram135_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_26_gram136_run0 : Option (Grid 12) := box30328_26_gram136_run0Rows.map Grid.ofRows
private theorem box30328_26_gram136_run0_eq : (box30328_26_gram135_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_26_gram136_run0 := by decide +kernel

private theorem box30328_26_gram136_run : box30328_26_gram135_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_26_gram136_run0 :=
  box30328_26_gram136_run0_eq

private def box30328_26_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram136_run0 0 0 0 5 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram136_left : Option (Grid 12) := box30328_26_gram136_leftRows.map Grid.ofRows
private theorem box30328_26_gram136_left_eq : splitChild? row30328Orientation.signs box30328_26_gram136_run0 0 0 0 5 (84273847033508) false = box30328_26_gram136_left := by decide +kernel

private def box30328_26_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram136_run0 0 0 0 5 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram136_right : Option (Grid 12) := box30328_26_gram136_rightRows.map Grid.ofRows
private theorem box30328_26_gram136_right_eq : splitChild? row30328Orientation.signs box30328_26_gram136_run0 0 0 0 5 (84273847033508) true = box30328_26_gram136_right := by decide +kernel

private def box30328_26_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram136_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_26_gram137_run0 : Option (Grid 12) := box30328_26_gram137_run0Rows.map Grid.ofRows
private theorem box30328_26_gram137_run0_eq : (box30328_26_gram136_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_26_gram137_run0 := by decide +kernel

private theorem box30328_26_gram137_run : box30328_26_gram136_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_26_gram137_run0 :=
  box30328_26_gram137_run0_eq

private def box30328_26_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram137_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram137_left : Option (Grid 12) := box30328_26_gram137_leftRows.map Grid.ofRows
private theorem box30328_26_gram137_left_eq : splitChild? row30328Orientation.signs box30328_26_gram137_run0 0 0 0 7 (129547090978453) false = box30328_26_gram137_left := by decide +kernel

private def box30328_26_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram137_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram137_right : Option (Grid 12) := box30328_26_gram137_rightRows.map Grid.ofRows
private theorem box30328_26_gram137_right_eq : splitChild? row30328Orientation.signs box30328_26_gram137_run0 0 0 0 7 (129547090978453) true = box30328_26_gram137_right := by decide +kernel

private def box30328_26_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram137_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250))).map Grid.toRows)
private def box30328_26_gram138_run0 : Option (Grid 12) := box30328_26_gram138_run0Rows.map Grid.ofRows
private theorem box30328_26_gram138_run0_eq : (box30328_26_gram137_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250)) = box30328_26_gram138_run0 := by decide +kernel

private theorem box30328_26_gram138_run : box30328_26_gram137_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250) = box30328_26_gram138_run0 :=
  box30328_26_gram138_run0_eq

def box30328_26_gram138 : Tree 12 := .close 5 0xa072a05272a0a2707250
private theorem box30328_26_gram138_checked : box30328_26_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram138_run (by decide +kernel)

private def box30328_26_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram137_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_26_gram139_run0 : Option (Grid 12) := box30328_26_gram139_run0Rows.map Grid.ofRows
private theorem box30328_26_gram139_run0_eq : (box30328_26_gram137_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_26_gram139_run0 := by decide +kernel

private theorem box30328_26_gram139_run : box30328_26_gram137_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_26_gram139_run0 :=
  box30328_26_gram139_run0_eq

def box30328_26_gram139 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_26_gram139_checked : box30328_26_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram139_run (by decide +kernel)

def box30328_26_gram137 : Tree 12 := .split 1 0xa072 0 7 (129547090978453) box30328_26_gram138 box30328_26_gram139
private theorem box30328_26_gram137_checked : box30328_26_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram137_run box30328_26_gram137_left_eq box30328_26_gram137_right_eq box30328_26_gram138_checked box30328_26_gram139_checked

private theorem box30328_26_gram140_run : box30328_26_gram136_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram136_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram136_right

private def box30328_26_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram136_right 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram140_left : Option (Grid 12) := box30328_26_gram140_leftRows.map Grid.ofRows
private theorem box30328_26_gram140_left_eq : splitChild? row30328Orientation.signs box30328_26_gram136_right 0 0 0 7 (129547090978453) false = box30328_26_gram140_left := by decide +kernel

private def box30328_26_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram136_right 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram140_right : Option (Grid 12) := box30328_26_gram140_rightRows.map Grid.ofRows
private theorem box30328_26_gram140_right_eq : splitChild? row30328Orientation.signs box30328_26_gram136_right 0 0 0 7 (129547090978453) true = box30328_26_gram140_right := by decide +kernel

private def box30328_26_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram140_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250))).map Grid.toRows)
private def box30328_26_gram141_run0 : Option (Grid 12) := box30328_26_gram141_run0Rows.map Grid.ofRows
private theorem box30328_26_gram141_run0_eq : (box30328_26_gram140_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250)) = box30328_26_gram141_run0 := by decide +kernel

private theorem box30328_26_gram141_run : box30328_26_gram140_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250) = box30328_26_gram141_run0 :=
  box30328_26_gram141_run0_eq

def box30328_26_gram141 : Tree 12 := .close 4 0x70a5a075a0727250
private theorem box30328_26_gram141_checked : box30328_26_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram141_run (by decide +kernel)

private def box30328_26_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram140_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230))).map Grid.toRows)
private def box30328_26_gram142_run0 : Option (Grid 12) := box30328_26_gram142_run0Rows.map Grid.ofRows
private theorem box30328_26_gram142_run0_eq : (box30328_26_gram140_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230)) = box30328_26_gram142_run0 := by decide +kernel

private theorem box30328_26_gram142_run : box30328_26_gram140_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230) = box30328_26_gram142_run0 :=
  box30328_26_gram142_run0_eq

def box30328_26_gram142 : Tree 12 := .close 10 0xb750b0a750a7b0a5a075b073a073a07272507230
private theorem box30328_26_gram142_checked : box30328_26_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram140_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram142_run (by decide +kernel)

def box30328_26_gram140 : Tree 12 := .split 0 0x0 0 7 (129547090978453) box30328_26_gram141 box30328_26_gram142
private theorem box30328_26_gram140_checked : box30328_26_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram140_run box30328_26_gram140_left_eq box30328_26_gram140_right_eq box30328_26_gram141_checked box30328_26_gram142_checked

def box30328_26_gram136 : Tree 12 := .split 1 0xba75 0 5 (84273847033508) box30328_26_gram137 box30328_26_gram140
private theorem box30328_26_gram136_checked : box30328_26_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram136_run box30328_26_gram136_left_eq box30328_26_gram136_right_eq box30328_26_gram137_checked box30328_26_gram140_checked

private def box30328_26_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram135_right.bind (run row30328Orientation.signs 11 0xb0a5b075a0727210b0a7a0b571a5a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_26_gram143_run0 : Option (Grid 12) := box30328_26_gram143_run0Rows.map Grid.ofRows
private theorem box30328_26_gram143_run0_eq : (box30328_26_gram135_right.bind (run row30328Orientation.signs 11 0xb0a5b075a0727210b0a7a0b571a5a1b7b0a771a5ba75)) = box30328_26_gram143_run0 := by decide +kernel

private theorem box30328_26_gram143_run : box30328_26_gram135_right.bind (run row30328Orientation.signs 11 0xb0a5b075a0727210b0a7a0b571a5a1b7b0a771a5ba75) = box30328_26_gram143_run0 :=
  box30328_26_gram143_run0_eq

def box30328_26_gram143 : Tree 12 := .close 11 0xb0a5b075a0727210b0a7a0b571a5a1b7b0a771a5ba75
private theorem box30328_26_gram143_checked : box30328_26_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram143_run (by decide +kernel)

def box30328_26_gram135 : Tree 12 := .split 5 0xa1b771a5a1b771a57120 5 7 (-147645824329605) box30328_26_gram136 box30328_26_gram143
private theorem box30328_26_gram135_checked : box30328_26_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram135_run box30328_26_gram135_left_eq box30328_26_gram135_right_eq box30328_26_gram136_checked box30328_26_gram143_checked

private def box30328_26_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram134_right.bind (run row30328Orientation.signs 18 0x86508053a1325320312053a76572a37260723270712072a6a67272a6a0738073a6727230))).map Grid.toRows)
private def box30328_26_gram144_run0 : Option (Grid 12) := box30328_26_gram144_run0Rows.map Grid.ofRows
private theorem box30328_26_gram144_run0_eq : (box30328_26_gram134_right.bind (run row30328Orientation.signs 18 0x86508053a1325320312053a76572a37260723270712072a6a67272a6a0738073a6727230)) = box30328_26_gram144_run0 := by decide +kernel

private theorem box30328_26_gram144_run : box30328_26_gram134_right.bind (run row30328Orientation.signs 18 0x86508053a1325320312053a76572a37260723270712072a6a67272a6a0738073a6727230) = box30328_26_gram144_run0 :=
  box30328_26_gram144_run0_eq

private def box30328_26_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram144_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram144_left : Option (Grid 12) := box30328_26_gram144_leftRows.map Grid.ofRows
private theorem box30328_26_gram144_left_eq : splitChild? row30328Orientation.signs box30328_26_gram144_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram144_left := by decide +kernel

private def box30328_26_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram144_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram144_right : Option (Grid 12) := box30328_26_gram144_rightRows.map Grid.ofRows
private theorem box30328_26_gram144_right_eq : splitChild? row30328Orientation.signs box30328_26_gram144_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram144_right := by decide +kernel

private def box30328_26_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram144_left.bind (run row30328Orientation.signs 31 0x632032766073637232707260762063b8b3a56073a3728652825032508230532063b882b6b3a586538053a3726372325063b853b7b2a7b3a5b2a5ba756572))).map Grid.toRows)
private def box30328_26_gram145_run0 : Option (Grid 12) := box30328_26_gram145_run0Rows.map Grid.ofRows
private theorem box30328_26_gram145_run0_eq : (box30328_26_gram144_left.bind (run row30328Orientation.signs 31 0x632032766073637232707260762063b8b3a56073a3728652825032508230532063b882b6b3a586538053a3726372325063b853b7b2a7b3a5b2a5ba756572)) = box30328_26_gram145_run0 := by decide +kernel

private theorem box30328_26_gram145_run : box30328_26_gram144_left.bind (run row30328Orientation.signs 31 0x632032766073637232707260762063b8b3a56073a3728652825032508230532063b882b6b3a586538053a3726372325063b853b7b2a7b3a5b2a5ba756572) = box30328_26_gram145_run0 :=
  box30328_26_gram145_run0_eq

def box30328_26_gram145 : Tree 12 := .close 31 0x632032766073637232707260762063b8b3a56073a3728652825032508230532063b882b6b3a586538053a3726372325063b853b7b2a7b3a5b2a5ba756572
private theorem box30328_26_gram145_checked : box30328_26_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram145_run (by decide +kernel)

private def box30328_26_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram144_right.bind (run row30328Orientation.signs 17 0xa072a0327032325153703250a230532031203210a3b753b731b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_26_gram146_run0 : Option (Grid 12) := box30328_26_gram146_run0Rows.map Grid.ofRows
private theorem box30328_26_gram146_run0_eq : (box30328_26_gram144_right.bind (run row30328Orientation.signs 17 0xa072a0327032325153703250a230532031203210a3b753b731b7b3a7b3a571a5ba75)) = box30328_26_gram146_run0 := by decide +kernel

private theorem box30328_26_gram146_run : box30328_26_gram144_right.bind (run row30328Orientation.signs 17 0xa072a0327032325153703250a230532031203210a3b753b731b7b3a7b3a571a5ba75) = box30328_26_gram146_run0 :=
  box30328_26_gram146_run0_eq

def box30328_26_gram146 : Tree 12 := .close 17 0xa072a0327032325153703250a230532031203210a3b753b731b7b3a7b3a571a5ba75
private theorem box30328_26_gram146_checked : box30328_26_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram146_run (by decide +kernel)

def box30328_26_gram144 : Tree 12 := .split 18 0x86508053a1325320312053a76572a37260723270712072a6a67272a6a0738073a6727230 5 7 (-147645824329605) box30328_26_gram145 box30328_26_gram146
private theorem box30328_26_gram144_checked : box30328_26_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram144_run box30328_26_gram144_left_eq box30328_26_gram144_right_eq box30328_26_gram145_checked box30328_26_gram146_checked

def box30328_26_gram134 : Tree 12 := .split 1 0x2150 0 7 (140865401964689) box30328_26_gram135 box30328_26_gram144
private theorem box30328_26_gram134_checked : box30328_26_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram134_run box30328_26_gram134_left_eq box30328_26_gram134_right_eq box30328_26_gram135_checked box30328_26_gram144_checked

private def box30328_26_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram133_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_26_gram147_run0 : Option (Grid 12) := box30328_26_gram147_run0Rows.map Grid.ofRows
private theorem box30328_26_gram147_run0_eq : (box30328_26_gram133_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_26_gram147_run0 := by decide +kernel

private theorem box30328_26_gram147_run : box30328_26_gram133_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_26_gram147_run0 :=
  box30328_26_gram147_run0_eq

private def box30328_26_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram147_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram147_left : Option (Grid 12) := box30328_26_gram147_leftRows.map Grid.ofRows
private theorem box30328_26_gram147_left_eq : splitChild? row30328Orientation.signs box30328_26_gram147_run0 0 0 0 7 (140865401964689) false = box30328_26_gram147_left := by decide +kernel

private def box30328_26_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram147_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram147_right : Option (Grid 12) := box30328_26_gram147_rightRows.map Grid.ofRows
private theorem box30328_26_gram147_right_eq : splitChild? row30328Orientation.signs box30328_26_gram147_run0 0 0 0 7 (140865401964689) true = box30328_26_gram147_right := by decide +kernel

private def box30328_26_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram147_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_26_gram148_run0 : Option (Grid 12) := box30328_26_gram148_run0Rows.map Grid.ofRows
private theorem box30328_26_gram148_run0_eq : (box30328_26_gram147_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_26_gram148_run0 := by decide +kernel

private theorem box30328_26_gram148_run : box30328_26_gram147_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_26_gram148_run0 :=
  box30328_26_gram148_run0_eq

private def box30328_26_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram148_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram148_left : Option (Grid 12) := box30328_26_gram148_leftRows.map Grid.ofRows
private theorem box30328_26_gram148_left_eq : splitChild? row30328Orientation.signs box30328_26_gram148_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram148_left := by decide +kernel

private def box30328_26_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram148_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram148_right : Option (Grid 12) := box30328_26_gram148_rightRows.map Grid.ofRows
private theorem box30328_26_gram148_right_eq : splitChild? row30328Orientation.signs box30328_26_gram148_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram148_right := by decide +kernel

private def box30328_26_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram148_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram149_run0 : Option (Grid 12) := box30328_26_gram149_run0Rows.map Grid.ofRows
private theorem box30328_26_gram149_run0_eq : (box30328_26_gram148_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_26_gram149_run0 := by decide +kernel

private theorem box30328_26_gram149_run : box30328_26_gram148_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_26_gram149_run0 :=
  box30328_26_gram149_run0_eq

private def box30328_26_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram149_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram149_left : Option (Grid 12) := box30328_26_gram149_leftRows.map Grid.ofRows
private theorem box30328_26_gram149_left_eq : splitChild? row30328Orientation.signs box30328_26_gram149_run0 0 0 0 5 (106910469005980) false = box30328_26_gram149_left := by decide +kernel

private def box30328_26_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram149_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram149_right : Option (Grid 12) := box30328_26_gram149_rightRows.map Grid.ofRows
private theorem box30328_26_gram149_right_eq : splitChild? row30328Orientation.signs box30328_26_gram149_run0 0 0 0 5 (106910469005980) true = box30328_26_gram149_right := by decide +kernel

private def box30328_26_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram149_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_26_gram150_run0 : Option (Grid 12) := box30328_26_gram150_run0Rows.map Grid.ofRows
private theorem box30328_26_gram150_run0_eq : (box30328_26_gram149_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_26_gram150_run0 := by decide +kernel

private theorem box30328_26_gram150_run : box30328_26_gram149_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_26_gram150_run0 :=
  box30328_26_gram150_run0_eq

private def box30328_26_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram150_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram150_left : Option (Grid 12) := box30328_26_gram150_leftRows.map Grid.ofRows
private theorem box30328_26_gram150_left_eq : splitChild? row30328Orientation.signs box30328_26_gram150_run0 0 0 0 7 (129547090978453) false = box30328_26_gram150_left := by decide +kernel

private def box30328_26_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram150_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram150_right : Option (Grid 12) := box30328_26_gram150_rightRows.map Grid.ofRows
private theorem box30328_26_gram150_right_eq : splitChild? row30328Orientation.signs box30328_26_gram150_run0 0 0 0 7 (129547090978453) true = box30328_26_gram150_right := by decide +kernel

private def box30328_26_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram150_left.bind (run row30328Orientation.signs 16 0x50a7a0b570b5b0a5a075b073b3a2a372a072b271a27032707250715071207210))).map Grid.toRows)
private def box30328_26_gram151_run0 : Option (Grid 12) := box30328_26_gram151_run0Rows.map Grid.ofRows
private theorem box30328_26_gram151_run0_eq : (box30328_26_gram150_left.bind (run row30328Orientation.signs 16 0x50a7a0b570b5b0a5a075b073b3a2a372a072b271a27032707250715071207210)) = box30328_26_gram151_run0 := by decide +kernel

private theorem box30328_26_gram151_run : box30328_26_gram150_left.bind (run row30328Orientation.signs 16 0x50a7a0b570b5b0a5a075b073b3a2a372a072b271a27032707250715071207210) = box30328_26_gram151_run0 :=
  box30328_26_gram151_run0_eq

def box30328_26_gram151 : Tree 12 := .close 16 0x50a7a0b570b5b0a5a075b073b3a2a372a072b271a27032707250715071207210
private theorem box30328_26_gram151_checked : box30328_26_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram150_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram151_run (by decide +kernel)

private def box30328_26_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram150_right.bind (run row30328Orientation.signs 32 0x762060b880b67286827660b56583b073875386538253805363726072b352b052537082305320b210321063b853b731b7b3a5b1a571a5a175b073b3a2a372b05272a086505320a1207120312053a7b2a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_26_gram152_run0 : Option (Grid 12) := box30328_26_gram152_run0Rows.map Grid.ofRows
private theorem box30328_26_gram152_run0_eq : (box30328_26_gram150_right.bind (run row30328Orientation.signs 32 0x762060b880b67286827660b56583b073875386538253805363726072b352b052537082305320b210321063b853b731b7b3a5b1a571a5a175b073b3a2a372b05272a086505320a1207120312053a7b2a7a07380736572a372a0726072327072507230)) = box30328_26_gram152_run0 := by decide +kernel

private def box30328_26_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram152_run0.bind (run row30328Orientation.signs 17 0x762060b880b67286827660b56583b073875386538253805363726072b352b0525370))).map Grid.toRows)
private def box30328_26_gram152_run32 : Option (Grid 12) := box30328_26_gram152_run32Rows.map Grid.ofRows
private theorem box30328_26_gram152_run32_eq : (box30328_26_gram152_run0.bind (run row30328Orientation.signs 17 0x762060b880b67286827660b56583b073875386538253805363726072b352b0525370)) = box30328_26_gram152_run32 := by decide +kernel

private theorem box30328_26_gram152_run : box30328_26_gram150_right.bind (run row30328Orientation.signs 49 0x762060b880b67286827660b56583b073875386538253805363726072b352b052537082305320b210321063b853b731b7b3a5b1a571a5a175b073b3a2a372b05272a086505320a1207120312053a7b2a7a07380736572a372a0726072327072507230) = box30328_26_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x762060b880b67286827660b56583b073875386538253805363726072b352b052537082305320b210321063b853b731b7b3a5b1a571a5a175b073b3a2a372b05272a086505320a1207120312053a7b2a7a07380736572a372a0726072327072507230 box30328_26_gram152_run0_eq (box30328_26_gram152_run32_eq)

def box30328_26_gram152 : Tree 12 := .close 49 0x762060b880b67286827660b56583b073875386538253805363726072b352b052537082305320b210321063b853b731b7b3a5b1a571a5a175b073b3a2a372b05272a086505320a1207120312053a7b2a7a07380736572a372a0726072327072507230
private theorem box30328_26_gram152_checked : box30328_26_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram150_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram152_run (by decide +kernel)

def box30328_26_gram150 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (129547090978453) box30328_26_gram151 box30328_26_gram152
private theorem box30328_26_gram150_checked : box30328_26_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram149_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram150_run box30328_26_gram150_left_eq box30328_26_gram150_right_eq box30328_26_gram151_checked box30328_26_gram152_checked

private def box30328_26_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram149_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_26_gram153_run0 : Option (Grid 12) := box30328_26_gram153_run0Rows.map Grid.ofRows
private theorem box30328_26_gram153_run0_eq : (box30328_26_gram149_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_26_gram153_run0 := by decide +kernel

private theorem box30328_26_gram153_run : box30328_26_gram149_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_26_gram153_run0 :=
  box30328_26_gram153_run0_eq

private def box30328_26_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram153_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram153_left : Option (Grid 12) := box30328_26_gram153_leftRows.map Grid.ofRows
private theorem box30328_26_gram153_left_eq : splitChild? row30328Orientation.signs box30328_26_gram153_run0 0 0 0 7 (129547090978453) false = box30328_26_gram153_left := by decide +kernel

private def box30328_26_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram153_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram153_right : Option (Grid 12) := box30328_26_gram153_rightRows.map Grid.ofRows
private theorem box30328_26_gram153_right_eq : splitChild? row30328Orientation.signs box30328_26_gram153_run0 0 0 0 7 (129547090978453) true = box30328_26_gram153_right := by decide +kernel

private def box30328_26_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram153_left.bind (run row30328Orientation.signs 32 0x827676b56583875386538253637265b0537082305320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120))).map Grid.toRows)
private def box30328_26_gram154_run0 : Option (Grid 12) := box30328_26_gram154_run0Rows.map Grid.ofRows
private theorem box30328_26_gram154_run0_eq : (box30328_26_gram153_left.bind (run row30328Orientation.signs 32 0x827676b56583875386538253637265b0537082305320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120)) = box30328_26_gram154_run0 := by decide +kernel

private def box30328_26_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram154_run0.bind (run row30328Orientation.signs 1 0x8276))).map Grid.toRows)
private def box30328_26_gram154_run32 : Option (Grid 12) := box30328_26_gram154_run32Rows.map Grid.ofRows
private theorem box30328_26_gram154_run32_eq : (box30328_26_gram154_run0.bind (run row30328Orientation.signs 1 0x8276)) = box30328_26_gram154_run32 := by decide +kernel

private theorem box30328_26_gram154_run : box30328_26_gram153_left.bind (run row30328Orientation.signs 33 0x827676b56583875386538253637265b0537082305320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120) = box30328_26_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x827676b56583875386538253637265b0537082305320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120 box30328_26_gram154_run0_eq (box30328_26_gram154_run32_eq)

def box30328_26_gram154 : Tree 12 := .close 33 0x827676b56583875386538253637265b0537082305320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120
private theorem box30328_26_gram154_checked : box30328_26_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram153_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram154_run (by decide +kernel)

private def box30328_26_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram153_right.bind (run row30328Orientation.signs 32 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072b052b3a072a086505320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a05320712053a7b2a7a0738073a372a072327072507230))).map Grid.toRows)
private def box30328_26_gram155_run0 : Option (Grid 12) := box30328_26_gram155_run0Rows.map Grid.ofRows
private theorem box30328_26_gram155_run0_eq : (box30328_26_gram153_right.bind (run row30328Orientation.signs 32 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072b052b3a072a086505320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a05320712053a7b2a7a0738073a372a072327072507230)) = box30328_26_gram155_run0 := by decide +kernel

private def box30328_26_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram155_run0.bind (run row30328Orientation.signs 29 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072))).map Grid.toRows)
private def box30328_26_gram155_run32 : Option (Grid 12) := box30328_26_gram155_run32Rows.map Grid.ofRows
private theorem box30328_26_gram155_run32_eq : (box30328_26_gram155_run0.bind (run row30328Orientation.signs 29 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072)) = box30328_26_gram155_run32 := by decide +kernel

private theorem box30328_26_gram155_run : box30328_26_gram153_right.bind (run row30328Orientation.signs 61 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072b052b3a072a086505320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a05320712053a7b2a7a0738073a372a072327072507230) = box30328_26_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072b052b3a072a086505320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a05320712053a7b2a7a0738073a372a072327072507230 box30328_26_gram155_run0_eq (box30328_26_gram155_run32_eq)

def box30328_26_gram155 : Tree 12 := .close 61 0x321032a77286827676b58765658386538253a3726372873265b072a03150873082305320321063b853b731b782b680b6b3a5b073a372a0726072b052b3a072a086505320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a05320712053a7b2a7a0738073a372a072327072507230
private theorem box30328_26_gram155_checked : box30328_26_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram153_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram155_run (by decide +kernel)

def box30328_26_gram153 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (129547090978453) box30328_26_gram154 box30328_26_gram155
private theorem box30328_26_gram153_checked : box30328_26_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram153_run box30328_26_gram153_left_eq box30328_26_gram153_right_eq box30328_26_gram154_checked box30328_26_gram155_checked

def box30328_26_gram149 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (106910469005980) box30328_26_gram150 box30328_26_gram153
private theorem box30328_26_gram149_checked : box30328_26_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram149_run box30328_26_gram149_left_eq box30328_26_gram149_right_eq box30328_26_gram150_checked box30328_26_gram153_checked

private def box30328_26_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram148_right.bind (run row30328Orientation.signs 11 0x3270721053a771a5a3723270a1b771a5a1b7b3a7ba75))).map Grid.toRows)
private def box30328_26_gram156_run0 : Option (Grid 12) := box30328_26_gram156_run0Rows.map Grid.ofRows
private theorem box30328_26_gram156_run0_eq : (box30328_26_gram148_right.bind (run row30328Orientation.signs 11 0x3270721053a771a5a3723270a1b771a5a1b7b3a7ba75)) = box30328_26_gram156_run0 := by decide +kernel

private theorem box30328_26_gram156_run : box30328_26_gram148_right.bind (run row30328Orientation.signs 11 0x3270721053a771a5a3723270a1b771a5a1b7b3a7ba75) = box30328_26_gram156_run0 :=
  box30328_26_gram156_run0_eq

private def box30328_26_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram156_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram156_left : Option (Grid 12) := box30328_26_gram156_leftRows.map Grid.ofRows
private theorem box30328_26_gram156_left_eq : splitChild? row30328Orientation.signs box30328_26_gram156_run0 0 0 0 5 (106910469005980) false = box30328_26_gram156_left := by decide +kernel

private def box30328_26_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram156_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram156_right : Option (Grid 12) := box30328_26_gram156_rightRows.map Grid.ofRows
private theorem box30328_26_gram156_right_eq : splitChild? row30328Orientation.signs box30328_26_gram156_run0 0 0 0 5 (106910469005980) true = box30328_26_gram156_right := by decide +kernel

private def box30328_26_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram156_left.bind (run row30328Orientation.signs 22 0x30a5a375a075a07350737053a07253705320321053b731b7b3a5b1a571a5a175a37232707120721021505320))).map Grid.toRows)
private def box30328_26_gram157_run0 : Option (Grid 12) := box30328_26_gram157_run0Rows.map Grid.ofRows
private theorem box30328_26_gram157_run0_eq : (box30328_26_gram156_left.bind (run row30328Orientation.signs 22 0x30a5a375a075a07350737053a07253705320321053b731b7b3a5b1a571a5a175a37232707120721021505320)) = box30328_26_gram157_run0 := by decide +kernel

private theorem box30328_26_gram157_run : box30328_26_gram156_left.bind (run row30328Orientation.signs 22 0x30a5a375a075a07350737053a07253705320321053b731b7b3a5b1a571a5a175a37232707120721021505320) = box30328_26_gram157_run0 :=
  box30328_26_gram157_run0_eq

def box30328_26_gram157 : Tree 12 := .close 22 0x30a5a375a075a07350737053a07253705320321053b731b7b3a5b1a571a5a175a37232707120721021505320
private theorem box30328_26_gram157_checked : box30328_26_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram157_run (by decide +kernel)

private def box30328_26_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram156_right.bind (run row30328Orientation.signs 25 0xa075a0737053a0727251537071507130531053b731b7b3a5a37253203210317232707210b1a571a5a175a1b7712031202150))).map Grid.toRows)
private def box30328_26_gram158_run0 : Option (Grid 12) := box30328_26_gram158_run0Rows.map Grid.ofRows
private theorem box30328_26_gram158_run0_eq : (box30328_26_gram156_right.bind (run row30328Orientation.signs 25 0xa075a0737053a0727251537071507130531053b731b7b3a5a37253203210317232707210b1a571a5a175a1b7712031202150)) = box30328_26_gram158_run0 := by decide +kernel

private theorem box30328_26_gram158_run : box30328_26_gram156_right.bind (run row30328Orientation.signs 25 0xa075a0737053a0727251537071507130531053b731b7b3a5a37253203210317232707210b1a571a5a175a1b7712031202150) = box30328_26_gram158_run0 :=
  box30328_26_gram158_run0_eq

def box30328_26_gram158 : Tree 12 := .close 25 0xa075a0737053a0727251537071507130531053b731b7b3a5a37253203210317232707210b1a571a5a175a1b7712031202150
private theorem box30328_26_gram158_checked : box30328_26_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram158_run (by decide +kernel)

def box30328_26_gram156 : Tree 12 := .split 11 0x3270721053a771a5a3723270a1b771a5a1b7b3a7ba75 0 5 (106910469005980) box30328_26_gram157 box30328_26_gram158
private theorem box30328_26_gram156_checked : box30328_26_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram156_run box30328_26_gram156_left_eq box30328_26_gram156_right_eq box30328_26_gram157_checked box30328_26_gram158_checked

def box30328_26_gram148 : Tree 12 := .split 1 0x7120 5 7 (-147645824329605) box30328_26_gram149 box30328_26_gram156
private theorem box30328_26_gram148_checked : box30328_26_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram147_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram148_run box30328_26_gram148_left_eq box30328_26_gram148_right_eq box30328_26_gram149_checked box30328_26_gram156_checked

private def box30328_26_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram147_right.bind (run row30328Orientation.signs 18 0xa3726372a07260723270532053a772a6a672327072a6a0738073a6726572a37232707230))).map Grid.toRows)
private def box30328_26_gram159_run0 : Option (Grid 12) := box30328_26_gram159_run0Rows.map Grid.ofRows
private theorem box30328_26_gram159_run0_eq : (box30328_26_gram147_right.bind (run row30328Orientation.signs 18 0xa3726372a07260723270532053a772a6a672327072a6a0738073a6726572a37232707230)) = box30328_26_gram159_run0 := by decide +kernel

private theorem box30328_26_gram159_run : box30328_26_gram147_right.bind (run row30328Orientation.signs 18 0xa3726372a07260723270532053a772a6a672327072a6a0738073a6726572a37232707230) = box30328_26_gram159_run0 :=
  box30328_26_gram159_run0_eq

private def box30328_26_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram159_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram159_left : Option (Grid 12) := box30328_26_gram159_leftRows.map Grid.ofRows
private theorem box30328_26_gram159_left_eq : splitChild? row30328Orientation.signs box30328_26_gram159_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram159_left := by decide +kernel

private def box30328_26_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram159_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram159_right : Option (Grid 12) := box30328_26_gram159_rightRows.map Grid.ofRows
private theorem box30328_26_gram159_right_eq : splitChild? row30328Orientation.signs box30328_26_gram159_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram159_right := by decide +kernel

private def box30328_26_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram159_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560738732327072608250873082307620652063b882b680b6607386538053b21063b853b7b0738653b3a06370865065206073b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_26_gram160_run0 : Option (Grid 12) := box30328_26_gram160_run0Rows.map Grid.ofRows
private theorem box30328_26_gram160_run0_eq : (box30328_26_gram159_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560738732327072608250873082307620652063b882b680b6607386538053b21063b853b7b0738653b3a06370865065206073b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a5ba756572)) = box30328_26_gram160_run0 := by decide +kernel

private def box30328_26_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram160_run0.bind (run row30328Orientation.signs 13 0x763063b8b3878675876560738732327072608250873082307620))).map Grid.toRows)
private def box30328_26_gram160_run32 : Option (Grid 12) := box30328_26_gram160_run32Rows.map Grid.ofRows
private theorem box30328_26_gram160_run32_eq : (box30328_26_gram160_run0.bind (run row30328Orientation.signs 13 0x763063b8b3878675876560738732327072608250873082307620)) = box30328_26_gram160_run32 := by decide +kernel

private theorem box30328_26_gram160_run : box30328_26_gram159_left.bind (run row30328Orientation.signs 45 0x763063b8b3878675876560738732327072608250873082307620652063b882b680b6607386538053b21063b853b7b0738653b3a06370865065206073b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a5ba756572) = box30328_26_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x763063b8b3878675876560738732327072608250873082307620652063b882b680b6607386538053b21063b853b7b0738653b3a06370865065206073b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a5ba756572 box30328_26_gram160_run0_eq (box30328_26_gram160_run32_eq)

def box30328_26_gram160 : Tree 12 := .close 45 0x763063b8b3878675876560738732327072608250873082307620652063b882b680b6607386538053b21063b853b7b0738653b3a06370865065206073b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a5ba756572
private theorem box30328_26_gram160_checked : box30328_26_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram159_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram160_run (by decide +kernel)

private def box30328_26_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram159_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_26_gram161_run0 : Option (Grid 12) := box30328_26_gram161_run0Rows.map Grid.ofRows
private theorem box30328_26_gram161_run0_eq : (box30328_26_gram159_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75)) = box30328_26_gram161_run0 := by decide +kernel

private theorem box30328_26_gram161_run : box30328_26_gram159_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75) = box30328_26_gram161_run0 :=
  box30328_26_gram161_run0_eq

def box30328_26_gram161 : Tree 12 := .close 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75
private theorem box30328_26_gram161_checked : box30328_26_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram161_run (by decide +kernel)

def box30328_26_gram159 : Tree 12 := .split 18 0xa3726372a07260723270532053a772a6a672327072a6a0738073a6726572a37232707230 5 7 (-147645824329605) box30328_26_gram160 box30328_26_gram161
private theorem box30328_26_gram159_checked : box30328_26_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram147_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram159_run box30328_26_gram159_left_eq box30328_26_gram159_right_eq box30328_26_gram160_checked box30328_26_gram161_checked

def box30328_26_gram147 : Tree 12 := .split 2 0x31202150 0 7 (140865401964689) box30328_26_gram148 box30328_26_gram159
private theorem box30328_26_gram147_checked : box30328_26_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram147_run box30328_26_gram147_left_eq box30328_26_gram147_right_eq box30328_26_gram148_checked box30328_26_gram159_checked

def box30328_26_gram133 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (95592158019744) box30328_26_gram134 box30328_26_gram147
theorem box30328_26_gram133_checked : box30328_26_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram133_run box30328_26_gram133_left_eq box30328_26_gram133_right_eq box30328_26_gram134_checked box30328_26_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
