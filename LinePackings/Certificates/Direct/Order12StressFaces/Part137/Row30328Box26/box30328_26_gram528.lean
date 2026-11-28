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
private def box30328_26_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram504_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_26_gram528_run0 : Option (Grid 12) := box30328_26_gram528_run0Rows.map Grid.ofRows
private theorem box30328_26_gram528_run0_eq : (box30328_26_gram504_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram528_run0 := by decide +kernel

private theorem box30328_26_gram528_run : box30328_26_gram504_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram528_run0 :=
  box30328_26_gram528_run0_eq

private def box30328_26_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram528_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram528_left : Option (Grid 12) := box30328_26_gram528_leftRows.map Grid.ofRows
private theorem box30328_26_gram528_left_eq : splitChild? row30328Orientation.signs box30328_26_gram528_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram528_left := by decide +kernel

private def box30328_26_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram528_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram528_right : Option (Grid 12) := box30328_26_gram528_rightRows.map Grid.ofRows
private theorem box30328_26_gram528_right_eq : splitChild? row30328Orientation.signs box30328_26_gram528_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram528_right := by decide +kernel

private def box30328_26_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram528_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram529_run0 : Option (Grid 12) := box30328_26_gram529_run0Rows.map Grid.ofRows
private theorem box30328_26_gram529_run0_eq : (box30328_26_gram528_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram529_run0 := by decide +kernel

private theorem box30328_26_gram529_run : box30328_26_gram528_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram529_run0 :=
  box30328_26_gram529_run0_eq

def box30328_26_gram529 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram529_checked : box30328_26_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram528_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram529_run (by decide +kernel)

private def box30328_26_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram528_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a072a0a0b5ba75b075))).map Grid.toRows)
private def box30328_26_gram530_run0 : Option (Grid 12) := box30328_26_gram530_run0Rows.map Grid.ofRows
private theorem box30328_26_gram530_run0_eq : (box30328_26_gram528_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a072a0a0b5ba75b075)) = box30328_26_gram530_run0 := by decide +kernel

private theorem box30328_26_gram530_run : box30328_26_gram528_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a072a0a0b5ba75b075) = box30328_26_gram530_run0 :=
  box30328_26_gram530_run0_eq

private def box30328_26_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram530_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram530_left : Option (Grid 12) := box30328_26_gram530_leftRows.map Grid.ofRows
private theorem box30328_26_gram530_left_eq : splitChild? row30328Orientation.signs box30328_26_gram530_run0 0 0 0 5 (197456956895869) false = box30328_26_gram530_left := by decide +kernel

private def box30328_26_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram530_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram530_right : Option (Grid 12) := box30328_26_gram530_rightRows.map Grid.ofRows
private theorem box30328_26_gram530_right_eq : splitChild? row30328Orientation.signs box30328_26_gram530_run0 0 0 0 5 (197456956895869) true = box30328_26_gram530_right := by decide +kernel

private def box30328_26_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram530_left.bind (run row30328Orientation.signs 27 0xa8b7a2b5a0b5b0a580736072b05287b0b2a0a0b5b0a5b052b2a0a2b572b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a0b5b0a5b0527250))).map Grid.toRows)
private def box30328_26_gram531_run0 : Option (Grid 12) := box30328_26_gram531_run0Rows.map Grid.ofRows
private theorem box30328_26_gram531_run0_eq : (box30328_26_gram530_left.bind (run row30328Orientation.signs 27 0xa8b7a2b5a0b5b0a580736072b05287b0b2a0a0b5b0a5b052b2a0a2b572b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a0b5b0a5b0527250)) = box30328_26_gram531_run0 := by decide +kernel

private theorem box30328_26_gram531_run : box30328_26_gram530_left.bind (run row30328Orientation.signs 27 0xa8b7a2b5a0b5b0a580736072b05287b0b2a0a0b5b0a5b052b2a0a2b572b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a0b5b0a5b0527250) = box30328_26_gram531_run0 :=
  box30328_26_gram531_run0_eq

private def box30328_26_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram531_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram531_left : Option (Grid 12) := box30328_26_gram531_leftRows.map Grid.ofRows
private theorem box30328_26_gram531_left_eq : splitChild? row30328Orientation.signs box30328_26_gram531_run0 0 0 0 7 (106910469005980) false = box30328_26_gram531_left := by decide +kernel

private def box30328_26_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram531_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram531_right : Option (Grid 12) := box30328_26_gram531_rightRows.map Grid.ofRows
private theorem box30328_26_gram531_right_eq : splitChild? row30328Orientation.signs box30328_26_gram531_run0 0 0 0 7 (106910469005980) true = box30328_26_gram531_right := by decide +kernel

private def box30328_26_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram531_left.bind (run row30328Orientation.signs 32 0x652065876087807387b087308073805287b082a082b686738073805287b082a0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370))).map Grid.toRows)
private def box30328_26_gram532_run0 : Option (Grid 12) := box30328_26_gram532_run0Rows.map Grid.ofRows
private theorem box30328_26_gram532_run0_eq : (box30328_26_gram531_left.bind (run row30328Orientation.signs 32 0x652065876087807387b087308073805287b082a082b686738073805287b082a0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370)) = box30328_26_gram532_run0 := by decide +kernel

private def box30328_26_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram532_run0.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_26_gram532_run32 : Option (Grid 12) := box30328_26_gram532_run32Rows.map Grid.ofRows
private theorem box30328_26_gram532_run32_eq : (box30328_26_gram532_run0.bind (run row30328Orientation.signs 1 0x6520)) = box30328_26_gram532_run32 := by decide +kernel

private theorem box30328_26_gram532_run : box30328_26_gram531_left.bind (run row30328Orientation.signs 33 0x652065876087807387b087308073805287b082a082b686738073805287b082a0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370) = box30328_26_gram532_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x652065876087807387b087308073805287b082a082b686738073805287b082a0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370 box30328_26_gram532_run0_eq (box30328_26_gram532_run32_eq)

def box30328_26_gram532 : Tree 12 := .close 33 0x652065876087807387b087308073805287b082a082b686738073805287b082a0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370
private theorem box30328_26_gram532_checked : box30328_26_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram531_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram532_run (by decide +kernel)

private def box30328_26_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram531_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram533_run0 : Option (Grid 12) := box30328_26_gram533_run0Rows.map Grid.ofRows
private theorem box30328_26_gram533_run0_eq : (box30328_26_gram531_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram533_run0 := by decide +kernel

private theorem box30328_26_gram533_run : box30328_26_gram531_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram533_run0 :=
  box30328_26_gram533_run0_eq

def box30328_26_gram533 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram533_checked : box30328_26_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram531_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram533_run (by decide +kernel)

def box30328_26_gram531 : Tree 12 := .split 27 0xa8b7a2b5a0b5b0a580736072b05287b0b2a0a0b5b0a5b052b2a0a2b572b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a0b5b0a5b0527250 0 7 (106910469005980) box30328_26_gram532 box30328_26_gram533
private theorem box30328_26_gram531_checked : box30328_26_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram530_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram531_run box30328_26_gram531_left_eq box30328_26_gram531_right_eq box30328_26_gram532_checked box30328_26_gram533_checked

private def box30328_26_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram530_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram534_run0 : Option (Grid 12) := box30328_26_gram534_run0Rows.map Grid.ofRows
private theorem box30328_26_gram534_run0_eq : (box30328_26_gram530_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram534_run0 := by decide +kernel

private theorem box30328_26_gram534_run : box30328_26_gram530_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram534_run0 :=
  box30328_26_gram534_run0_eq

def box30328_26_gram534 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram534_checked : box30328_26_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram530_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram534_run (by decide +kernel)

def box30328_26_gram530 : Tree 12 := .split 8 0x6372327072b5b2a072a0a0b5ba75b075 0 5 (197456956895869) box30328_26_gram531 box30328_26_gram534
private theorem box30328_26_gram530_checked : box30328_26_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram528_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram530_run box30328_26_gram530_left_eq box30328_26_gram530_right_eq box30328_26_gram531_checked box30328_26_gram534_checked

def box30328_26_gram528 : Tree 12 := .split 1 0xa073 5 7 (-147645824329605) box30328_26_gram529 box30328_26_gram530
theorem box30328_26_gram528_checked : box30328_26_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram504_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram528_run box30328_26_gram528_left_eq box30328_26_gram528_right_eq box30328_26_gram529_checked box30328_26_gram530_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
