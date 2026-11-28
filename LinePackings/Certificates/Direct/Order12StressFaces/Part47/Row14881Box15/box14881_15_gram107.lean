module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_15_gram107_run : box14881_15_gram85_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram85_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram85_right

private def box14881_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram85_right 0 0 3 11 (-73735091175479) false).map Grid.toRows)
private def box14881_15_gram107_left : Option (Grid 12) := box14881_15_gram107_leftRows.map Grid.ofRows
private theorem box14881_15_gram107_left_eq : splitChild? row14881Orientation.signs box14881_15_gram85_right 0 0 3 11 (-73735091175479) false = box14881_15_gram107_left := by decide +kernel

private def box14881_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram85_right 0 0 3 11 (-73735091175479) true).map Grid.toRows)
private def box14881_15_gram107_right : Option (Grid 12) := box14881_15_gram107_rightRows.map Grid.ofRows
private theorem box14881_15_gram107_right_eq : splitChild? row14881Orientation.signs box14881_15_gram85_right 0 0 3 11 (-73735091175479) true = box14881_15_gram107_right := by decide +kernel

private def box14881_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram107_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b032b096b7b675b253659292b032b096b7b25342b032b0b295b67592b06397b29595b354b3978392b0948075b853b8928587b395b394b392b3b98343b140b1b031))).map Grid.toRows)
private def box14881_15_gram108_run0 : Option (Grid 12) := box14881_15_gram108_run0Rows.map Grid.ofRows
private theorem box14881_15_gram108_run0_eq : (box14881_15_gram107_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b032b096b7b675b253659292b032b096b7b25342b032b0b295b67592b06397b29595b354b3978392b0948075b853b8928587b395b394b392b3b98343b140b1b031)) = box14881_15_gram108_run0 := by decide +kernel

private def box14881_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram108_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b0))).map Grid.toRows)
private def box14881_15_gram108_run32 : Option (Grid 12) := box14881_15_gram108_run32Rows.map Grid.ofRows
private theorem box14881_15_gram108_run32_eq : (box14881_15_gram108_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b0)) = box14881_15_gram108_run32 := by decide +kernel

private def box14881_15_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram108_run32.bind (run row14881Orientation.signs 16 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453))).map Grid.toRows)
private def box14881_15_gram108_run64 : Option (Grid 12) := box14881_15_gram108_run64Rows.map Grid.ofRows
private theorem box14881_15_gram108_run64_eq : (box14881_15_gram108_run32.bind (run row14881Orientation.signs 16 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453)) = box14881_15_gram108_run64 := by decide +kernel

private theorem box14881_15_gram108_run : box14881_15_gram107_left.bind (run row14881Orientation.signs 80 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b032b096b7b675b253659292b032b096b7b25342b032b0b295b67592b06397b29595b354b3978392b0948075b853b8928587b395b394b392b3b98343b140b1b031) = box14881_15_gram108_run64 :=
  run_from_eq row14881Orientation.signs 32 48 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b032b096b7b675b253659292b032b096b7b25342b032b0b295b67592b06397b29595b354b3978392b0948075b853b8928587b395b394b392b3b98343b140b1b031 box14881_15_gram108_run0_eq (run_from_eq row14881Orientation.signs 32 16 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b0 box14881_15_gram108_run32_eq (box14881_15_gram108_run64_eq))

private def box14881_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram108_run64 0 0 1 11 (124919101985362) false).map Grid.toRows)
private def box14881_15_gram108_left : Option (Grid 12) := box14881_15_gram108_leftRows.map Grid.ofRows
private theorem box14881_15_gram108_left_eq : splitChild? row14881Orientation.signs box14881_15_gram108_run64 0 0 1 11 (124919101985362) false = box14881_15_gram108_left := by decide +kernel

private def box14881_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram108_run64 0 0 1 11 (124919101985362) true).map Grid.toRows)
private def box14881_15_gram108_right : Option (Grid 12) := box14881_15_gram108_rightRows.map Grid.ofRows
private theorem box14881_15_gram108_right_eq : splitChild? row14881Orientation.signs box14881_15_gram108_run64 0 0 1 11 (124919101985362) true = box14881_15_gram108_right := by decide +kernel

private def box14881_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram108_left.bind (run row14881Orientation.signs 5 0x40b994a696a494b343b1))).map Grid.toRows)
private def box14881_15_gram109_run0 : Option (Grid 12) := box14881_15_gram109_run0Rows.map Grid.ofRows
private theorem box14881_15_gram109_run0_eq : (box14881_15_gram108_left.bind (run row14881Orientation.signs 5 0x40b994a696a494b343b1)) = box14881_15_gram109_run0 := by decide +kernel

private theorem box14881_15_gram109_run : box14881_15_gram108_left.bind (run row14881Orientation.signs 5 0x40b994a696a494b343b1) = box14881_15_gram109_run0 :=
  box14881_15_gram109_run0_eq

def box14881_15_gram109 : Tree 12 := .close 5 0x40b994a696a494b343b1
private theorem box14881_15_gram109_checked : box14881_15_gram109.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram109_run (by decide +kernel)

private def box14881_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram108_right.bind (run row14881Orientation.signs 13 0x927696a4726494b374b3426374536453653243b142b192b02130))).map Grid.toRows)
private def box14881_15_gram110_run0 : Option (Grid 12) := box14881_15_gram110_run0Rows.map Grid.ofRows
private theorem box14881_15_gram110_run0_eq : (box14881_15_gram108_right.bind (run row14881Orientation.signs 13 0x927696a4726494b374b3426374536453653243b142b192b02130)) = box14881_15_gram110_run0 := by decide +kernel

private theorem box14881_15_gram110_run : box14881_15_gram108_right.bind (run row14881Orientation.signs 13 0x927696a4726494b374b3426374536453653243b142b192b02130) = box14881_15_gram110_run0 :=
  box14881_15_gram110_run0_eq

def box14881_15_gram110 : Tree 12 := .close 13 0x927696a4726494b374b3426374536453653243b142b192b02130
private theorem box14881_15_gram110_checked : box14881_15_gram110.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram110_run (by decide +kernel)

def box14881_15_gram108 : Tree 12 := .split 80 0x64a996b794a6b6756375b65364537253653264a996b794a6b6756375b6536453653264a996b794a6b6756375b6536453653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253653232b063b7b6756375b253659292b032b096b7b675b253659292b032b096b7b25342b032b0b295b67592b06397b29595b354b3978392b0948075b853b8928587b395b394b392b3b98343b140b1b031 1 11 (124919101985362) box14881_15_gram109 box14881_15_gram110
private theorem box14881_15_gram108_checked : box14881_15_gram108.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram108_run box14881_15_gram108_left_eq box14881_15_gram108_right_eq box14881_15_gram109_checked box14881_15_gram110_checked

private def box14881_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram107_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_15_gram111_run0 : Option (Grid 12) := box14881_15_gram111_run0Rows.map Grid.ofRows
private theorem box14881_15_gram111_run0_eq : (box14881_15_gram107_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_15_gram111_run0 := by decide +kernel

private theorem box14881_15_gram111_run : box14881_15_gram107_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_15_gram111_run0 :=
  box14881_15_gram111_run0_eq

def box14881_15_gram111 : Tree 12 := .close 1 0x87b3
private theorem box14881_15_gram111_checked : box14881_15_gram111.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram111_run (by decide +kernel)

def box14881_15_gram107 : Tree 12 := .split 0 0x0 3 11 (-73735091175479) box14881_15_gram108 box14881_15_gram111
theorem box14881_15_gram107_checked : box14881_15_gram107.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram107_run box14881_15_gram107_left_eq box14881_15_gram107_right_eq box14881_15_gram108_checked box14881_15_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
