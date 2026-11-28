module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.Bounds

/-! # Gram checks for row 23817 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_5_gram1_run0 : Option (Grid 12) := box23817_5_gram1_run0Rows.map Grid.ofRows
private theorem box23817_5_gram1_run0_eq : (box23817_5_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_5_gram1_run0 := by decide +kernel

private theorem box23817_5_gram1_run : box23817_5_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_5_gram1_run0 :=
  box23817_5_gram1_run0_eq

private def box23817_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram1_run0 0 0 0 7 (93845228291430) false).map Grid.toRows)
private def box23817_5_gram1_left : Option (Grid 12) := box23817_5_gram1_leftRows.map Grid.ofRows
private theorem box23817_5_gram1_left_eq : splitChild? row23817Orientation.signs box23817_5_gram1_run0 0 0 0 7 (93845228291430) false = box23817_5_gram1_left := by decide +kernel

private def box23817_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram1_run0 0 0 0 7 (93845228291430) true).map Grid.toRows)
private def box23817_5_gram1_right : Option (Grid 12) := box23817_5_gram1_rightRows.map Grid.ofRows
private theorem box23817_5_gram1_right_eq : splitChild? row23817Orientation.signs box23817_5_gram1_run0 0 0 0 7 (93845228291430) true = box23817_5_gram1_right := by decide +kernel

private def box23817_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_5_gram2_run0 : Option (Grid 12) := box23817_5_gram2_run0Rows.map Grid.ofRows
private theorem box23817_5_gram2_run0_eq : (box23817_5_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_5_gram2_run0 := by decide +kernel

private theorem box23817_5_gram2_run : box23817_5_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_5_gram2_run0 :=
  box23817_5_gram2_run0_eq

def box23817_5_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_5_gram2_checked : box23817_5_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram2_run (by decide +kernel)

private def box23817_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_5_gram3_run0 : Option (Grid 12) := box23817_5_gram3_run0Rows.map Grid.ofRows
private theorem box23817_5_gram3_run0_eq : (box23817_5_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_5_gram3_run0 := by decide +kernel

private theorem box23817_5_gram3_run : box23817_5_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_5_gram3_run0 :=
  box23817_5_gram3_run0_eq

private def box23817_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram3_run0 0 0 1 2 (81454794720473) false).map Grid.toRows)
private def box23817_5_gram3_left : Option (Grid 12) := box23817_5_gram3_leftRows.map Grid.ofRows
private theorem box23817_5_gram3_left_eq : splitChild? row23817Orientation.signs box23817_5_gram3_run0 0 0 1 2 (81454794720473) false = box23817_5_gram3_left := by decide +kernel

private def box23817_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram3_run0 0 0 1 2 (81454794720473) true).map Grid.toRows)
private def box23817_5_gram3_right : Option (Grid 12) := box23817_5_gram3_rightRows.map Grid.ofRows
private theorem box23817_5_gram3_right_eq : splitChild? row23817Orientation.signs box23817_5_gram3_run0 0 0 1 2 (81454794720473) true = box23817_5_gram3_right := by decide +kernel

private def box23817_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram3_left.bind (run row23817Orientation.signs 11 0x21603210715360525021216073203210605253215021))).map Grid.toRows)
private def box23817_5_gram4_run0 : Option (Grid 12) := box23817_5_gram4_run0Rows.map Grid.ofRows
private theorem box23817_5_gram4_run0_eq : (box23817_5_gram3_left.bind (run row23817Orientation.signs 11 0x21603210715360525021216073203210605253215021)) = box23817_5_gram4_run0 := by decide +kernel

private theorem box23817_5_gram4_run : box23817_5_gram3_left.bind (run row23817Orientation.signs 11 0x21603210715360525021216073203210605253215021) = box23817_5_gram4_run0 :=
  box23817_5_gram4_run0_eq

private def box23817_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram4_run0 0 0 0 7 (112538421205007) false).map Grid.toRows)
private def box23817_5_gram4_left : Option (Grid 12) := box23817_5_gram4_leftRows.map Grid.ofRows
private theorem box23817_5_gram4_left_eq : splitChild? row23817Orientation.signs box23817_5_gram4_run0 0 0 0 7 (112538421205007) false = box23817_5_gram4_left := by decide +kernel

private def box23817_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram4_run0 0 0 0 7 (112538421205007) true).map Grid.toRows)
private def box23817_5_gram4_right : Option (Grid 12) := box23817_5_gram4_rightRows.map Grid.ofRows
private theorem box23817_5_gram4_right_eq : splitChild? row23817Orientation.signs box23817_5_gram4_run0 0 0 0 7 (112538421205007) true = box23817_5_gram4_right := by decide +kernel

private def box23817_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram4_left.bind (run row23817Orientation.signs 7 0x7053537173515031537071307320))).map Grid.toRows)
private def box23817_5_gram5_run0 : Option (Grid 12) := box23817_5_gram5_run0Rows.map Grid.ofRows
private theorem box23817_5_gram5_run0_eq : (box23817_5_gram4_left.bind (run row23817Orientation.signs 7 0x7053537173515031537071307320)) = box23817_5_gram5_run0 := by decide +kernel

private theorem box23817_5_gram5_run : box23817_5_gram4_left.bind (run row23817Orientation.signs 7 0x7053537173515031537071307320) = box23817_5_gram5_run0 :=
  box23817_5_gram5_run0_eq

def box23817_5_gram5 : Tree 12 := .close 7 0x7053537173515031537071307320
private theorem box23817_5_gram5_checked : box23817_5_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram5_run (by decide +kernel)

private def box23817_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram4_right.bind (run row23817Orientation.signs 5 0x71537532735176207120))).map Grid.toRows)
private def box23817_5_gram6_run0 : Option (Grid 12) := box23817_5_gram6_run0Rows.map Grid.ofRows
private theorem box23817_5_gram6_run0_eq : (box23817_5_gram4_right.bind (run row23817Orientation.signs 5 0x71537532735176207120)) = box23817_5_gram6_run0 := by decide +kernel

private theorem box23817_5_gram6_run : box23817_5_gram4_right.bind (run row23817Orientation.signs 5 0x71537532735176207120) = box23817_5_gram6_run0 :=
  box23817_5_gram6_run0_eq

private def box23817_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram6_run0 0 0 1 2 (67754571832941) false).map Grid.toRows)
private def box23817_5_gram6_left : Option (Grid 12) := box23817_5_gram6_leftRows.map Grid.ofRows
private theorem box23817_5_gram6_left_eq : splitChild? row23817Orientation.signs box23817_5_gram6_run0 0 0 1 2 (67754571832941) false = box23817_5_gram6_left := by decide +kernel

private def box23817_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram6_run0 0 0 1 2 (67754571832941) true).map Grid.toRows)
private def box23817_5_gram6_right : Option (Grid 12) := box23817_5_gram6_rightRows.map Grid.ofRows
private theorem box23817_5_gram6_right_eq : splitChild? row23817Orientation.signs box23817_5_gram6_run0 0 0 1 2 (67754571832941) true = box23817_5_gram6_right := by decide +kernel

private def box23817_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram6_left.bind (run row23817Orientation.signs 18 0x76217160216076a997537153605276327532a67173513251762163215321502171206120))).map Grid.toRows)
private def box23817_5_gram7_run0 : Option (Grid 12) := box23817_5_gram7_run0Rows.map Grid.ofRows
private theorem box23817_5_gram7_run0_eq : (box23817_5_gram6_left.bind (run row23817Orientation.signs 18 0x76217160216076a997537153605276327532a67173513251762163215321502171206120)) = box23817_5_gram7_run0 := by decide +kernel

private theorem box23817_5_gram7_run : box23817_5_gram6_left.bind (run row23817Orientation.signs 18 0x76217160216076a997537153605276327532a67173513251762163215321502171206120) = box23817_5_gram7_run0 :=
  box23817_5_gram7_run0_eq

def box23817_5_gram7 : Tree 12 := .close 18 0x76217160216076a997537153605276327532a67173513251762163215321502171206120
private theorem box23817_5_gram7_checked : box23817_5_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram7_run (by decide +kernel)

private def box23817_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram6_right.bind (run row23817Orientation.signs 9 0x76a9a6717621975361527132732071203210))).map Grid.toRows)
private def box23817_5_gram8_run0 : Option (Grid 12) := box23817_5_gram8_run0Rows.map Grid.ofRows
private theorem box23817_5_gram8_run0_eq : (box23817_5_gram6_right.bind (run row23817Orientation.signs 9 0x76a9a6717621975361527132732071203210)) = box23817_5_gram8_run0 := by decide +kernel

private theorem box23817_5_gram8_run : box23817_5_gram6_right.bind (run row23817Orientation.signs 9 0x76a9a6717621975361527132732071203210) = box23817_5_gram8_run0 :=
  box23817_5_gram8_run0_eq

def box23817_5_gram8 : Tree 12 := .close 9 0x76a9a6717621975361527132732071203210
private theorem box23817_5_gram8_checked : box23817_5_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram8_run (by decide +kernel)

def box23817_5_gram6 : Tree 12 := .split 5 0x71537532735176207120 1 2 (67754571832941) box23817_5_gram7 box23817_5_gram8
private theorem box23817_5_gram6_checked : box23817_5_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram6_run box23817_5_gram6_left_eq box23817_5_gram6_right_eq box23817_5_gram7_checked box23817_5_gram8_checked

def box23817_5_gram4 : Tree 12 := .split 11 0x21603210715360525021216073203210605253215021 0 7 (112538421205007) box23817_5_gram5 box23817_5_gram6
private theorem box23817_5_gram4_checked : box23817_5_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram4_run box23817_5_gram4_left_eq box23817_5_gram4_right_eq box23817_5_gram5_checked box23817_5_gram6_checked

private def box23817_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210))).map Grid.toRows)
private def box23817_5_gram9_run0 : Option (Grid 12) := box23817_5_gram9_run0Rows.map Grid.ofRows
private theorem box23817_5_gram9_run0_eq : (box23817_5_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210)) = box23817_5_gram9_run0 := by decide +kernel

private theorem box23817_5_gram9_run : box23817_5_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210) = box23817_5_gram9_run0 :=
  box23817_5_gram9_run0_eq

def box23817_5_gram9 : Tree 12 := .close 11 0x73217130731071327031732071203210713221303210
private theorem box23817_5_gram9_checked : box23817_5_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram9_run (by decide +kernel)

def box23817_5_gram3 : Tree 12 := .split 1 0x2130 1 2 (81454794720473) box23817_5_gram4 box23817_5_gram9
private theorem box23817_5_gram3_checked : box23817_5_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram3_run box23817_5_gram3_left_eq box23817_5_gram3_right_eq box23817_5_gram4_checked box23817_5_gram9_checked

def box23817_5_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (93845228291430) box23817_5_gram2 box23817_5_gram3
theorem box23817_5_gram1_checked : box23817_5_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram1_run box23817_5_gram1_left_eq box23817_5_gram1_right_eq box23817_5_gram2_checked box23817_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
