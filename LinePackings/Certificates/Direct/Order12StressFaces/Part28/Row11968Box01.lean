module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11968_1_start : Option (Grid 12) := box11968_1_startRows.map Grid.ofRows
private theorem box11968_1_start_eq : (some (angleStart row11968Pattern row11968Cuts (204157319045446, 204526754952379))) = box11968_1_start := by decide +kernel

private def box11968_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_start.bind (run row11968Orientation.signs 3 0x6592b3729762))).map Grid.toRows)
private def box11968_1_gram0_run0 : Option (Grid 12) := box11968_1_gram0_run0Rows.map Grid.ofRows
private theorem box11968_1_gram0_run0_eq : (box11968_1_start.bind (run row11968Orientation.signs 3 0x6592b3729762)) = box11968_1_gram0_run0 := by decide +kernel

private theorem box11968_1_gram0_run : box11968_1_start.bind (run row11968Orientation.signs 3 0x6592b3729762) = box11968_1_gram0_run0 :=
  box11968_1_gram0_run0_eq

private def box11968_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram0_run0 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box11968_1_gram0_left : Option (Grid 12) := box11968_1_gram0_leftRows.map Grid.ofRows
private theorem box11968_1_gram0_left_eq : splitChild? row11968Orientation.signs box11968_1_gram0_run0 0 0 5 11 (-109603744591010) false = box11968_1_gram0_left := by decide +kernel

private def box11968_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram0_run0 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box11968_1_gram0_right : Option (Grid 12) := box11968_1_gram0_rightRows.map Grid.ofRows
private theorem box11968_1_gram0_right_eq : splitChild? row11968Orientation.signs box11968_1_gram0_run0 0 0 5 11 (-109603744591010) true = box11968_1_gram0_right := by decide +kernel

private def box11968_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7))).map Grid.toRows)
private def box11968_1_gram1_run0 : Option (Grid 12) := box11968_1_gram1_run0Rows.map Grid.ofRows
private theorem box11968_1_gram1_run0_eq : (box11968_1_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7)) = box11968_1_gram1_run0 := by decide +kernel

private theorem box11968_1_gram1_run : box11968_1_gram0_left.bind (run row11968Orientation.signs 3 0x65b853b853b7) = box11968_1_gram1_run0 :=
  box11968_1_gram1_run0_eq

private def box11968_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram1_run0 0 0 5 6 (92992516021198) false).map Grid.toRows)
private def box11968_1_gram1_left : Option (Grid 12) := box11968_1_gram1_leftRows.map Grid.ofRows
private theorem box11968_1_gram1_left_eq : splitChild? row11968Orientation.signs box11968_1_gram1_run0 0 0 5 6 (92992516021198) false = box11968_1_gram1_left := by decide +kernel

private def box11968_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram1_run0 0 0 5 6 (92992516021198) true).map Grid.toRows)
private def box11968_1_gram1_right : Option (Grid 12) := box11968_1_gram1_rightRows.map Grid.ofRows
private theorem box11968_1_gram1_right_eq : splitChild? row11968Orientation.signs box11968_1_gram1_run0 0 0 5 6 (92992516021198) true = box11968_1_gram1_right := by decide +kernel

private def box11968_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram1_left.bind (run row11968Orientation.signs 12 0x53b7b5965386a19465929172973221309286328693658265))).map Grid.toRows)
private def box11968_1_gram2_run0 : Option (Grid 12) := box11968_1_gram2_run0Rows.map Grid.ofRows
private theorem box11968_1_gram2_run0_eq : (box11968_1_gram1_left.bind (run row11968Orientation.signs 12 0x53b7b5965386a19465929172973221309286328693658265)) = box11968_1_gram2_run0 := by decide +kernel

private theorem box11968_1_gram2_run : box11968_1_gram1_left.bind (run row11968Orientation.signs 12 0x53b7b5965386a19465929172973221309286328693658265) = box11968_1_gram2_run0 :=
  box11968_1_gram2_run0_eq

private def box11968_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram2_run0 0 0 5 11 (-145512070910856) false).map Grid.toRows)
private def box11968_1_gram2_left : Option (Grid 12) := box11968_1_gram2_leftRows.map Grid.ofRows
private theorem box11968_1_gram2_left_eq : splitChild? row11968Orientation.signs box11968_1_gram2_run0 0 0 5 11 (-145512070910856) false = box11968_1_gram2_left := by decide +kernel

private def box11968_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram2_run0 0 0 5 11 (-145512070910856) true).map Grid.toRows)
private def box11968_1_gram2_right : Option (Grid 12) := box11968_1_gram2_rightRows.map Grid.ofRows
private theorem box11968_1_gram2_right_eq : splitChild? row11968Orientation.signs box11968_1_gram2_run0 0 0 5 11 (-145512070910856) true = box11968_1_gram2_right := by decide +kernel

private def box11968_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram2_left.bind (run row11968Orientation.signs 9 0xa194a172a952a271a2b8a7b5a2b582b5b285))).map Grid.toRows)
private def box11968_1_gram3_run0 : Option (Grid 12) := box11968_1_gram3_run0Rows.map Grid.ofRows
private theorem box11968_1_gram3_run0_eq : (box11968_1_gram2_left.bind (run row11968Orientation.signs 9 0xa194a172a952a271a2b8a7b5a2b582b5b285)) = box11968_1_gram3_run0 := by decide +kernel

private theorem box11968_1_gram3_run : box11968_1_gram2_left.bind (run row11968Orientation.signs 9 0xa194a172a952a271a2b8a7b5a2b582b5b285) = box11968_1_gram3_run0 :=
  box11968_1_gram3_run0_eq

def box11968_1_gram3 : Tree 12 := .close 9 0xa194a172a952a271a2b8a7b5a2b582b5b285
private theorem box11968_1_gram3_checked : box11968_1_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram3_run (by decide +kernel)

private def box11968_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram2_right.bind (run row11968Orientation.signs 3 0xb173a7b5b375))).map Grid.toRows)
private def box11968_1_gram4_run0 : Option (Grid 12) := box11968_1_gram4_run0Rows.map Grid.ofRows
private theorem box11968_1_gram4_run0_eq : (box11968_1_gram2_right.bind (run row11968Orientation.signs 3 0xb173a7b5b375)) = box11968_1_gram4_run0 := by decide +kernel

private theorem box11968_1_gram4_run : box11968_1_gram2_right.bind (run row11968Orientation.signs 3 0xb173a7b5b375) = box11968_1_gram4_run0 :=
  box11968_1_gram4_run0_eq

private def box11968_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram4_run0 0 0 5 6 (70244127553022) false).map Grid.toRows)
private def box11968_1_gram4_left : Option (Grid 12) := box11968_1_gram4_leftRows.map Grid.ofRows
private theorem box11968_1_gram4_left_eq : splitChild? row11968Orientation.signs box11968_1_gram4_run0 0 0 5 6 (70244127553022) false = box11968_1_gram4_left := by decide +kernel

private def box11968_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram4_run0 0 0 5 6 (70244127553022) true).map Grid.toRows)
private def box11968_1_gram4_right : Option (Grid 12) := box11968_1_gram4_rightRows.map Grid.ofRows
private theorem box11968_1_gram4_right_eq : splitChild? row11968Orientation.signs box11968_1_gram4_run0 0 0 5 6 (70244127553022) true = box11968_1_gram4_right := by decide +kernel

private def box11968_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram4_left.bind (run row11968Orientation.signs 2 0x81208265))).map Grid.toRows)
private def box11968_1_gram5_run0 : Option (Grid 12) := box11968_1_gram5_run0Rows.map Grid.ofRows
private theorem box11968_1_gram5_run0_eq : (box11968_1_gram4_left.bind (run row11968Orientation.signs 2 0x81208265)) = box11968_1_gram5_run0 := by decide +kernel

private theorem box11968_1_gram5_run : box11968_1_gram4_left.bind (run row11968Orientation.signs 2 0x81208265) = box11968_1_gram5_run0 :=
  box11968_1_gram5_run0_eq

def box11968_1_gram5 : Tree 12 := .close 2 0x81208265
private theorem box11968_1_gram5_checked : box11968_1_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram5_run (by decide +kernel)

private def box11968_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram4_right.bind (run row11968Orientation.signs 32 0x51ba51a851b781a78796b1a57695a1945163a17261727632b13251329721213061205120321021977295a975b375978350629732873260322130958653869286328587659365b2658265))).map Grid.toRows)
private def box11968_1_gram6_run0 : Option (Grid 12) := box11968_1_gram6_run0Rows.map Grid.ofRows
private theorem box11968_1_gram6_run0_eq : (box11968_1_gram4_right.bind (run row11968Orientation.signs 32 0x51ba51a851b781a78796b1a57695a1945163a17261727632b13251329721213061205120321021977295a975b375978350629732873260322130958653869286328587659365b2658265)) = box11968_1_gram6_run0 := by decide +kernel

private def box11968_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram6_run0.bind (run row11968Orientation.signs 5 0x51ba51a851b781a78796))).map Grid.toRows)
private def box11968_1_gram6_run32 : Option (Grid 12) := box11968_1_gram6_run32Rows.map Grid.ofRows
private theorem box11968_1_gram6_run32_eq : (box11968_1_gram6_run0.bind (run row11968Orientation.signs 5 0x51ba51a851b781a78796)) = box11968_1_gram6_run32 := by decide +kernel

private theorem box11968_1_gram6_run : box11968_1_gram4_right.bind (run row11968Orientation.signs 37 0x51ba51a851b781a78796b1a57695a1945163a17261727632b13251329721213061205120321021977295a975b375978350629732873260322130958653869286328587659365b2658265) = box11968_1_gram6_run32 :=
  run_from_eq row11968Orientation.signs 32 5 0x51ba51a851b781a78796b1a57695a1945163a17261727632b13251329721213061205120321021977295a975b375978350629732873260322130958653869286328587659365b2658265 box11968_1_gram6_run0_eq (box11968_1_gram6_run32_eq)

def box11968_1_gram6 : Tree 12 := .close 37 0x51ba51a851b781a78796b1a57695a1945163a17261727632b13251329721213061205120321021977295a975b375978350629732873260322130958653869286328587659365b2658265
private theorem box11968_1_gram6_checked : box11968_1_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram6_run (by decide +kernel)

def box11968_1_gram4 : Tree 12 := .split 3 0xb173a7b5b375 5 6 (70244127553022) box11968_1_gram5 box11968_1_gram6
private theorem box11968_1_gram4_checked : box11968_1_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram4_run box11968_1_gram4_left_eq box11968_1_gram4_right_eq box11968_1_gram5_checked box11968_1_gram6_checked

def box11968_1_gram2 : Tree 12 := .split 12 0x53b7b5965386a19465929172973221309286328693658265 5 11 (-145512070910856) box11968_1_gram3 box11968_1_gram4
private theorem box11968_1_gram2_checked : box11968_1_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram2_run box11968_1_gram2_left_eq box11968_1_gram2_right_eq box11968_1_gram3_checked box11968_1_gram4_checked

private def box11968_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram1_right.bind (run row11968Orientation.signs 1 0xb596))).map Grid.toRows)
private def box11968_1_gram7_run0 : Option (Grid 12) := box11968_1_gram7_run0Rows.map Grid.ofRows
private theorem box11968_1_gram7_run0_eq : (box11968_1_gram1_right.bind (run row11968Orientation.signs 1 0xb596)) = box11968_1_gram7_run0 := by decide +kernel

private theorem box11968_1_gram7_run : box11968_1_gram1_right.bind (run row11968Orientation.signs 1 0xb596) = box11968_1_gram7_run0 :=
  box11968_1_gram7_run0_eq

private def box11968_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram7_run0 0 0 5 6 (116822777867686) false).map Grid.toRows)
private def box11968_1_gram7_left : Option (Grid 12) := box11968_1_gram7_leftRows.map Grid.ofRows
private theorem box11968_1_gram7_left_eq : splitChild? row11968Orientation.signs box11968_1_gram7_run0 0 0 5 6 (116822777867686) false = box11968_1_gram7_left := by decide +kernel

private def box11968_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram7_run0 0 0 5 6 (116822777867686) true).map Grid.toRows)
private def box11968_1_gram7_right : Option (Grid 12) := box11968_1_gram7_rightRows.map Grid.ofRows
private theorem box11968_1_gram7_right_eq : splitChild? row11968Orientation.signs box11968_1_gram7_run0 0 0 5 6 (116822777867686) true = box11968_1_gram7_right := by decide +kernel

private def box11968_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram7_left.bind (run row11968Orientation.signs 29 0x932121303210219772a591a497b29172a952a271a7b5b2957285b965a19491729762a952973287322130a2b8b5969586928632859365b2658265))).map Grid.toRows)
private def box11968_1_gram8_run0 : Option (Grid 12) := box11968_1_gram8_run0Rows.map Grid.ofRows
private theorem box11968_1_gram8_run0_eq : (box11968_1_gram7_left.bind (run row11968Orientation.signs 29 0x932121303210219772a591a497b29172a952a271a7b5b2957285b965a19491729762a952973287322130a2b8b5969586928632859365b2658265)) = box11968_1_gram8_run0 := by decide +kernel

private theorem box11968_1_gram8_run : box11968_1_gram7_left.bind (run row11968Orientation.signs 29 0x932121303210219772a591a497b29172a952a271a7b5b2957285b965a19491729762a952973287322130a2b8b5969586928632859365b2658265) = box11968_1_gram8_run0 :=
  box11968_1_gram8_run0_eq

def box11968_1_gram8 : Tree 12 := .close 29 0x932121303210219772a591a497b29172a952a271a7b5b2957285b965a19491729762a952973287322130a2b8b5969586928632859365b2658265
private theorem box11968_1_gram8_checked : box11968_1_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram8_run (by decide +kernel)

private def box11968_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram7_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_1_gram9_run0 : Option (Grid 12) := box11968_1_gram9_run0Rows.map Grid.ofRows
private theorem box11968_1_gram9_run0_eq : (box11968_1_gram7_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_1_gram9_run0 := by decide +kernel

private theorem box11968_1_gram9_run : box11968_1_gram7_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_1_gram9_run0 :=
  box11968_1_gram9_run0_eq

def box11968_1_gram9 : Tree 12 := .close 1 0xb065
private theorem box11968_1_gram9_checked : box11968_1_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram9_run (by decide +kernel)

def box11968_1_gram7 : Tree 12 := .split 1 0xb596 5 6 (116822777867686) box11968_1_gram8 box11968_1_gram9
private theorem box11968_1_gram7_checked : box11968_1_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram7_run box11968_1_gram7_left_eq box11968_1_gram7_right_eq box11968_1_gram8_checked box11968_1_gram9_checked

def box11968_1_gram1 : Tree 12 := .split 3 0x65b853b853b7 5 6 (92992516021198) box11968_1_gram2 box11968_1_gram7
private theorem box11968_1_gram1_checked : box11968_1_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram1_run box11968_1_gram1_left_eq box11968_1_gram1_right_eq box11968_1_gram2_checked box11968_1_gram7_checked

private theorem box11968_1_gram10_run : box11968_1_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_1_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_1_gram0_right

private def box11968_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram0_right 0 0 5 6 (124929373640300) false).map Grid.toRows)
private def box11968_1_gram10_left : Option (Grid 12) := box11968_1_gram10_leftRows.map Grid.ofRows
private theorem box11968_1_gram10_left_eq : splitChild? row11968Orientation.signs box11968_1_gram0_right 0 0 5 6 (124929373640300) false = box11968_1_gram10_left := by decide +kernel

private def box11968_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram0_right 0 0 5 6 (124929373640300) true).map Grid.toRows)
private def box11968_1_gram10_right : Option (Grid 12) := box11968_1_gram10_rightRows.map Grid.ofRows
private theorem box11968_1_gram10_right_eq : splitChild? row11968Orientation.signs box11968_1_gram0_right 0 0 5 6 (124929373640300) true = box11968_1_gram10_right := by decide +kernel

private def box11968_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram10_left.bind (run row11968Orientation.signs 2 0x82655362))).map Grid.toRows)
private def box11968_1_gram11_run0 : Option (Grid 12) := box11968_1_gram11_run0Rows.map Grid.ofRows
private theorem box11968_1_gram11_run0_eq : (box11968_1_gram10_left.bind (run row11968Orientation.signs 2 0x82655362)) = box11968_1_gram11_run0 := by decide +kernel

private theorem box11968_1_gram11_run : box11968_1_gram10_left.bind (run row11968Orientation.signs 2 0x82655362) = box11968_1_gram11_run0 :=
  box11968_1_gram11_run0_eq

private def box11968_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram11_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box11968_1_gram11_left : Option (Grid 12) := box11968_1_gram11_leftRows.map Grid.ofRows
private theorem box11968_1_gram11_left_eq : splitChild? row11968Orientation.signs box11968_1_gram11_run0 0 0 5 11 (-62142239410325) false = box11968_1_gram11_left := by decide +kernel

private def box11968_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram11_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box11968_1_gram11_right : Option (Grid 12) := box11968_1_gram11_rightRows.map Grid.ofRows
private theorem box11968_1_gram11_right_eq : splitChild? row11968Orientation.signs box11968_1_gram11_run0 0 0 5 11 (-62142239410325) true = box11968_1_gram11_right := by decide +kernel

private theorem box11968_1_gram12_run : box11968_1_gram11_left.bind (run row11968Orientation.signs 0 0x0) = box11968_1_gram11_left :=
  run_from_zero row11968Orientation.signs 0 box11968_1_gram11_left

private def box11968_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram11_left 0 0 5 6 (85130682984261) false).map Grid.toRows)
private def box11968_1_gram12_left : Option (Grid 12) := box11968_1_gram12_leftRows.map Grid.ofRows
private theorem box11968_1_gram12_left_eq : splitChild? row11968Orientation.signs box11968_1_gram11_left 0 0 5 6 (85130682984261) false = box11968_1_gram12_left := by decide +kernel

private def box11968_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram11_left 0 0 5 6 (85130682984261) true).map Grid.toRows)
private def box11968_1_gram12_right : Option (Grid 12) := box11968_1_gram12_rightRows.map Grid.ofRows
private theorem box11968_1_gram12_right_eq : splitChild? row11968Orientation.signs box11968_1_gram11_left 0 0 5 6 (85130682984261) true = box11968_1_gram12_right := by decide +kernel

private def box11968_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram12_left.bind (run row11968Orientation.signs 24 0x932121303210219772959172973297219321213021973285936597839172973287322130538692863286936582655362))).map Grid.toRows)
private def box11968_1_gram13_run0 : Option (Grid 12) := box11968_1_gram13_run0Rows.map Grid.ofRows
private theorem box11968_1_gram13_run0_eq : (box11968_1_gram12_left.bind (run row11968Orientation.signs 24 0x932121303210219772959172973297219321213021973285936597839172973287322130538692863286936582655362)) = box11968_1_gram13_run0 := by decide +kernel

private theorem box11968_1_gram13_run : box11968_1_gram12_left.bind (run row11968Orientation.signs 24 0x932121303210219772959172973297219321213021973285936597839172973287322130538692863286936582655362) = box11968_1_gram13_run0 :=
  box11968_1_gram13_run0_eq

def box11968_1_gram13 : Tree 12 := .close 24 0x932121303210219772959172973297219321213021973285936597839172973287322130538692863286936582655362
private theorem box11968_1_gram13_checked : box11968_1_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram13_run (by decide +kernel)

private def box11968_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram12_right.bind (run row11968Orientation.signs 3 0x958653769365))).map Grid.toRows)
private def box11968_1_gram14_run0 : Option (Grid 12) := box11968_1_gram14_run0Rows.map Grid.ofRows
private theorem box11968_1_gram14_run0_eq : (box11968_1_gram12_right.bind (run row11968Orientation.signs 3 0x958653769365)) = box11968_1_gram14_run0 := by decide +kernel

private theorem box11968_1_gram14_run : box11968_1_gram12_right.bind (run row11968Orientation.signs 3 0x958653769365) = box11968_1_gram14_run0 :=
  box11968_1_gram14_run0_eq

private def box11968_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram14_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box11968_1_gram14_left : Option (Grid 12) := box11968_1_gram14_leftRows.map Grid.ofRows
private theorem box11968_1_gram14_left_eq : splitChild? row11968Orientation.signs box11968_1_gram14_run0 0 0 5 11 (-85872992000668) false = box11968_1_gram14_left := by decide +kernel

private def box11968_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram14_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box11968_1_gram14_right : Option (Grid 12) := box11968_1_gram14_rightRows.map Grid.ofRows
private theorem box11968_1_gram14_right_eq : splitChild? row11968Orientation.signs box11968_1_gram14_run0 0 0 5 11 (-85872992000668) true = box11968_1_gram14_right := by decide +kernel

private def box11968_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram14_left.bind (run row11968Orientation.signs 11 0xa194917221303276a9857685a875978387b587baa7b5))).map Grid.toRows)
private def box11968_1_gram15_run0 : Option (Grid 12) := box11968_1_gram15_run0Rows.map Grid.ofRows
private theorem box11968_1_gram15_run0_eq : (box11968_1_gram14_left.bind (run row11968Orientation.signs 11 0xa194917221303276a9857685a875978387b587baa7b5)) = box11968_1_gram15_run0 := by decide +kernel

private theorem box11968_1_gram15_run : box11968_1_gram14_left.bind (run row11968Orientation.signs 11 0xa194917221303276a9857685a875978387b587baa7b5) = box11968_1_gram15_run0 :=
  box11968_1_gram15_run0_eq

private def box11968_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram15_run0 0 0 5 6 (105030028312280) false).map Grid.toRows)
private def box11968_1_gram15_left : Option (Grid 12) := box11968_1_gram15_leftRows.map Grid.ofRows
private theorem box11968_1_gram15_left_eq : splitChild? row11968Orientation.signs box11968_1_gram15_run0 0 0 5 6 (105030028312280) false = box11968_1_gram15_left := by decide +kernel

private def box11968_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram15_run0 0 0 5 6 (105030028312280) true).map Grid.toRows)
private def box11968_1_gram15_right : Option (Grid 12) := box11968_1_gram15_rightRows.map Grid.ofRows
private theorem box11968_1_gram15_right_eq : splitChild? row11968Orientation.signs box11968_1_gram15_run0 0 0 5 6 (105030028312280) true = box11968_1_gram15_right := by decide +kernel

private def box11968_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram15_left.bind (run row11968Orientation.signs 15 0x3120219791a49783a952a271213095869286328672858765936582655362))).map Grid.toRows)
private def box11968_1_gram16_run0 : Option (Grid 12) := box11968_1_gram16_run0Rows.map Grid.ofRows
private theorem box11968_1_gram16_run0_eq : (box11968_1_gram15_left.bind (run row11968Orientation.signs 15 0x3120219791a49783a952a271213095869286328672858765936582655362)) = box11968_1_gram16_run0 := by decide +kernel

private theorem box11968_1_gram16_run : box11968_1_gram15_left.bind (run row11968Orientation.signs 15 0x3120219791a49783a952a271213095869286328672858765936582655362) = box11968_1_gram16_run0 :=
  box11968_1_gram16_run0_eq

def box11968_1_gram16 : Tree 12 := .close 15 0x3120219791a49783a952a271213095869286328672858765936582655362
private theorem box11968_1_gram16_checked : box11968_1_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram16_run (by decide +kernel)

private def box11968_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram15_right.bind (run row11968Orientation.signs 11 0x91a4a1729172a952a271a2b7b2869286a28572858265))).map Grid.toRows)
private def box11968_1_gram17_run0 : Option (Grid 12) := box11968_1_gram17_run0Rows.map Grid.ofRows
private theorem box11968_1_gram17_run0_eq : (box11968_1_gram15_right.bind (run row11968Orientation.signs 11 0x91a4a1729172a952a271a2b7b2869286a28572858265)) = box11968_1_gram17_run0 := by decide +kernel

private theorem box11968_1_gram17_run : box11968_1_gram15_right.bind (run row11968Orientation.signs 11 0x91a4a1729172a952a271a2b7b2869286a28572858265) = box11968_1_gram17_run0 :=
  box11968_1_gram17_run0_eq

def box11968_1_gram17 : Tree 12 := .close 11 0x91a4a1729172a952a271a2b7b2869286a28572858265
private theorem box11968_1_gram17_checked : box11968_1_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram17_run (by decide +kernel)

def box11968_1_gram15 : Tree 12 := .split 11 0xa194917221303276a9857685a875978387b587baa7b5 5 6 (105030028312280) box11968_1_gram16 box11968_1_gram17
private theorem box11968_1_gram15_checked : box11968_1_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram15_run box11968_1_gram15_left_eq box11968_1_gram15_right_eq box11968_1_gram16_checked box11968_1_gram17_checked

private def box11968_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram14_right.bind (run row11968Orientation.signs 7 0x213032769785768587b587baa7b5))).map Grid.toRows)
private def box11968_1_gram18_run0 : Option (Grid 12) := box11968_1_gram18_run0Rows.map Grid.ofRows
private theorem box11968_1_gram18_run0_eq : (box11968_1_gram14_right.bind (run row11968Orientation.signs 7 0x213032769785768587b587baa7b5)) = box11968_1_gram18_run0 := by decide +kernel

private theorem box11968_1_gram18_run : box11968_1_gram14_right.bind (run row11968Orientation.signs 7 0x213032769785768587b587baa7b5) = box11968_1_gram18_run0 :=
  box11968_1_gram18_run0_eq

private def box11968_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram18_run0 0 0 5 6 (105030028312280) false).map Grid.toRows)
private def box11968_1_gram18_left : Option (Grid 12) := box11968_1_gram18_leftRows.map Grid.ofRows
private theorem box11968_1_gram18_left_eq : splitChild? row11968Orientation.signs box11968_1_gram18_run0 0 0 5 6 (105030028312280) false = box11968_1_gram18_left := by decide +kernel

private def box11968_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram18_run0 0 0 5 6 (105030028312280) true).map Grid.toRows)
private def box11968_1_gram18_right : Option (Grid 12) := box11968_1_gram18_rightRows.map Grid.ofRows
private theorem box11968_1_gram18_right_eq : splitChild? row11968Orientation.signs box11968_1_gram18_run0 0 0 5 6 (105030028312280) true = box11968_1_gram18_right := by decide +kernel

private def box11968_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram18_left.bind (run row11968Orientation.signs 11 0x3120219797b5b96597659783958687b5b86593655362))).map Grid.toRows)
private def box11968_1_gram19_run0 : Option (Grid 12) := box11968_1_gram19_run0Rows.map Grid.ofRows
private theorem box11968_1_gram19_run0_eq : (box11968_1_gram18_left.bind (run row11968Orientation.signs 11 0x3120219797b5b96597659783958687b5b86593655362)) = box11968_1_gram19_run0 := by decide +kernel

private theorem box11968_1_gram19_run : box11968_1_gram18_left.bind (run row11968Orientation.signs 11 0x3120219797b5b96597659783958687b5b86593655362) = box11968_1_gram19_run0 :=
  box11968_1_gram19_run0_eq

def box11968_1_gram19 : Tree 12 := .close 11 0x3120219797b5b96597659783958687b5b86593655362
private theorem box11968_1_gram19_checked : box11968_1_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram19_run (by decide +kernel)

private def box11968_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram18_right.bind (run row11968Orientation.signs 16 0x3120219797b59785b97597829721213032102197958692867285b96597658265))).map Grid.toRows)
private def box11968_1_gram20_run0 : Option (Grid 12) := box11968_1_gram20_run0Rows.map Grid.ofRows
private theorem box11968_1_gram20_run0_eq : (box11968_1_gram18_right.bind (run row11968Orientation.signs 16 0x3120219797b59785b97597829721213032102197958692867285b96597658265)) = box11968_1_gram20_run0 := by decide +kernel

private theorem box11968_1_gram20_run : box11968_1_gram18_right.bind (run row11968Orientation.signs 16 0x3120219797b59785b97597829721213032102197958692867285b96597658265) = box11968_1_gram20_run0 :=
  box11968_1_gram20_run0_eq

def box11968_1_gram20 : Tree 12 := .close 16 0x3120219797b59785b97597829721213032102197958692867285b96597658265
private theorem box11968_1_gram20_checked : box11968_1_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram20_run (by decide +kernel)

def box11968_1_gram18 : Tree 12 := .split 7 0x213032769785768587b587baa7b5 5 6 (105030028312280) box11968_1_gram19 box11968_1_gram20
private theorem box11968_1_gram18_checked : box11968_1_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram18_run box11968_1_gram18_left_eq box11968_1_gram18_right_eq box11968_1_gram19_checked box11968_1_gram20_checked

def box11968_1_gram14 : Tree 12 := .split 3 0x958653769365 5 11 (-85872992000668) box11968_1_gram15 box11968_1_gram18
private theorem box11968_1_gram14_checked : box11968_1_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram14_run box11968_1_gram14_left_eq box11968_1_gram14_right_eq box11968_1_gram15_checked box11968_1_gram18_checked

def box11968_1_gram12 : Tree 12 := .split 0 0x0 5 6 (85130682984261) box11968_1_gram13 box11968_1_gram14
private theorem box11968_1_gram12_checked : box11968_1_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram12_run box11968_1_gram12_left_eq box11968_1_gram12_right_eq box11968_1_gram13_checked box11968_1_gram14_checked

private def box11968_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram11_right.bind (run row11968Orientation.signs 32 0xa194a972a1729172a9419721213032102197a2b591a4a1949783a172917221303210b5a721977285a97593659783213053873276a7b587b5a2b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285))).map Grid.toRows)
private def box11968_1_gram21_run0 : Option (Grid 12) := box11968_1_gram21_run0Rows.map Grid.ofRows
private theorem box11968_1_gram21_run0_eq : (box11968_1_gram11_right.bind (run row11968Orientation.signs 32 0xa194a972a1729172a9419721213032102197a2b591a4a1949783a172917221303210b5a721977285a97593659783213053873276a7b587b5a2b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285)) = box11968_1_gram21_run0 := by decide +kernel

private def box11968_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram21_run0.bind (run row11968Orientation.signs 9 0xa194a972a1729172a9419721213032102197))).map Grid.toRows)
private def box11968_1_gram21_run32 : Option (Grid 12) := box11968_1_gram21_run32Rows.map Grid.ofRows
private theorem box11968_1_gram21_run32_eq : (box11968_1_gram21_run0.bind (run row11968Orientation.signs 9 0xa194a972a1729172a9419721213032102197)) = box11968_1_gram21_run32 := by decide +kernel

private theorem box11968_1_gram21_run : box11968_1_gram11_right.bind (run row11968Orientation.signs 41 0xa194a972a1729172a9419721213032102197a2b591a4a1949783a172917221303210b5a721977285a97593659783213053873276a7b587b5a2b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285) = box11968_1_gram21_run32 :=
  run_from_eq row11968Orientation.signs 32 9 0xa194a972a1729172a9419721213032102197a2b591a4a1949783a172917221303210b5a721977285a97593659783213053873276a7b587b5a2b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285 box11968_1_gram21_run0_eq (box11968_1_gram21_run32_eq)

def box11968_1_gram21 : Tree 12 := .close 41 0xa194a972a1729172a9419721213032102197a2b591a4a1949783a172917221303210b5a721977285a97593659783213053873276a7b587b5a2b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285
private theorem box11968_1_gram21_checked : box11968_1_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram21_run (by decide +kernel)

def box11968_1_gram11 : Tree 12 := .split 2 0x82655362 5 11 (-62142239410325) box11968_1_gram12 box11968_1_gram21
private theorem box11968_1_gram11_checked : box11968_1_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram11_run box11968_1_gram11_left_eq box11968_1_gram11_right_eq box11968_1_gram12_checked box11968_1_gram21_checked

private def box11968_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram10_right.bind (run row11968Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11968_1_gram22_run0 : Option (Grid 12) := box11968_1_gram22_run0Rows.map Grid.ofRows
private theorem box11968_1_gram22_run0_eq : (box11968_1_gram10_right.bind (run row11968Orientation.signs 2 0x61306032)) = box11968_1_gram22_run0 := by decide +kernel

private theorem box11968_1_gram22_run : box11968_1_gram10_right.bind (run row11968Orientation.signs 2 0x61306032) = box11968_1_gram22_run0 :=
  box11968_1_gram22_run0_eq

private def box11968_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram22_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box11968_1_gram22_left : Option (Grid 12) := box11968_1_gram22_leftRows.map Grid.ofRows
private theorem box11968_1_gram22_left_eq : splitChild? row11968Orientation.signs box11968_1_gram22_run0 0 0 5 11 (-62142239410325) false = box11968_1_gram22_left := by decide +kernel

private def box11968_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram22_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box11968_1_gram22_right : Option (Grid 12) := box11968_1_gram22_rightRows.map Grid.ofRows
private theorem box11968_1_gram22_right_eq : splitChild? row11968Orientation.signs box11968_1_gram22_run0 0 0 5 11 (-62142239410325) true = box11968_1_gram22_right := by decide +kernel

private theorem box11968_1_gram23_run : box11968_1_gram22_left.bind (run row11968Orientation.signs 0 0x0) = box11968_1_gram22_left :=
  run_from_zero row11968Orientation.signs 0 box11968_1_gram22_left

private def box11968_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram22_left 0 0 5 6 (152403552038993) false).map Grid.toRows)
private def box11968_1_gram23_left : Option (Grid 12) := box11968_1_gram23_leftRows.map Grid.ofRows
private theorem box11968_1_gram23_left_eq : splitChild? row11968Orientation.signs box11968_1_gram22_left 0 0 5 6 (152403552038993) false = box11968_1_gram23_left := by decide +kernel

private def box11968_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram22_left 0 0 5 6 (152403552038993) true).map Grid.toRows)
private def box11968_1_gram23_right : Option (Grid 12) := box11968_1_gram23_rightRows.map Grid.ofRows
private theorem box11968_1_gram23_right_eq : splitChild? row11968Orientation.signs box11968_1_gram22_left 0 0 5 6 (152403552038993) true = box11968_1_gram23_right := by decide +kernel

private def box11968_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram23_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265))).map Grid.toRows)
private def box11968_1_gram24_run0 : Option (Grid 12) := box11968_1_gram24_run0Rows.map Grid.ofRows
private theorem box11968_1_gram24_run0_eq : (box11968_1_gram23_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265)) = box11968_1_gram24_run0 := by decide +kernel

private theorem box11968_1_gram24_run : box11968_1_gram23_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265) = box11968_1_gram24_run0 :=
  box11968_1_gram24_run0_eq

private def box11968_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram24_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box11968_1_gram24_left : Option (Grid 12) := box11968_1_gram24_leftRows.map Grid.ofRows
private theorem box11968_1_gram24_left_eq : splitChild? row11968Orientation.signs box11968_1_gram24_run0 0 0 5 11 (-85872992000668) false = box11968_1_gram24_left := by decide +kernel

private def box11968_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_1_gram24_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box11968_1_gram24_right : Option (Grid 12) := box11968_1_gram24_rightRows.map Grid.ofRows
private theorem box11968_1_gram24_right_eq : splitChild? row11968Orientation.signs box11968_1_gram24_run0 0 0 5 11 (-85872992000668) true = box11968_1_gram24_right := by decide +kernel

private def box11968_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram24_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_1_gram25_run0 : Option (Grid 12) := box11968_1_gram25_run0Rows.map Grid.ofRows
private theorem box11968_1_gram25_run0_eq : (box11968_1_gram24_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_1_gram25_run0 := by decide +kernel

private theorem box11968_1_gram25_run : box11968_1_gram24_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_1_gram25_run0 :=
  box11968_1_gram25_run0_eq

def box11968_1_gram25 : Tree 12 := .close 1 0xb065
private theorem box11968_1_gram25_checked : box11968_1_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box11968_1_gram25_run (by decide +kernel)

private def box11968_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram24_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5))).map Grid.toRows)
private def box11968_1_gram26_run0 : Option (Grid 12) := box11968_1_gram26_run0Rows.map Grid.ofRows
private theorem box11968_1_gram26_run0_eq : (box11968_1_gram24_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5)) = box11968_1_gram26_run0 := by decide +kernel

private theorem box11968_1_gram26_run : box11968_1_gram24_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5) = box11968_1_gram26_run0 :=
  box11968_1_gram26_run0_eq

def box11968_1_gram26 : Tree 12 := .close 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5
private theorem box11968_1_gram26_checked : box11968_1_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram26_run (by decide +kernel)

def box11968_1_gram24 : Tree 12 := .split 5 0x9586b2869286a2858265 5 11 (-85872992000668) box11968_1_gram25 box11968_1_gram26
private theorem box11968_1_gram24_checked : box11968_1_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram24_run box11968_1_gram24_left_eq box11968_1_gram24_right_eq box11968_1_gram25_checked box11968_1_gram26_checked

private def box11968_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram23_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_1_gram27_run0 : Option (Grid 12) := box11968_1_gram27_run0Rows.map Grid.ofRows
private theorem box11968_1_gram27_run0_eq : (box11968_1_gram23_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_1_gram27_run0 := by decide +kernel

private theorem box11968_1_gram27_run : box11968_1_gram23_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_1_gram27_run0 :=
  box11968_1_gram27_run0_eq

def box11968_1_gram27 : Tree 12 := .close 1 0xb065
private theorem box11968_1_gram27_checked : box11968_1_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram27_run (by decide +kernel)

def box11968_1_gram23 : Tree 12 := .split 0 0x0 5 6 (152403552038993) box11968_1_gram24 box11968_1_gram27
private theorem box11968_1_gram23_checked : box11968_1_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11968_1_gram23_run box11968_1_gram23_left_eq box11968_1_gram23_right_eq box11968_1_gram24_checked box11968_1_gram27_checked

private def box11968_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_1_gram22_right.bind (run row11968Orientation.signs 29 0xa194a1838163a952a27161a7a376a276a6b5a2b57685a875a194917261722130a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5))).map Grid.toRows)
private def box11968_1_gram28_run0 : Option (Grid 12) := box11968_1_gram28_run0Rows.map Grid.ofRows
private theorem box11968_1_gram28_run0_eq : (box11968_1_gram22_right.bind (run row11968Orientation.signs 29 0xa194a1838163a952a27161a7a376a276a6b5a2b57685a875a194917261722130a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5)) = box11968_1_gram28_run0 := by decide +kernel

private theorem box11968_1_gram28_run : box11968_1_gram22_right.bind (run row11968Orientation.signs 29 0xa194a1838163a952a27161a7a376a276a6b5a2b57685a875a194917261722130a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5) = box11968_1_gram28_run0 :=
  box11968_1_gram28_run0_eq

def box11968_1_gram28 : Tree 12 := .close 29 0xa194a1838163a952a27161a7a376a276a6b5a2b57685a875a194917261722130a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5
private theorem box11968_1_gram28_checked : box11968_1_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11968_1_gram28_run (by decide +kernel)

def box11968_1_gram22 : Tree 12 := .split 2 0x61306032 5 11 (-62142239410325) box11968_1_gram23 box11968_1_gram28
private theorem box11968_1_gram22_checked : box11968_1_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram22_run box11968_1_gram22_left_eq box11968_1_gram22_right_eq box11968_1_gram23_checked box11968_1_gram28_checked

def box11968_1_gram10 : Tree 12 := .split 0 0x0 5 6 (124929373640300) box11968_1_gram11 box11968_1_gram22
private theorem box11968_1_gram10_checked : box11968_1_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_1_gram10_run box11968_1_gram10_left_eq box11968_1_gram10_right_eq box11968_1_gram11_checked box11968_1_gram22_checked

def box11968_1_gram0 : Tree 12 := .split 3 0x6592b3729762 5 11 (-109603744591010) box11968_1_gram1 box11968_1_gram10
private theorem box11968_1_gram0_checked : box11968_1_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_1_start = true :=
  Tree.checkToFrom_split_eq box11968_1_gram0_run box11968_1_gram0_left_eq box11968_1_gram0_right_eq box11968_1_gram1_checked box11968_1_gram10_checked

def box11968_1 : CoherenceTree 12 := .box box11968_1_gram0

theorem box11968_1_checked : box11968_1.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11968_1_gram0)
    box11968_1_start_eq box11968_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
