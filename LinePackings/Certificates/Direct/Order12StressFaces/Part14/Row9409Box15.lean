module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box9409_15_start : Option (Grid 12) := box9409_15_startRows.map Grid.ofRows
private theorem box9409_15_start_eq : (some (angleStart row9409Pattern row9409Cuts (209329421742506, 209698857649439))) = box9409_15_start := by decide +kernel

private def box9409_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_start.bind (run row9409Orientation.signs 1 0x5042))).map Grid.toRows)
private def box9409_15_gram0_run0 : Option (Grid 12) := box9409_15_gram0_run0Rows.map Grid.ofRows
private theorem box9409_15_gram0_run0_eq : (box9409_15_start.bind (run row9409Orientation.signs 1 0x5042)) = box9409_15_gram0_run0 := by decide +kernel

private theorem box9409_15_gram0_run : box9409_15_start.bind (run row9409Orientation.signs 1 0x5042) = box9409_15_gram0_run0 :=
  box9409_15_gram0_run0_eq

private def box9409_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram0_run0 0 0 6 9 (-121726370613166) false).map Grid.toRows)
private def box9409_15_gram0_left : Option (Grid 12) := box9409_15_gram0_leftRows.map Grid.ofRows
private theorem box9409_15_gram0_left_eq : splitChild? row9409Orientation.signs box9409_15_gram0_run0 0 0 6 9 (-121726370613166) false = box9409_15_gram0_left := by decide +kernel

private def box9409_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram0_run0 0 0 6 9 (-121726370613166) true).map Grid.toRows)
private def box9409_15_gram0_right : Option (Grid 12) := box9409_15_gram0_rightRows.map Grid.ofRows
private theorem box9409_15_gram0_right_eq : splitChild? row9409Orientation.signs box9409_15_gram0_run0 0 0 6 9 (-121726370613166) true = box9409_15_gram0_right := by decide +kernel

private def box9409_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9))).map Grid.toRows)
private def box9409_15_gram1_run0 : Option (Grid 12) := box9409_15_gram1_run0Rows.map Grid.ofRows
private theorem box9409_15_gram1_run0_eq : (box9409_15_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9)) = box9409_15_gram1_run0 := by decide +kernel

private theorem box9409_15_gram1_run : box9409_15_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9) = box9409_15_gram1_run0 :=
  box9409_15_gram1_run0_eq

private def box9409_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram1_run0 0 0 5 6 (90589125704713) false).map Grid.toRows)
private def box9409_15_gram1_left : Option (Grid 12) := box9409_15_gram1_leftRows.map Grid.ofRows
private theorem box9409_15_gram1_left_eq : splitChild? row9409Orientation.signs box9409_15_gram1_run0 0 0 5 6 (90589125704713) false = box9409_15_gram1_left := by decide +kernel

private def box9409_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram1_run0 0 0 5 6 (90589125704713) true).map Grid.toRows)
private def box9409_15_gram1_right : Option (Grid 12) := box9409_15_gram1_rightRows.map Grid.ofRows
private theorem box9409_15_gram1_right_eq : splitChild? row9409Orientation.signs box9409_15_gram1_run0 0 0 5 6 (90589125704713) true = box9409_15_gram1_right := by decide +kernel

private def box9409_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram1_left.bind (run row9409Orientation.signs 9 0x403143802140431040314310403143804310))).map Grid.toRows)
private def box9409_15_gram2_run0 : Option (Grid 12) := box9409_15_gram2_run0Rows.map Grid.ofRows
private theorem box9409_15_gram2_run0_eq : (box9409_15_gram1_left.bind (run row9409Orientation.signs 9 0x403143802140431040314310403143804310)) = box9409_15_gram2_run0 := by decide +kernel

private theorem box9409_15_gram2_run : box9409_15_gram1_left.bind (run row9409Orientation.signs 9 0x403143802140431040314310403143804310) = box9409_15_gram2_run0 :=
  box9409_15_gram2_run0_eq

private def box9409_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram2_run0 0 0 6 9 (-165712614131303) false).map Grid.toRows)
private def box9409_15_gram2_left : Option (Grid 12) := box9409_15_gram2_leftRows.map Grid.ofRows
private theorem box9409_15_gram2_left_eq : splitChild? row9409Orientation.signs box9409_15_gram2_run0 0 0 6 9 (-165712614131303) false = box9409_15_gram2_left := by decide +kernel

private def box9409_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram2_run0 0 0 6 9 (-165712614131303) true).map Grid.toRows)
private def box9409_15_gram2_right : Option (Grid 12) := box9409_15_gram2_rightRows.map Grid.ofRows
private theorem box9409_15_gram2_right_eq : splitChild? row9409Orientation.signs box9409_15_gram2_run0 0 0 6 9 (-165712614131303) true = box9409_15_gram2_right := by decide +kernel

private def box9409_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram2_left.bind (run row9409Orientation.signs 1 0x9062))).map Grid.toRows)
private def box9409_15_gram3_run0 : Option (Grid 12) := box9409_15_gram3_run0Rows.map Grid.ofRows
private theorem box9409_15_gram3_run0_eq : (box9409_15_gram2_left.bind (run row9409Orientation.signs 1 0x9062)) = box9409_15_gram3_run0 := by decide +kernel

private theorem box9409_15_gram3_run : box9409_15_gram2_left.bind (run row9409Orientation.signs 1 0x9062) = box9409_15_gram3_run0 :=
  box9409_15_gram3_run0_eq

def box9409_15_gram3 : Tree 12 := .close 1 0x9062
private theorem box9409_15_gram3_checked : box9409_15_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram3_run (by decide +kernel)

private def box9409_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_15_gram4_run0 : Option (Grid 12) := box9409_15_gram4_run0Rows.map Grid.ofRows
private theorem box9409_15_gram4_run0_eq : (box9409_15_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_15_gram4_run0 := by decide +kernel

private theorem box9409_15_gram4_run : box9409_15_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_15_gram4_run0 :=
  box9409_15_gram4_run0_eq

private def box9409_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram4_run0 0 0 5 6 (60232748829157) false).map Grid.toRows)
private def box9409_15_gram4_left : Option (Grid 12) := box9409_15_gram4_leftRows.map Grid.ofRows
private theorem box9409_15_gram4_left_eq : splitChild? row9409Orientation.signs box9409_15_gram4_run0 0 0 5 6 (60232748829157) false = box9409_15_gram4_left := by decide +kernel

private def box9409_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram4_run0 0 0 5 6 (60232748829157) true).map Grid.toRows)
private def box9409_15_gram4_right : Option (Grid 12) := box9409_15_gram4_rightRows.map Grid.ofRows
private theorem box9409_15_gram4_right_eq : splitChild? row9409Orientation.signs box9409_15_gram4_run0 0 0 5 6 (60232748829157) true = box9409_15_gram4_right := by decide +kernel

private def box9409_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_15_gram5_run0 : Option (Grid 12) := box9409_15_gram5_run0Rows.map Grid.ofRows
private theorem box9409_15_gram5_run0_eq : (box9409_15_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_15_gram5_run0 := by decide +kernel

private theorem box9409_15_gram5_run : box9409_15_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_15_gram5_run0 :=
  box9409_15_gram5_run0_eq

def box9409_15_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_15_gram5_checked : box9409_15_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram5_run (by decide +kernel)

private def box9409_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265))).map Grid.toRows)
private def box9409_15_gram6_run0 : Option (Grid 12) := box9409_15_gram6_run0Rows.map Grid.ofRows
private theorem box9409_15_gram6_run0_eq : (box9409_15_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265)) = box9409_15_gram6_run0 := by decide +kernel

private theorem box9409_15_gram6_run : box9409_15_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265) = box9409_15_gram6_run0 :=
  box9409_15_gram6_run0_eq

private def box9409_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram6_run0 0 0 6 9 (-143719492372235) false).map Grid.toRows)
private def box9409_15_gram6_left : Option (Grid 12) := box9409_15_gram6_leftRows.map Grid.ofRows
private theorem box9409_15_gram6_left_eq : splitChild? row9409Orientation.signs box9409_15_gram6_run0 0 0 6 9 (-143719492372235) false = box9409_15_gram6_left := by decide +kernel

private def box9409_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram6_run0 0 0 6 9 (-143719492372235) true).map Grid.toRows)
private def box9409_15_gram6_right : Option (Grid 12) := box9409_15_gram6_rightRows.map Grid.ofRows
private theorem box9409_15_gram6_right_eq : splitChild? row9409Orientation.signs box9409_15_gram6_run0 0 0 6 9 (-143719492372235) true = box9409_15_gram6_right := by decide +kernel

private def box9409_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram6_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_15_gram7_run0 : Option (Grid 12) := box9409_15_gram7_run0Rows.map Grid.ofRows
private theorem box9409_15_gram7_run0_eq : (box9409_15_gram6_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_15_gram7_run0 := by decide +kernel

private theorem box9409_15_gram7_run : box9409_15_gram6_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_15_gram7_run0 :=
  box9409_15_gram7_run0_eq

def box9409_15_gram7 : Tree 12 := .close 1 0x9065
private theorem box9409_15_gram7_checked : box9409_15_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram7_run (by decide +kernel)

private def box9409_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496))).map Grid.toRows)
private def box9409_15_gram8_run0 : Option (Grid 12) := box9409_15_gram8_run0Rows.map Grid.ofRows
private theorem box9409_15_gram8_run0_eq : (box9409_15_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496)) = box9409_15_gram8_run0 := by decide +kernel

private theorem box9409_15_gram8_run : box9409_15_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496) = box9409_15_gram8_run0 :=
  box9409_15_gram8_run0_eq

private def box9409_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram8_run0 0 0 5 6 (75410937266935) false).map Grid.toRows)
private def box9409_15_gram8_left : Option (Grid 12) := box9409_15_gram8_leftRows.map Grid.ofRows
private theorem box9409_15_gram8_left_eq : splitChild? row9409Orientation.signs box9409_15_gram8_run0 0 0 5 6 (75410937266935) false = box9409_15_gram8_left := by decide +kernel

private def box9409_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram8_run0 0 0 5 6 (75410937266935) true).map Grid.toRows)
private def box9409_15_gram8_right : Option (Grid 12) := box9409_15_gram8_rightRows.map Grid.ofRows
private theorem box9409_15_gram8_right_eq : splitChild? row9409Orientation.signs box9409_15_gram8_run0 0 0 5 6 (75410937266935) true = box9409_15_gram8_right := by decide +kernel

private def box9409_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram8_left.bind (run row9409Orientation.signs 24 0x40929082408290428042823121308120321082a9a975a7659265218465a28172874274b982a982a6a975a765a2659265))).map Grid.toRows)
private def box9409_15_gram9_run0 : Option (Grid 12) := box9409_15_gram9_run0Rows.map Grid.ofRows
private theorem box9409_15_gram9_run0_eq : (box9409_15_gram8_left.bind (run row9409Orientation.signs 24 0x40929082408290428042823121308120321082a9a975a7659265218465a28172874274b982a982a6a975a765a2659265)) = box9409_15_gram9_run0 := by decide +kernel

private theorem box9409_15_gram9_run : box9409_15_gram8_left.bind (run row9409Orientation.signs 24 0x40929082408290428042823121308120321082a9a975a7659265218465a28172874274b982a982a6a975a765a2659265) = box9409_15_gram9_run0 :=
  box9409_15_gram9_run0_eq

def box9409_15_gram9 : Tree 12 := .close 24 0x40929082408290428042823121308120321082a9a975a7659265218465a28172874274b982a982a6a975a765a2659265
private theorem box9409_15_gram9_checked : box9409_15_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram9_run (by decide +kernel)

private def box9409_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram8_right.bind (run row9409Orientation.signs 16 0x824040a8a4b2a0928092a0629042b2a982a982a6b2767695a975a765a2659265))).map Grid.toRows)
private def box9409_15_gram10_run0 : Option (Grid 12) := box9409_15_gram10_run0Rows.map Grid.ofRows
private theorem box9409_15_gram10_run0_eq : (box9409_15_gram8_right.bind (run row9409Orientation.signs 16 0x824040a8a4b2a0928092a0629042b2a982a982a6b2767695a975a765a2659265)) = box9409_15_gram10_run0 := by decide +kernel

private theorem box9409_15_gram10_run : box9409_15_gram8_right.bind (run row9409Orientation.signs 16 0x824040a8a4b2a0928092a0629042b2a982a982a6b2767695a975a765a2659265) = box9409_15_gram10_run0 :=
  box9409_15_gram10_run0_eq

def box9409_15_gram10 : Tree 12 := .close 16 0x824040a8a4b2a0928092a0629042b2a982a982a6b2767695a975a765a2659265
private theorem box9409_15_gram10_checked : box9409_15_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram10_run (by decide +kernel)

def box9409_15_gram8 : Tree 12 := .split 8 0x42a6a4b242a6a4b2b27676b9a4b9b496 5 6 (75410937266935) box9409_15_gram9 box9409_15_gram10
private theorem box9409_15_gram8_checked : box9409_15_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram8_run box9409_15_gram8_left_eq box9409_15_gram8_right_eq box9409_15_gram9_checked box9409_15_gram10_checked

def box9409_15_gram6 : Tree 12 := .split 4 0xa7929765a2659265 6 9 (-143719492372235) box9409_15_gram7 box9409_15_gram8
private theorem box9409_15_gram6_checked : box9409_15_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram6_run box9409_15_gram6_left_eq box9409_15_gram6_right_eq box9409_15_gram7_checked box9409_15_gram8_checked

def box9409_15_gram4 : Tree 12 := .split 1 0x9864 5 6 (60232748829157) box9409_15_gram5 box9409_15_gram6
private theorem box9409_15_gram4_checked : box9409_15_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram4_run box9409_15_gram4_left_eq box9409_15_gram4_right_eq box9409_15_gram5_checked box9409_15_gram6_checked

def box9409_15_gram2 : Tree 12 := .split 9 0x403143802140431040314310403143804310 6 9 (-165712614131303) box9409_15_gram3 box9409_15_gram4
private theorem box9409_15_gram2_checked : box9409_15_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram2_run box9409_15_gram2_left_eq box9409_15_gram2_right_eq box9409_15_gram3_checked box9409_15_gram4_checked

private def box9409_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_15_gram11_run0 : Option (Grid 12) := box9409_15_gram11_run0Rows.map Grid.ofRows
private theorem box9409_15_gram11_run0_eq : (box9409_15_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_15_gram11_run0 := by decide +kernel

private theorem box9409_15_gram11_run : box9409_15_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_15_gram11_run0 :=
  box9409_15_gram11_run0_eq

def box9409_15_gram11 : Tree 12 := .close 1 0x9065
private theorem box9409_15_gram11_checked : box9409_15_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram11_run (by decide +kernel)

def box9409_15_gram1 : Tree 12 := .split 10 0x40314380431040314380431040314380403186a9 5 6 (90589125704713) box9409_15_gram2 box9409_15_gram11
private theorem box9409_15_gram1_checked : box9409_15_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram1_run box9409_15_gram1_left_eq box9409_15_gram1_right_eq box9409_15_gram2_checked box9409_15_gram11_checked

private def box9409_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram0_right.bind (run row9409Orientation.signs 22 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438091644031))).map Grid.toRows)
private def box9409_15_gram12_run0 : Option (Grid 12) := box9409_15_gram12_run0Rows.map Grid.ofRows
private theorem box9409_15_gram12_run0_eq : (box9409_15_gram0_right.bind (run row9409Orientation.signs 22 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438091644031)) = box9409_15_gram12_run0 := by decide +kernel

private theorem box9409_15_gram12_run : box9409_15_gram0_right.bind (run row9409Orientation.signs 22 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438091644031) = box9409_15_gram12_run0 :=
  box9409_15_gram12_run0_eq

private def box9409_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram12_run0 0 0 5 6 (109951710918296) false).map Grid.toRows)
private def box9409_15_gram12_left : Option (Grid 12) := box9409_15_gram12_leftRows.map Grid.ofRows
private theorem box9409_15_gram12_left_eq : splitChild? row9409Orientation.signs box9409_15_gram12_run0 0 0 5 6 (109951710918296) false = box9409_15_gram12_left := by decide +kernel

private def box9409_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram12_run0 0 0 5 6 (109951710918296) true).map Grid.toRows)
private def box9409_15_gram12_right : Option (Grid 12) := box9409_15_gram12_rightRows.map Grid.ofRows
private theorem box9409_15_gram12_right_eq : splitChild? row9409Orientation.signs box9409_15_gram12_run0 0 0 5 6 (109951710918296) true = box9409_15_gram12_right := by decide +kernel

private def box9409_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram12_left.bind (run row9409Orientation.signs 10 0x403143802140431040314310a265403143804310))).map Grid.toRows)
private def box9409_15_gram13_run0 : Option (Grid 12) := box9409_15_gram13_run0Rows.map Grid.ofRows
private theorem box9409_15_gram13_run0_eq : (box9409_15_gram12_left.bind (run row9409Orientation.signs 10 0x403143802140431040314310a265403143804310)) = box9409_15_gram13_run0 := by decide +kernel

private theorem box9409_15_gram13_run : box9409_15_gram12_left.bind (run row9409Orientation.signs 10 0x403143802140431040314310a265403143804310) = box9409_15_gram13_run0 :=
  box9409_15_gram13_run0_eq

private def box9409_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram13_run0 0 0 6 9 (-77740127095029) false).map Grid.toRows)
private def box9409_15_gram13_left : Option (Grid 12) := box9409_15_gram13_leftRows.map Grid.ofRows
private theorem box9409_15_gram13_left_eq : splitChild? row9409Orientation.signs box9409_15_gram13_run0 0 0 6 9 (-77740127095029) false = box9409_15_gram13_left := by decide +kernel

private def box9409_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram13_run0 0 0 6 9 (-77740127095029) true).map Grid.toRows)
private def box9409_15_gram13_right : Option (Grid 12) := box9409_15_gram13_rightRows.map Grid.ofRows
private theorem box9409_15_gram13_right_eq : splitChild? row9409Orientation.signs box9409_15_gram13_run0 0 0 6 9 (-77740127095029) true = box9409_15_gram13_right := by decide +kernel

private theorem box9409_15_gram14_run : box9409_15_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_15_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_15_gram13_left

private def box9409_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram13_left 0 0 5 6 (69914041435949) false).map Grid.toRows)
private def box9409_15_gram14_left : Option (Grid 12) := box9409_15_gram14_leftRows.map Grid.ofRows
private theorem box9409_15_gram14_left_eq : splitChild? row9409Orientation.signs box9409_15_gram13_left 0 0 5 6 (69914041435949) false = box9409_15_gram14_left := by decide +kernel

private def box9409_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram13_left 0 0 5 6 (69914041435949) true).map Grid.toRows)
private def box9409_15_gram14_right : Option (Grid 12) := box9409_15_gram14_rightRows.map Grid.ofRows
private theorem box9409_15_gram14_right_eq : splitChild? row9409Orientation.signs box9409_15_gram13_left 0 0 5 6 (69914041435949) true = box9409_15_gram14_right := by decide +kernel

private def box9409_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9409_15_gram15_run0 : Option (Grid 12) := box9409_15_gram15_run0Rows.map Grid.ofRows
private theorem box9409_15_gram15_run0_eq : (box9409_15_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265)) = box9409_15_gram15_run0 := by decide +kernel

private theorem box9409_15_gram15_run : box9409_15_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265) = box9409_15_gram15_run0 :=
  box9409_15_gram15_run0_eq

def box9409_15_gram15 : Tree 12 := .close 2 0xa652a265
private theorem box9409_15_gram15_checked : box9409_15_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram15_run (by decide +kernel)

private def box9409_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram14_right.bind (run row9409Orientation.signs 1 0x5164))).map Grid.toRows)
private def box9409_15_gram16_run0 : Option (Grid 12) := box9409_15_gram16_run0Rows.map Grid.ofRows
private theorem box9409_15_gram16_run0_eq : (box9409_15_gram14_right.bind (run row9409Orientation.signs 1 0x5164)) = box9409_15_gram16_run0 := by decide +kernel

private theorem box9409_15_gram16_run : box9409_15_gram14_right.bind (run row9409Orientation.signs 1 0x5164) = box9409_15_gram16_run0 :=
  box9409_15_gram16_run0_eq

private def box9409_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram16_run0 0 0 6 9 (-99733248854098) false).map Grid.toRows)
private def box9409_15_gram16_left : Option (Grid 12) := box9409_15_gram16_leftRows.map Grid.ofRows
private theorem box9409_15_gram16_left_eq : splitChild? row9409Orientation.signs box9409_15_gram16_run0 0 0 6 9 (-99733248854098) false = box9409_15_gram16_left := by decide +kernel

private def box9409_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram16_run0 0 0 6 9 (-99733248854098) true).map Grid.toRows)
private def box9409_15_gram16_right : Option (Grid 12) := box9409_15_gram16_rightRows.map Grid.ofRows
private theorem box9409_15_gram16_right_eq : splitChild? row9409Orientation.signs box9409_15_gram16_run0 0 0 6 9 (-99733248854098) true = box9409_15_gram16_right := by decide +kernel

private def box9409_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496))).map Grid.toRows)
private def box9409_15_gram17_run0 : Option (Grid 12) := box9409_15_gram17_run0Rows.map Grid.ofRows
private theorem box9409_15_gram17_run0_eq : (box9409_15_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496)) = box9409_15_gram17_run0 := by decide +kernel

private theorem box9409_15_gram17_run : box9409_15_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496) = box9409_15_gram17_run0 :=
  box9409_15_gram17_run0_eq

private def box9409_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram17_run0 0 0 5 6 (89932876177122) false).map Grid.toRows)
private def box9409_15_gram17_left : Option (Grid 12) := box9409_15_gram17_leftRows.map Grid.ofRows
private theorem box9409_15_gram17_left_eq : splitChild? row9409Orientation.signs box9409_15_gram17_run0 0 0 5 6 (89932876177122) false = box9409_15_gram17_left := by decide +kernel

private def box9409_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram17_run0 0 0 5 6 (89932876177122) true).map Grid.toRows)
private def box9409_15_gram17_right : Option (Grid 12) := box9409_15_gram17_rightRows.map Grid.ofRows
private theorem box9409_15_gram17_right_eq : splitChild? row9409Orientation.signs box9409_15_gram17_run0 0 0 5 6 (89932876177122) true = box9409_15_gram17_right := by decide +kernel

private def box9409_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram17_left.bind (run row9409Orientation.signs 4 0xb27676b99765a265))).map Grid.toRows)
private def box9409_15_gram18_run0 : Option (Grid 12) := box9409_15_gram18_run0Rows.map Grid.ofRows
private theorem box9409_15_gram18_run0_eq : (box9409_15_gram17_left.bind (run row9409Orientation.signs 4 0xb27676b99765a265)) = box9409_15_gram18_run0 := by decide +kernel

private theorem box9409_15_gram18_run : box9409_15_gram17_left.bind (run row9409Orientation.signs 4 0xb27676b99765a265) = box9409_15_gram18_run0 :=
  box9409_15_gram18_run0_eq

private def box9409_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram18_run0 0 0 6 9 (-110729809733632) false).map Grid.toRows)
private def box9409_15_gram18_left : Option (Grid 12) := box9409_15_gram18_leftRows.map Grid.ofRows
private theorem box9409_15_gram18_left_eq : splitChild? row9409Orientation.signs box9409_15_gram18_run0 0 0 6 9 (-110729809733632) false = box9409_15_gram18_left := by decide +kernel

private def box9409_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram18_run0 0 0 6 9 (-110729809733632) true).map Grid.toRows)
private def box9409_15_gram18_right : Option (Grid 12) := box9409_15_gram18_rightRows.map Grid.ofRows
private theorem box9409_15_gram18_right_eq : splitChild? row9409Orientation.signs box9409_15_gram18_run0 0 0 6 9 (-110729809733632) true = box9409_15_gram18_right := by decide +kernel

private def box9409_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram18_left.bind (run row9409Orientation.signs 32 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6a184a1728172874282312130321021a6a184a1b28172a15282a982a642a6a496b276517672a5a975a765b19498648764a4b2a79276b974b986a9b49697659265))).map Grid.toRows)
private def box9409_15_gram19_run0 : Option (Grid 12) := box9409_15_gram19_run0Rows.map Grid.ofRows
private theorem box9409_15_gram19_run0_eq : (box9409_15_gram18_left.bind (run row9409Orientation.signs 32 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6a184a1728172874282312130321021a6a184a1b28172a15282a982a642a6a496b276517672a5a975a765b19498648764a4b2a79276b974b986a9b49697659265)) = box9409_15_gram19_run0 := by decide +kernel

private def box9409_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram19_run0.bind (run row9409Orientation.signs 29 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6))).map Grid.toRows)
private def box9409_15_gram19_run32 : Option (Grid 12) := box9409_15_gram19_run32Rows.map Grid.ofRows
private theorem box9409_15_gram19_run32_eq : (box9409_15_gram19_run0.bind (run row9409Orientation.signs 29 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6)) = box9409_15_gram19_run32 := by decide +kernel

private theorem box9409_15_gram19_run : box9409_15_gram18_left.bind (run row9409Orientation.signs 61 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6a184a1728172874282312130321021a6a184a1b28172a15282a982a642a6a496b276517672a5a975a765b19498648764a4b2a79276b974b986a9b49697659265) = box9409_15_gram19_run32 :=
  run_from_eq row9409Orientation.signs 32 29 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6a184a1728172874282312130321021a6a184a1b28172a15282a982a642a6a496b276517672a5a975a765b19498648764a4b2a79276b974b986a9b49697659265 box9409_15_gram19_run0_eq (box9409_15_gram19_run32_eq)

def box9409_15_gram19 : Tree 12 := .close 61 0x40a8a496a975a782a0628742873260714071823121303210218471837083873281327032823121303210218460848143438282312130321021a6a184a1728172874282312130321021a6a184a1b28172a15282a982a642a6a496b276517672a5a975a765b19498648764a4b2a79276b974b986a9b49697659265
private theorem box9409_15_gram19_checked : box9409_15_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram19_run (by decide +kernel)

private def box9409_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram18_right.bind (run row9409Orientation.signs 8 0xb194b864ba96b496a496819686949164))).map Grid.toRows)
private def box9409_15_gram20_run0 : Option (Grid 12) := box9409_15_gram20_run0Rows.map Grid.ofRows
private theorem box9409_15_gram20_run0_eq : (box9409_15_gram18_right.bind (run row9409Orientation.signs 8 0xb194b864ba96b496a496819686949164)) = box9409_15_gram20_run0 := by decide +kernel

private theorem box9409_15_gram20_run : box9409_15_gram18_right.bind (run row9409Orientation.signs 8 0xb194b864ba96b496a496819686949164) = box9409_15_gram20_run0 :=
  box9409_15_gram20_run0_eq

private def box9409_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram20_run0 0 0 5 6 (79923458806535) false).map Grid.toRows)
private def box9409_15_gram20_left : Option (Grid 12) := box9409_15_gram20_leftRows.map Grid.ofRows
private theorem box9409_15_gram20_left_eq : splitChild? row9409Orientation.signs box9409_15_gram20_run0 0 0 5 6 (79923458806535) false = box9409_15_gram20_left := by decide +kernel

private def box9409_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram20_run0 0 0 5 6 (79923458806535) true).map Grid.toRows)
private def box9409_15_gram20_right : Option (Grid 12) := box9409_15_gram20_rightRows.map Grid.ofRows
private theorem box9409_15_gram20_right_eq : splitChild? row9409Orientation.signs box9409_15_gram20_run0 0 0 5 6 (79923458806535) true = box9409_15_gram20_right := by decide +kernel

private def box9409_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram20_left.bind (run row9409Orientation.signs 32 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172874282412130321081ba21a672a5a184a792a1728172874282ba42a621a6a496b27672a5a184a4b2a1b2a792a15276b974b982a982a65176a7659765a2659265))).map Grid.toRows)
private def box9409_15_gram21_run0 : Option (Grid 12) := box9409_15_gram21_run0Rows.map Grid.ofRows
private theorem box9409_15_gram21_run0_eq : (box9409_15_gram20_left.bind (run row9409Orientation.signs 32 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172874282412130321081ba21a672a5a184a792a1728172874282ba42a621a6a496b27672a5a184a4b2a1b2a792a15276b974b982a982a65176a7659765a2659265)) = box9409_15_gram21_run0 := by decide +kernel

private def box9409_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram21_run0.bind (run row9409Orientation.signs 32 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172))).map Grid.toRows)
private def box9409_15_gram21_run32 : Option (Grid 12) := box9409_15_gram21_run32Rows.map Grid.ofRows
private theorem box9409_15_gram21_run32_eq : (box9409_15_gram21_run0.bind (run row9409Orientation.signs 32 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172)) = box9409_15_gram21_run32 := by decide +kernel

private def box9409_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram21_run32.bind (run row9409Orientation.signs 11 0x40a24082a4804280824040a8a084a062804260714031))).map Grid.toRows)
private def box9409_15_gram21_run64 : Option (Grid 12) := box9409_15_gram21_run64Rows.map Grid.ofRows
private theorem box9409_15_gram21_run64_eq : (box9409_15_gram21_run32.bind (run row9409Orientation.signs 11 0x40a24082a4804280824040a8a084a062804260714031)) = box9409_15_gram21_run64 := by decide +kernel

private theorem box9409_15_gram21_run : box9409_15_gram20_left.bind (run row9409Orientation.signs 75 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172874282412130321081ba21a672a5a184a792a1728172874282ba42a621a6a496b27672a5a184a4b2a1b2a792a15276b974b982a982a65176a7659765a2659265) = box9409_15_gram21_run64 :=
  run_from_eq row9409Orientation.signs 32 43 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172874282412130321081ba21a672a5a184a792a1728172874282ba42a621a6a496b27672a5a184a4b2a1b2a792a15276b974b982a982a65176a7659765a2659265 box9409_15_gram21_run0_eq (run_from_eq row9409Orientation.signs 32 11 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172 box9409_15_gram21_run32_eq (box9409_15_gram21_run64_eq))

def box9409_15_gram21 : Tree 12 := .close 75 0x40a24082a4804280824040a8a084a0628042607140316084718370834382874280428732813270324031438082403210218481434382823140312130321021a6a1848143438282312130321081ba21a6a184a1728172874282412130321081ba21a672a5a184a792a1728172874282ba42a621a6a496b27672a5a184a4b2a1b2a792a15276b974b982a982a65176a7659765a2659265
private theorem box9409_15_gram21_checked : box9409_15_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram21_run (by decide +kernel)

private def box9409_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram20_right.bind (run row9409Orientation.signs 29 0x40828042823140212130321082ba81962184b86481728742824186a982a942a6ba96a496b27672a5a975a765a4b2a79276b974b982a697659265))).map Grid.toRows)
private def box9409_15_gram22_run0 : Option (Grid 12) := box9409_15_gram22_run0Rows.map Grid.ofRows
private theorem box9409_15_gram22_run0_eq : (box9409_15_gram20_right.bind (run row9409Orientation.signs 29 0x40828042823140212130321082ba81962184b86481728742824186a982a942a6ba96a496b27672a5a975a765a4b2a79276b974b982a697659265)) = box9409_15_gram22_run0 := by decide +kernel

private theorem box9409_15_gram22_run : box9409_15_gram20_right.bind (run row9409Orientation.signs 29 0x40828042823140212130321082ba81962184b86481728742824186a982a942a6ba96a496b27672a5a975a765a4b2a79276b974b982a697659265) = box9409_15_gram22_run0 :=
  box9409_15_gram22_run0_eq

def box9409_15_gram22 : Tree 12 := .close 29 0x40828042823140212130321082ba81962184b86481728742824186a982a942a6ba96a496b27672a5a975a765a4b2a79276b974b982a697659265
private theorem box9409_15_gram22_checked : box9409_15_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram22_run (by decide +kernel)

def box9409_15_gram20 : Tree 12 := .split 8 0xb194b864ba96b496a496819686949164 5 6 (79923458806535) box9409_15_gram21 box9409_15_gram22
private theorem box9409_15_gram20_checked : box9409_15_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram20_run box9409_15_gram20_left_eq box9409_15_gram20_right_eq box9409_15_gram21_checked box9409_15_gram22_checked

def box9409_15_gram18 : Tree 12 := .split 4 0xb27676b99765a265 6 9 (-110729809733632) box9409_15_gram19 box9409_15_gram20
private theorem box9409_15_gram18_checked : box9409_15_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram18_run box9409_15_gram18_left_eq box9409_15_gram18_right_eq box9409_15_gram19_checked box9409_15_gram20_checked

private def box9409_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram17_right.bind (run row9409Orientation.signs 32 0x408280428231403143802130321042a621848143a4b24382408282312130321021848172874282312130321042a621a6a184a4b28172874282a9b27672a5a975a7658764a1b2a792a15276b974b982a6b2765176769597657465a26592655164))).map Grid.toRows)
private def box9409_15_gram23_run0 : Option (Grid 12) := box9409_15_gram23_run0Rows.map Grid.ofRows
private theorem box9409_15_gram23_run0_eq : (box9409_15_gram17_right.bind (run row9409Orientation.signs 32 0x408280428231403143802130321042a621848143a4b24382408282312130321021848172874282312130321042a621a6a184a4b28172874282a9b27672a5a975a7658764a1b2a792a15276b974b982a6b2765176769597657465a26592655164)) = box9409_15_gram23_run0 := by decide +kernel

private def box9409_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram23_run0.bind (run row9409Orientation.signs 16 0x408280428231403143802130321042a621848143a4b243824082823121303210))).map Grid.toRows)
private def box9409_15_gram23_run32 : Option (Grid 12) := box9409_15_gram23_run32Rows.map Grid.ofRows
private theorem box9409_15_gram23_run32_eq : (box9409_15_gram23_run0.bind (run row9409Orientation.signs 16 0x408280428231403143802130321042a621848143a4b243824082823121303210)) = box9409_15_gram23_run32 := by decide +kernel

private theorem box9409_15_gram23_run : box9409_15_gram17_right.bind (run row9409Orientation.signs 48 0x408280428231403143802130321042a621848143a4b24382408282312130321021848172874282312130321042a621a6a184a4b28172874282a9b27672a5a975a7658764a1b2a792a15276b974b982a6b2765176769597657465a26592655164) = box9409_15_gram23_run32 :=
  run_from_eq row9409Orientation.signs 32 16 0x408280428231403143802130321042a621848143a4b24382408282312130321021848172874282312130321042a621a6a184a4b28172874282a9b27672a5a975a7658764a1b2a792a15276b974b982a6b2765176769597657465a26592655164 box9409_15_gram23_run0_eq (box9409_15_gram23_run32_eq)

def box9409_15_gram23 : Tree 12 := .close 48 0x408280428231403143802130321042a621848143a4b24382408282312130321021848172874282312130321042a621a6a184a4b28172874282a9b27672a5a975a7658764a1b2a792a15276b974b982a6b2765176769597657465a26592655164
private theorem box9409_15_gram23_checked : box9409_15_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram23_run (by decide +kernel)

def box9409_15_gram17 : Tree 12 := .split 4 0xb19486a9b496a496 5 6 (89932876177122) box9409_15_gram18 box9409_15_gram23
private theorem box9409_15_gram17_checked : box9409_15_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram17_run box9409_15_gram17_left_eq box9409_15_gram17_right_eq box9409_15_gram18_checked box9409_15_gram23_checked

private def box9409_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram16_right.bind (run row9409Orientation.signs 3 0x608486a98694))).map Grid.toRows)
private def box9409_15_gram24_run0 : Option (Grid 12) := box9409_15_gram24_run0Rows.map Grid.ofRows
private theorem box9409_15_gram24_run0_eq : (box9409_15_gram16_right.bind (run row9409Orientation.signs 3 0x608486a98694)) = box9409_15_gram24_run0 := by decide +kernel

private theorem box9409_15_gram24_run : box9409_15_gram16_right.bind (run row9409Orientation.signs 3 0x608486a98694) = box9409_15_gram24_run0 :=
  box9409_15_gram24_run0_eq

private def box9409_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram24_run0 0 0 5 6 (89932876177122) false).map Grid.toRows)
private def box9409_15_gram24_left : Option (Grid 12) := box9409_15_gram24_leftRows.map Grid.ofRows
private theorem box9409_15_gram24_left_eq : splitChild? row9409Orientation.signs box9409_15_gram24_run0 0 0 5 6 (89932876177122) false = box9409_15_gram24_left := by decide +kernel

private def box9409_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram24_run0 0 0 5 6 (89932876177122) true).map Grid.toRows)
private def box9409_15_gram24_right : Option (Grid 12) := box9409_15_gram24_rightRows.map Grid.ofRows
private theorem box9409_15_gram24_right_eq : splitChild? row9409Orientation.signs box9409_15_gram24_run0 0 0 5 6 (89932876177122) true = box9409_15_gram24_right := by decide +kernel

private def box9409_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram24_left.bind (run row9409Orientation.signs 3 0xa06282a6a265))).map Grid.toRows)
private def box9409_15_gram25_run0 : Option (Grid 12) := box9409_15_gram25_run0Rows.map Grid.ofRows
private theorem box9409_15_gram25_run0_eq : (box9409_15_gram24_left.bind (run row9409Orientation.signs 3 0xa06282a6a265)) = box9409_15_gram25_run0 := by decide +kernel

private theorem box9409_15_gram25_run : box9409_15_gram24_left.bind (run row9409Orientation.signs 3 0xa06282a6a265) = box9409_15_gram25_run0 :=
  box9409_15_gram25_run0_eq

private def box9409_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram25_run0 0 0 6 9 (-88736687974564) false).map Grid.toRows)
private def box9409_15_gram25_left : Option (Grid 12) := box9409_15_gram25_leftRows.map Grid.ofRows
private theorem box9409_15_gram25_left_eq : splitChild? row9409Orientation.signs box9409_15_gram25_run0 0 0 6 9 (-88736687974564) false = box9409_15_gram25_left := by decide +kernel

private def box9409_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram25_run0 0 0 6 9 (-88736687974564) true).map Grid.toRows)
private def box9409_15_gram25_right : Option (Grid 12) := box9409_15_gram25_rightRows.map Grid.ofRows
private theorem box9409_15_gram25_right_eq : splitChild? row9409Orientation.signs box9409_15_gram25_run0 0 0 6 9 (-88736687974564) true = box9409_15_gram25_right := by decide +kernel

private def box9409_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram25_left.bind (run row9409Orientation.signs 23 0x4083438240828042823121303210218482312130321082ba42a6a496b2762184b86476b9a4b9ba96b49681969765))).map Grid.toRows)
private def box9409_15_gram26_run0 : Option (Grid 12) := box9409_15_gram26_run0Rows.map Grid.ofRows
private theorem box9409_15_gram26_run0_eq : (box9409_15_gram25_left.bind (run row9409Orientation.signs 23 0x4083438240828042823121303210218482312130321082ba42a6a496b2762184b86476b9a4b9ba96b49681969765)) = box9409_15_gram26_run0 := by decide +kernel

private theorem box9409_15_gram26_run : box9409_15_gram25_left.bind (run row9409Orientation.signs 23 0x4083438240828042823121303210218482312130321082ba42a6a496b2762184b86476b9a4b9ba96b49681969765) = box9409_15_gram26_run0 :=
  box9409_15_gram26_run0_eq

def box9409_15_gram26 : Tree 12 := .close 23 0x4083438240828042823121303210218482312130321082ba42a6a496b2762184b86476b9a4b9ba96b49681969765
private theorem box9409_15_gram26_checked : box9409_15_gram26.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram26_run (by decide +kernel)

private def box9409_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram25_right.bind (run row9409Orientation.signs 8 0x421040a8a4962184a4b9b4968196a965))).map Grid.toRows)
private def box9409_15_gram27_run0 : Option (Grid 12) := box9409_15_gram27_run0Rows.map Grid.ofRows
private theorem box9409_15_gram27_run0_eq : (box9409_15_gram25_right.bind (run row9409Orientation.signs 8 0x421040a8a4962184a4b9b4968196a965)) = box9409_15_gram27_run0 := by decide +kernel

private theorem box9409_15_gram27_run : box9409_15_gram25_right.bind (run row9409Orientation.signs 8 0x421040a8a4962184a4b9b4968196a965) = box9409_15_gram27_run0 :=
  box9409_15_gram27_run0_eq

def box9409_15_gram27 : Tree 12 := .close 8 0x421040a8a4962184a4b9b4968196a965
private theorem box9409_15_gram27_checked : box9409_15_gram27.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram27_run (by decide +kernel)

def box9409_15_gram25 : Tree 12 := .split 3 0xa06282a6a265 6 9 (-88736687974564) box9409_15_gram26 box9409_15_gram27
private theorem box9409_15_gram25_checked : box9409_15_gram25.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram25_run box9409_15_gram25_left_eq box9409_15_gram25_right_eq box9409_15_gram26_checked box9409_15_gram27_checked

private def box9409_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram24_right.bind (run row9409Orientation.signs 3 0xa062a2656052))).map Grid.toRows)
private def box9409_15_gram28_run0 : Option (Grid 12) := box9409_15_gram28_run0Rows.map Grid.ofRows
private theorem box9409_15_gram28_run0_eq : (box9409_15_gram24_right.bind (run row9409Orientation.signs 3 0xa062a2656052)) = box9409_15_gram28_run0 := by decide +kernel

private theorem box9409_15_gram28_run : box9409_15_gram24_right.bind (run row9409Orientation.signs 3 0xa062a2656052) = box9409_15_gram28_run0 :=
  box9409_15_gram28_run0_eq

private def box9409_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram28_run0 0 0 6 9 (-88736687974564) false).map Grid.toRows)
private def box9409_15_gram28_left : Option (Grid 12) := box9409_15_gram28_leftRows.map Grid.ofRows
private theorem box9409_15_gram28_left_eq : splitChild? row9409Orientation.signs box9409_15_gram28_run0 0 0 6 9 (-88736687974564) false = box9409_15_gram28_left := by decide +kernel

private def box9409_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram28_run0 0 0 6 9 (-88736687974564) true).map Grid.toRows)
private def box9409_15_gram28_right : Option (Grid 12) := box9409_15_gram28_rightRows.map Grid.ofRows
private theorem box9409_15_gram28_right_eq : splitChild? row9409Orientation.signs box9409_15_gram28_run0 0 0 6 9 (-88736687974564) true = box9409_15_gram28_right := by decide +kernel

private def box9409_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496))).map Grid.toRows)
private def box9409_15_gram29_run0 : Option (Grid 12) := box9409_15_gram29_run0Rows.map Grid.ofRows
private theorem box9409_15_gram29_run0_eq : (box9409_15_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496)) = box9409_15_gram29_run0 := by decide +kernel

private theorem box9409_15_gram29_run : box9409_15_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496) = box9409_15_gram29_run0 :=
  box9409_15_gram29_run0_eq

def box9409_15_gram29 : Tree 12 := .close 5 0x40a8a496a4b9ba96b496
private theorem box9409_15_gram29_checked : box9409_15_gram29.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram29_run (by decide +kernel)

private def box9409_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496))).map Grid.toRows)
private def box9409_15_gram30_run0 : Option (Grid 12) := box9409_15_gram30_run0Rows.map Grid.ofRows
private theorem box9409_15_gram30_run0_eq : (box9409_15_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496)) = box9409_15_gram30_run0 := by decide +kernel

private theorem box9409_15_gram30_run : box9409_15_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496) = box9409_15_gram30_run0 :=
  box9409_15_gram30_run0_eq

def box9409_15_gram30 : Tree 12 := .close 5 0x40a8a496a4b9ba96b496
private theorem box9409_15_gram30_checked : box9409_15_gram30.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram30_run (by decide +kernel)

def box9409_15_gram28 : Tree 12 := .split 3 0xa062a2656052 6 9 (-88736687974564) box9409_15_gram29 box9409_15_gram30
private theorem box9409_15_gram28_checked : box9409_15_gram28.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram28_run box9409_15_gram28_left_eq box9409_15_gram28_right_eq box9409_15_gram29_checked box9409_15_gram30_checked

def box9409_15_gram24 : Tree 12 := .split 3 0x608486a98694 5 6 (89932876177122) box9409_15_gram25 box9409_15_gram28
private theorem box9409_15_gram24_checked : box9409_15_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram24_run box9409_15_gram24_left_eq box9409_15_gram24_right_eq box9409_15_gram25_checked box9409_15_gram28_checked

def box9409_15_gram16 : Tree 12 := .split 1 0x5164 6 9 (-99733248854098) box9409_15_gram17 box9409_15_gram24
private theorem box9409_15_gram16_checked : box9409_15_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram16_run box9409_15_gram16_left_eq box9409_15_gram16_right_eq box9409_15_gram17_checked box9409_15_gram24_checked

def box9409_15_gram14 : Tree 12 := .split 0 0x0 5 6 (69914041435949) box9409_15_gram15 box9409_15_gram16
private theorem box9409_15_gram14_checked : box9409_15_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram14_run box9409_15_gram14_left_eq box9409_15_gram14_right_eq box9409_15_gram15_checked box9409_15_gram16_checked

private def box9409_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram13_right.bind (run row9409Orientation.signs 26 0x421021a6a1966184408282313210a1b821b882a68196b27696b4b194a1846184b86498647682a4b986a982a6b496819686949164))).map Grid.toRows)
private def box9409_15_gram31_run0 : Option (Grid 12) := box9409_15_gram31_run0Rows.map Grid.ofRows
private theorem box9409_15_gram31_run0_eq : (box9409_15_gram13_right.bind (run row9409Orientation.signs 26 0x421021a6a1966184408282313210a1b821b882a68196b27696b4b194a1846184b86498647682a4b986a982a6b496819686949164)) = box9409_15_gram31_run0 := by decide +kernel

private theorem box9409_15_gram31_run : box9409_15_gram13_right.bind (run row9409Orientation.signs 26 0x421021a6a1966184408282313210a1b821b882a68196b27696b4b194a1846184b86498647682a4b986a982a6b496819686949164) = box9409_15_gram31_run0 :=
  box9409_15_gram31_run0_eq

def box9409_15_gram31 : Tree 12 := .close 26 0x421021a6a1966184408282313210a1b821b882a68196b27696b4b194a1846184b86498647682a4b986a982a6b496819686949164
private theorem box9409_15_gram31_checked : box9409_15_gram31.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram31_run (by decide +kernel)

def box9409_15_gram13 : Tree 12 := .split 10 0x403143802140431040314310a265403143804310 6 9 (-77740127095029) box9409_15_gram14 box9409_15_gram31
private theorem box9409_15_gram13_checked : box9409_15_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box9409_15_gram13_run box9409_15_gram13_left_eq box9409_15_gram13_right_eq box9409_15_gram14_checked box9409_15_gram31_checked

private def box9409_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram12_right.bind (run row9409Orientation.signs 21 0x4031438021405476b276a26565747654403174b95476976565747654437274b99765b465746554626052))).map Grid.toRows)
private def box9409_15_gram32_run0 : Option (Grid 12) := box9409_15_gram32_run0Rows.map Grid.ofRows
private theorem box9409_15_gram32_run0_eq : (box9409_15_gram12_right.bind (run row9409Orientation.signs 21 0x4031438021405476b276a26565747654403174b95476976565747654437274b99765b465746554626052)) = box9409_15_gram32_run0 := by decide +kernel

private theorem box9409_15_gram32_run : box9409_15_gram12_right.bind (run row9409Orientation.signs 21 0x4031438021405476b276a26565747654403174b95476976565747654437274b99765b465746554626052) = box9409_15_gram32_run0 :=
  box9409_15_gram32_run0_eq

private def box9409_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram32_run0 0 0 6 9 (-77740127095029) false).map Grid.toRows)
private def box9409_15_gram32_left : Option (Grid 12) := box9409_15_gram32_leftRows.map Grid.ofRows
private theorem box9409_15_gram32_left_eq : splitChild? row9409Orientation.signs box9409_15_gram32_run0 0 0 6 9 (-77740127095029) false = box9409_15_gram32_left := by decide +kernel

private def box9409_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_15_gram32_run0 0 0 6 9 (-77740127095029) true).map Grid.toRows)
private def box9409_15_gram32_right : Option (Grid 12) := box9409_15_gram32_rightRows.map Grid.ofRows
private theorem box9409_15_gram32_right_eq : splitChild? row9409Orientation.signs box9409_15_gram32_run0 0 0 6 9 (-77740127095029) true = box9409_15_gram32_right := by decide +kernel

private def box9409_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram32_left.bind (run row9409Orientation.signs 28 0x823182402130321082a6427686a5218486547654825481728542854082a982a65476a26592656574876476548254506274b9976560848654))).map Grid.toRows)
private def box9409_15_gram33_run0 : Option (Grid 12) := box9409_15_gram33_run0Rows.map Grid.ofRows
private theorem box9409_15_gram33_run0_eq : (box9409_15_gram32_left.bind (run row9409Orientation.signs 28 0x823182402130321082a6427686a5218486547654825481728542854082a982a65476a26592656574876476548254506274b9976560848654)) = box9409_15_gram33_run0 := by decide +kernel

private theorem box9409_15_gram33_run : box9409_15_gram32_left.bind (run row9409Orientation.signs 28 0x823182402130321082a6427686a5218486547654825481728542854082a982a65476a26592656574876476548254506274b9976560848654) = box9409_15_gram33_run0 :=
  box9409_15_gram33_run0_eq

def box9409_15_gram33 : Tree 12 := .close 28 0x823182402130321082a6427686a5218486547654825481728542854082a982a65476a26592656574876476548254506274b9976560848654
private theorem box9409_15_gram33_checked : box9409_15_gram33.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box9409_15_gram33_run (by decide +kernel)

private def box9409_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_15_gram32_right.bind (run row9409Orientation.signs 21 0x408343824082806282312130321021b882a681968276b19496846084b8649864876486a9b49686949164))).map Grid.toRows)
private def box9409_15_gram34_run0 : Option (Grid 12) := box9409_15_gram34_run0Rows.map Grid.ofRows
private theorem box9409_15_gram34_run0_eq : (box9409_15_gram32_right.bind (run row9409Orientation.signs 21 0x408343824082806282312130321021b882a681968276b19496846084b8649864876486a9b49686949164)) = box9409_15_gram34_run0 := by decide +kernel

private theorem box9409_15_gram34_run : box9409_15_gram32_right.bind (run row9409Orientation.signs 21 0x408343824082806282312130321021b882a681968276b19496846084b8649864876486a9b49686949164) = box9409_15_gram34_run0 :=
  box9409_15_gram34_run0_eq

def box9409_15_gram34 : Tree 12 := .close 21 0x408343824082806282312130321021b882a681968276b19496846084b8649864876486a9b49686949164
private theorem box9409_15_gram34_checked : box9409_15_gram34.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box9409_15_gram34_run (by decide +kernel)

def box9409_15_gram32 : Tree 12 := .split 21 0x4031438021405476b276a26565747654403174b95476976565747654437274b99765b465746554626052 6 9 (-77740127095029) box9409_15_gram33 box9409_15_gram34
private theorem box9409_15_gram32_checked : box9409_15_gram32.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram32_run box9409_15_gram32_left_eq box9409_15_gram32_right_eq box9409_15_gram33_checked box9409_15_gram34_checked

def box9409_15_gram12 : Tree 12 := .split 22 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438091644031 5 6 (109951710918296) box9409_15_gram13 box9409_15_gram32
private theorem box9409_15_gram12_checked : box9409_15_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_15_gram12_run box9409_15_gram12_left_eq box9409_15_gram12_right_eq box9409_15_gram13_checked box9409_15_gram32_checked

def box9409_15_gram0 : Tree 12 := .split 1 0x5042 6 9 (-121726370613166) box9409_15_gram1 box9409_15_gram12
private theorem box9409_15_gram0_checked : box9409_15_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_15_start = true :=
  Tree.checkToFrom_split_eq box9409_15_gram0_run box9409_15_gram0_left_eq box9409_15_gram0_right_eq box9409_15_gram1_checked box9409_15_gram12_checked

def box9409_15 : CoherenceTree 12 := .box box9409_15_gram0

theorem box9409_15_checked : box9409_15.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9409_15_gram0)
    box9409_15_start_eq box9409_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
