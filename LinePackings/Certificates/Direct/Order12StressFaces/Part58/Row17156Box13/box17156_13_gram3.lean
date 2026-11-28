module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_13_gram3_run0 : Option (Grid 12) := box17156_13_gram3_run0Rows.map Grid.ofRows
private theorem box17156_13_gram3_run0_eq : (box17156_13_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_13_gram3_run0 := by decide +kernel

private theorem box17156_13_gram3_run : box17156_13_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_13_gram3_run0 :=
  box17156_13_gram3_run0_eq

private def box17156_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram3_run0 0 0 1 6 (-186800457873885) false).map Grid.toRows)
private def box17156_13_gram3_left : Option (Grid 12) := box17156_13_gram3_leftRows.map Grid.ofRows
private theorem box17156_13_gram3_left_eq : splitChild? row17156Orientation.signs box17156_13_gram3_run0 0 0 1 6 (-186800457873885) false = box17156_13_gram3_left := by decide +kernel

private def box17156_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram3_run0 0 0 1 6 (-186800457873885) true).map Grid.toRows)
private def box17156_13_gram3_right : Option (Grid 12) := box17156_13_gram3_rightRows.map Grid.ofRows
private theorem box17156_13_gram3_right_eq : splitChild? row17156Orientation.signs box17156_13_gram3_run0 0 0 1 6 (-186800457873885) true = box17156_13_gram3_right := by decide +kernel

private def box17156_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram3_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_13_gram4_run0 : Option (Grid 12) := box17156_13_gram4_run0Rows.map Grid.ofRows
private theorem box17156_13_gram4_run0_eq : (box17156_13_gram3_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_13_gram4_run0 := by decide +kernel

private theorem box17156_13_gram4_run : box17156_13_gram3_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_13_gram4_run0 :=
  box17156_13_gram4_run0_eq

def box17156_13_gram4 : Tree 12 := .close 1 0x6210
private theorem box17156_13_gram4_checked : box17156_13_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram4_run (by decide +kernel)

private theorem box17156_13_gram5_run : box17156_13_gram3_right.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram3_right :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram3_right

private def box17156_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram3_right 0 0 1 2 (43046600490737) false).map Grid.toRows)
private def box17156_13_gram5_left : Option (Grid 12) := box17156_13_gram5_leftRows.map Grid.ofRows
private theorem box17156_13_gram5_left_eq : splitChild? row17156Orientation.signs box17156_13_gram3_right 0 0 1 2 (43046600490737) false = box17156_13_gram5_left := by decide +kernel

private def box17156_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram3_right 0 0 1 2 (43046600490737) true).map Grid.toRows)
private def box17156_13_gram5_right : Option (Grid 12) := box17156_13_gram5_rightRows.map Grid.ofRows
private theorem box17156_13_gram5_right_eq : splitChild? row17156Orientation.signs box17156_13_gram3_right 0 0 1 2 (43046600490737) true = box17156_13_gram5_right := by decide +kernel

private def box17156_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram5_left.bind (run row17156Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17156_13_gram6_run0 : Option (Grid 12) := box17156_13_gram6_run0Rows.map Grid.ofRows
private theorem box17156_13_gram6_run0_eq : (box17156_13_gram5_left.bind (run row17156Orientation.signs 1 0x3210)) = box17156_13_gram6_run0 := by decide +kernel

private theorem box17156_13_gram6_run : box17156_13_gram5_left.bind (run row17156Orientation.signs 1 0x3210) = box17156_13_gram6_run0 :=
  box17156_13_gram6_run0_eq

private def box17156_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram6_run0 0 0 1 6 (-175720693893041) false).map Grid.toRows)
private def box17156_13_gram6_left : Option (Grid 12) := box17156_13_gram6_leftRows.map Grid.ofRows
private theorem box17156_13_gram6_left_eq : splitChild? row17156Orientation.signs box17156_13_gram6_run0 0 0 1 6 (-175720693893041) false = box17156_13_gram6_left := by decide +kernel

private def box17156_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram6_run0 0 0 1 6 (-175720693893041) true).map Grid.toRows)
private def box17156_13_gram6_right : Option (Grid 12) := box17156_13_gram6_rightRows.map Grid.ofRows
private theorem box17156_13_gram6_right_eq : splitChild? row17156Orientation.signs box17156_13_gram6_run0 0 0 1 6 (-175720693893041) true = box17156_13_gram6_right := by decide +kernel

private def box17156_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram6_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_13_gram7_run0 : Option (Grid 12) := box17156_13_gram7_run0Rows.map Grid.ofRows
private theorem box17156_13_gram7_run0_eq : (box17156_13_gram6_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_13_gram7_run0 := by decide +kernel

private theorem box17156_13_gram7_run : box17156_13_gram6_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_13_gram7_run0 :=
  box17156_13_gram7_run0_eq

def box17156_13_gram7 : Tree 12 := .close 1 0x6210
private theorem box17156_13_gram7_checked : box17156_13_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram7_run (by decide +kernel)

private def box17156_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram6_right.bind (run row17156Orientation.signs 30 0x82b5b2a482a18571ba2182a7a14287a1a2717164b1937421b3a874a6ba43a672a642a342a2717164b243432151977496a2767162a642514294614261))).map Grid.toRows)
private def box17156_13_gram8_run0 : Option (Grid 12) := box17156_13_gram8_run0Rows.map Grid.ofRows
private theorem box17156_13_gram8_run0_eq : (box17156_13_gram6_right.bind (run row17156Orientation.signs 30 0x82b5b2a482a18571ba2182a7a14287a1a2717164b1937421b3a874a6ba43a672a642a342a2717164b243432151977496a2767162a642514294614261)) = box17156_13_gram8_run0 := by decide +kernel

private theorem box17156_13_gram8_run : box17156_13_gram6_right.bind (run row17156Orientation.signs 30 0x82b5b2a482a18571ba2182a7a14287a1a2717164b1937421b3a874a6ba43a672a642a342a2717164b243432151977496a2767162a642514294614261) = box17156_13_gram8_run0 :=
  box17156_13_gram8_run0_eq

def box17156_13_gram8 : Tree 12 := .close 30 0x82b5b2a482a18571ba2182a7a14287a1a2717164b1937421b3a874a6ba43a672a642a342a2717164b243432151977496a2767162a642514294614261
private theorem box17156_13_gram8_checked : box17156_13_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram8_run (by decide +kernel)

def box17156_13_gram6 : Tree 12 := .split 1 0x3210 1 6 (-175720693893041) box17156_13_gram7 box17156_13_gram8
private theorem box17156_13_gram6_checked : box17156_13_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram6_run box17156_13_gram6_left_eq box17156_13_gram6_right_eq box17156_13_gram7_checked box17156_13_gram8_checked

private def box17156_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram5_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram9_run0 : Option (Grid 12) := box17156_13_gram9_run0Rows.map Grid.ofRows
private theorem box17156_13_gram9_run0_eq : (box17156_13_gram5_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram9_run0 := by decide +kernel

private theorem box17156_13_gram9_run : box17156_13_gram5_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram9_run0 :=
  box17156_13_gram9_run0_eq

def box17156_13_gram9 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram9_checked : box17156_13_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram9_run (by decide +kernel)

def box17156_13_gram5 : Tree 12 := .split 0 0x0 1 2 (43046600490737) box17156_13_gram6 box17156_13_gram9
private theorem box17156_13_gram5_checked : box17156_13_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram5_run box17156_13_gram5_left_eq box17156_13_gram5_right_eq box17156_13_gram6_checked box17156_13_gram9_checked

def box17156_13_gram3 : Tree 12 := .split 1 0x9160 1 6 (-186800457873885) box17156_13_gram4 box17156_13_gram5
theorem box17156_13_gram3_checked : box17156_13_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram3_run box17156_13_gram3_left_eq box17156_13_gram3_right_eq box17156_13_gram4_checked box17156_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
