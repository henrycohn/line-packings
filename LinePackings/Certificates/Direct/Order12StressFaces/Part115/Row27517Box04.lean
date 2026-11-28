module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27517_4_start : Option (Grid 12) := box27517_4_startRows.map Grid.ofRows
private theorem box27517_4_start_eq : (some (angleStart row27517Pattern row27517Cuts (206004498580110, 206373934487043))) = box27517_4_start := by decide +kernel

private def box27517_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_start.bind (run row27517Orientation.signs 8 0xb397a1b580959185b16598535481b261))).map Grid.toRows)
private def box27517_4_gram0_run0 : Option (Grid 12) := box27517_4_gram0_run0Rows.map Grid.ofRows
private theorem box27517_4_gram0_run0_eq : (box27517_4_start.bind (run row27517Orientation.signs 8 0xb397a1b580959185b16598535481b261)) = box27517_4_gram0_run0 := by decide +kernel

private theorem box27517_4_gram0_run : box27517_4_start.bind (run row27517Orientation.signs 8 0xb397a1b580959185b16598535481b261) = box27517_4_gram0_run0 :=
  box27517_4_gram0_run0_eq

private def box27517_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram0_run0 0 0 4 10 (115294288355272) false).map Grid.toRows)
private def box27517_4_gram0_left : Option (Grid 12) := box27517_4_gram0_leftRows.map Grid.ofRows
private theorem box27517_4_gram0_left_eq : splitChild? row27517Orientation.signs box27517_4_gram0_run0 0 0 4 10 (115294288355272) false = box27517_4_gram0_left := by decide +kernel

private def box27517_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram0_run0 0 0 4 10 (115294288355272) true).map Grid.toRows)
private def box27517_4_gram0_right : Option (Grid 12) := box27517_4_gram0_rightRows.map Grid.ofRows
private theorem box27517_4_gram0_right_eq : splitChild? row27517Orientation.signs box27517_4_gram0_run0 0 0 4 10 (115294288355272) true = box27517_4_gram0_right := by decide +kernel

private def box27517_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram0_left.bind (run row27517Orientation.signs 6 0x5083805150838051508342a7))).map Grid.toRows)
private def box27517_4_gram1_run0 : Option (Grid 12) := box27517_4_gram1_run0Rows.map Grid.ofRows
private theorem box27517_4_gram1_run0_eq : (box27517_4_gram0_left.bind (run row27517Orientation.signs 6 0x5083805150838051508342a7)) = box27517_4_gram1_run0 := by decide +kernel

private theorem box27517_4_gram1_run : box27517_4_gram0_left.bind (run row27517Orientation.signs 6 0x5083805150838051508342a7) = box27517_4_gram1_run0 :=
  box27517_4_gram1_run0_eq

private def box27517_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram1_run0 0 0 4 11 (-99905688017805) false).map Grid.toRows)
private def box27517_4_gram1_left : Option (Grid 12) := box27517_4_gram1_leftRows.map Grid.ofRows
private theorem box27517_4_gram1_left_eq : splitChild? row27517Orientation.signs box27517_4_gram1_run0 0 0 4 11 (-99905688017805) false = box27517_4_gram1_left := by decide +kernel

private def box27517_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram1_run0 0 0 4 11 (-99905688017805) true).map Grid.toRows)
private def box27517_4_gram1_right : Option (Grid 12) := box27517_4_gram1_rightRows.map Grid.ofRows
private theorem box27517_4_gram1_right_eq : splitChild? row27517Orientation.signs box27517_4_gram1_run0 0 0 4 11 (-99905688017805) true = box27517_4_gram1_right := by decide +kernel

private def box27517_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram1_left.bind (run row27517Orientation.signs 16 0x92649681b09486724031b4a5438582a47642543143b942b6a1b5b184b841b041))).map Grid.toRows)
private def box27517_4_gram2_run0 : Option (Grid 12) := box27517_4_gram2_run0Rows.map Grid.ofRows
private theorem box27517_4_gram2_run0_eq : (box27517_4_gram1_left.bind (run row27517Orientation.signs 16 0x92649681b09486724031b4a5438582a47642543143b942b6a1b5b184b841b041)) = box27517_4_gram2_run0 := by decide +kernel

private theorem box27517_4_gram2_run : box27517_4_gram1_left.bind (run row27517Orientation.signs 16 0x92649681b09486724031b4a5438582a47642543143b942b6a1b5b184b841b041) = box27517_4_gram2_run0 :=
  box27517_4_gram2_run0_eq

private def box27517_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram2_run0 0 0 4 10 (69907557819072) false).map Grid.toRows)
private def box27517_4_gram2_left : Option (Grid 12) := box27517_4_gram2_leftRows.map Grid.ofRows
private theorem box27517_4_gram2_left_eq : splitChild? row27517Orientation.signs box27517_4_gram2_run0 0 0 4 10 (69907557819072) false = box27517_4_gram2_left := by decide +kernel

private def box27517_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram2_run0 0 0 4 10 (69907557819072) true).map Grid.toRows)
private def box27517_4_gram2_right : Option (Grid 12) := box27517_4_gram2_rightRows.map Grid.ofRows
private theorem box27517_4_gram2_right_eq : splitChild? row27517Orientation.signs box27517_4_gram2_run0 0 0 4 10 (69907557819072) true = box27517_4_gram2_right := by decide +kernel

private def box27517_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram2_left.bind (run row27517Orientation.signs 9 0x928782a49764926496727642924042a742a6))).map Grid.toRows)
private def box27517_4_gram3_run0 : Option (Grid 12) := box27517_4_gram3_run0Rows.map Grid.ofRows
private theorem box27517_4_gram3_run0_eq : (box27517_4_gram2_left.bind (run row27517Orientation.signs 9 0x928782a49764926496727642924042a742a6)) = box27517_4_gram3_run0 := by decide +kernel

private theorem box27517_4_gram3_run : box27517_4_gram2_left.bind (run row27517Orientation.signs 9 0x928782a49764926496727642924042a742a6) = box27517_4_gram3_run0 :=
  box27517_4_gram3_run0_eq

def box27517_4_gram3 : Tree 12 := .close 9 0x928782a49764926496727642924042a742a6
private theorem box27517_4_gram3_checked : box27517_4_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_4_gram3_run (by decide +kernel)

private def box27517_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram2_right.bind (run row27517Orientation.signs 26 0x431043b940b6b3854385b8a485a4b0a46094b06460a2a6b1b8a1b4a19681a4815481a05191b784a7a1b5b1a5a1b4a0b486a471a4))).map Grid.toRows)
private def box27517_4_gram4_run0 : Option (Grid 12) := box27517_4_gram4_run0Rows.map Grid.ofRows
private theorem box27517_4_gram4_run0_eq : (box27517_4_gram2_right.bind (run row27517Orientation.signs 26 0x431043b940b6b3854385b8a485a4b0a46094b06460a2a6b1b8a1b4a19681a4815481a05191b784a7a1b5b1a5a1b4a0b486a471a4)) = box27517_4_gram4_run0 := by decide +kernel

private theorem box27517_4_gram4_run : box27517_4_gram2_right.bind (run row27517Orientation.signs 26 0x431043b940b6b3854385b8a485a4b0a46094b06460a2a6b1b8a1b4a19681a4815481a05191b784a7a1b5b1a5a1b4a0b486a471a4) = box27517_4_gram4_run0 :=
  box27517_4_gram4_run0_eq

def box27517_4_gram4 : Tree 12 := .close 26 0x431043b940b6b3854385b8a485a4b0a46094b06460a2a6b1b8a1b4a19681a4815481a05191b784a7a1b5b1a5a1b4a0b486a471a4
private theorem box27517_4_gram4_checked : box27517_4_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_4_gram4_run (by decide +kernel)

def box27517_4_gram2 : Tree 12 := .split 16 0x92649681b09486724031b4a5438582a47642543143b942b6a1b5b184b841b041 4 10 (69907557819072) box27517_4_gram3 box27517_4_gram4
private theorem box27517_4_gram2_checked : box27517_4_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_4_gram2_run box27517_4_gram2_left_eq box27517_4_gram2_right_eq box27517_4_gram3_checked box27517_4_gram4_checked

private def box27517_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4))).map Grid.toRows)
private def box27517_4_gram5_run0 : Option (Grid 12) := box27517_4_gram5_run0Rows.map Grid.ofRows
private theorem box27517_4_gram5_run0_eq : (box27517_4_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4)) = box27517_4_gram5_run0 := by decide +kernel

private theorem box27517_4_gram5_run : box27517_4_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4) = box27517_4_gram5_run0 :=
  box27517_4_gram5_run0_eq

private def box27517_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram5_run0 0 0 4 10 (69907557819072) false).map Grid.toRows)
private def box27517_4_gram5_left : Option (Grid 12) := box27517_4_gram5_leftRows.map Grid.ofRows
private theorem box27517_4_gram5_left_eq : splitChild? row27517Orientation.signs box27517_4_gram5_run0 0 0 4 10 (69907557819072) false = box27517_4_gram5_left := by decide +kernel

private def box27517_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_4_gram5_run0 0 0 4 10 (69907557819072) true).map Grid.toRows)
private def box27517_4_gram5_right : Option (Grid 12) := box27517_4_gram5_rightRows.map Grid.ofRows
private theorem box27517_4_gram5_right_eq : splitChild? row27517Orientation.signs box27517_4_gram5_run0 0 0 4 10 (69907557819072) true = box27517_4_gram5_right := by decide +kernel

private def box27517_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6))).map Grid.toRows)
private def box27517_4_gram6_run0 : Option (Grid 12) := box27517_4_gram6_run0Rows.map Grid.ofRows
private theorem box27517_4_gram6_run0_eq : (box27517_4_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6)) = box27517_4_gram6_run0 := by decide +kernel

private theorem box27517_4_gram6_run : box27517_4_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6) = box27517_4_gram6_run0 :=
  box27517_4_gram6_run0_eq

def box27517_4_gram6 : Tree 12 := .close 7 0x928782a497649264764242a742a6
private theorem box27517_4_gram6_checked : box27517_4_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_4_gram6_run (by decide +kernel)

private def box27517_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram5_right.bind (run row27517Orientation.signs 22 0x6094906460a2a6b1a05150414031612021a6a1b5b1a5439543856194a18491845481549884a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_4_gram7_run0 : Option (Grid 12) := box27517_4_gram7_run0Rows.map Grid.ofRows
private theorem box27517_4_gram7_run0_eq : (box27517_4_gram5_right.bind (run row27517Orientation.signs 22 0x6094906460a2a6b1a05150414031612021a6a1b5b1a5439543856194a18491845481549884a7a1b5b1a5a184)) = box27517_4_gram7_run0 := by decide +kernel

private theorem box27517_4_gram7_run : box27517_4_gram5_right.bind (run row27517Orientation.signs 22 0x6094906460a2a6b1a05150414031612021a6a1b5b1a5439543856194a18491845481549884a7a1b5b1a5a184) = box27517_4_gram7_run0 :=
  box27517_4_gram7_run0_eq

def box27517_4_gram7 : Tree 12 := .close 22 0x6094906460a2a6b1a05150414031612021a6a1b5b1a5439543856194a18491845481549884a7a1b5b1a5a184
private theorem box27517_4_gram7_checked : box27517_4_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_4_gram7_run (by decide +kernel)

def box27517_4_gram5 : Tree 12 := .split 5 0xa07270627640609496b4 4 10 (69907557819072) box27517_4_gram6 box27517_4_gram7
private theorem box27517_4_gram5_checked : box27517_4_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_4_gram5_run box27517_4_gram5_left_eq box27517_4_gram5_right_eq box27517_4_gram6_checked box27517_4_gram7_checked

def box27517_4_gram1 : Tree 12 := .split 6 0x5083805150838051508342a7 4 11 (-99905688017805) box27517_4_gram2 box27517_4_gram5
private theorem box27517_4_gram1_checked : box27517_4_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_4_gram1_run box27517_4_gram1_left_eq box27517_4_gram1_right_eq box27517_4_gram2_checked box27517_4_gram5_checked

private def box27517_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_4_gram0_right.bind (run row27517Orientation.signs 21 0xa481a47171a884a781a7a1b5b1a571a4a174a45171a8a1b5b1a5a174a46171a8a1b5b1a5a1b5b1a5a164))).map Grid.toRows)
private def box27517_4_gram8_run0 : Option (Grid 12) := box27517_4_gram8_run0Rows.map Grid.ofRows
private theorem box27517_4_gram8_run0_eq : (box27517_4_gram0_right.bind (run row27517Orientation.signs 21 0xa481a47171a884a781a7a1b5b1a571a4a174a45171a8a1b5b1a5a174a46171a8a1b5b1a5a1b5b1a5a164)) = box27517_4_gram8_run0 := by decide +kernel

private theorem box27517_4_gram8_run : box27517_4_gram0_right.bind (run row27517Orientation.signs 21 0xa481a47171a884a781a7a1b5b1a571a4a174a45171a8a1b5b1a5a174a46171a8a1b5b1a5a1b5b1a5a164) = box27517_4_gram8_run0 :=
  box27517_4_gram8_run0_eq

def box27517_4_gram8 : Tree 12 := .close 21 0xa481a47171a884a781a7a1b5b1a571a4a174a45171a8a1b5b1a5a174a46171a8a1b5b1a5a1b5b1a5a164
private theorem box27517_4_gram8_checked : box27517_4_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27517_4_gram8_run (by decide +kernel)

def box27517_4_gram0 : Tree 12 := .split 8 0xb397a1b580959185b16598535481b261 4 10 (115294288355272) box27517_4_gram1 box27517_4_gram8
private theorem box27517_4_gram0_checked : box27517_4_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_4_start = true :=
  Tree.checkToFrom_split_eq box27517_4_gram0_run box27517_4_gram0_left_eq box27517_4_gram0_right_eq box27517_4_gram1_checked box27517_4_gram8_checked

def box27517_4 : CoherenceTree 12 := .box box27517_4_gram0

theorem box27517_4_checked : box27517_4.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27517_4_gram0)
    box27517_4_start_eq box27517_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
