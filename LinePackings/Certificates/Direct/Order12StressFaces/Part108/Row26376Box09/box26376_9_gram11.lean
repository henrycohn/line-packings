module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

/-! # Gram checks for row 26376 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_9_gram11_run : box26376_9_gram10_left.bind (run row26376Orientation.signs 0 0x0) = box26376_9_gram10_left :=
  run_from_zero row26376Orientation.signs 0 box26376_9_gram10_left

private def box26376_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram10_left 0 0 1 11 (112109633689936) false).map Grid.toRows)
private def box26376_9_gram11_left : Option (Grid 12) := box26376_9_gram11_leftRows.map Grid.ofRows
private theorem box26376_9_gram11_left_eq : splitChild? row26376Orientation.signs box26376_9_gram10_left 0 0 1 11 (112109633689936) false = box26376_9_gram11_left := by decide +kernel

private def box26376_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram10_left 0 0 1 11 (112109633689936) true).map Grid.toRows)
private def box26376_9_gram11_right : Option (Grid 12) := box26376_9_gram11_rightRows.map Grid.ofRows
private theorem box26376_9_gram11_right_eq : splitChild? row26376Orientation.signs box26376_9_gram10_left 0 0 1 11 (112109633689936) true = box26376_9_gram11_right := by decide +kernel

private def box26376_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram11_left.bind (run row26376Orientation.signs 9 0xa3b8ba53a395a9b3ba83a3b8a395a9b1ba81))).map Grid.toRows)
private def box26376_9_gram12_run0 : Option (Grid 12) := box26376_9_gram12_run0Rows.map Grid.ofRows
private theorem box26376_9_gram12_run0_eq : (box26376_9_gram11_left.bind (run row26376Orientation.signs 9 0xa3b8ba53a395a9b3ba83a3b8a395a9b1ba81)) = box26376_9_gram12_run0 := by decide +kernel

private theorem box26376_9_gram12_run : box26376_9_gram11_left.bind (run row26376Orientation.signs 9 0xa3b8ba53a395a9b3ba83a3b8a395a9b1ba81) = box26376_9_gram12_run0 :=
  box26376_9_gram12_run0_eq

private def box26376_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram12_run0 0 0 3 11 (-82204691149923) false).map Grid.toRows)
private def box26376_9_gram12_left : Option (Grid 12) := box26376_9_gram12_leftRows.map Grid.ofRows
private theorem box26376_9_gram12_left_eq : splitChild? row26376Orientation.signs box26376_9_gram12_run0 0 0 3 11 (-82204691149923) false = box26376_9_gram12_left := by decide +kernel

private def box26376_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram12_run0 0 0 3 11 (-82204691149923) true).map Grid.toRows)
private def box26376_9_gram12_right : Option (Grid 12) := box26376_9_gram12_rightRows.map Grid.ofRows
private theorem box26376_9_gram12_right_eq : splitChild? row26376Orientation.signs box26376_9_gram12_run0 0 0 3 11 (-82204691149923) true = box26376_9_gram12_right := by decide +kernel

private def box26376_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram12_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53))).map Grid.toRows)
private def box26376_9_gram13_run0 : Option (Grid 12) := box26376_9_gram13_run0Rows.map Grid.ofRows
private theorem box26376_9_gram13_run0_eq : (box26376_9_gram12_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53)) = box26376_9_gram13_run0 := by decide +kernel

private theorem box26376_9_gram13_run : box26376_9_gram12_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53) = box26376_9_gram13_run0 :=
  box26376_9_gram13_run0_eq

def box26376_9_gram13 : Tree 12 := .close 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53
private theorem box26376_9_gram13_checked : box26376_9_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram13_run (by decide +kernel)

private def box26376_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram12_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93ba8393baa3b8b9a5a9b3ba93ba8393baa3b8a9b3ba83ba53b9a5a395a9b3ba8353b1))).map Grid.toRows)
private def box26376_9_gram14_run0 : Option (Grid 12) := box26376_9_gram14_run0Rows.map Grid.ofRows
private theorem box26376_9_gram14_run0_eq : (box26376_9_gram12_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93ba8393baa3b8b9a5a9b3ba93ba8393baa3b8a9b3ba83ba53b9a5a395a9b3ba8353b1)) = box26376_9_gram14_run0 := by decide +kernel

private theorem box26376_9_gram14_run : box26376_9_gram12_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93ba8393baa3b8b9a5a9b3ba93ba8393baa3b8a9b3ba83ba53b9a5a395a9b3ba8353b1) = box26376_9_gram14_run0 :=
  box26376_9_gram14_run0_eq

def box26376_9_gram14 : Tree 12 := .close 20 0xb3a9a3b8ba93ba8393baa3b8b9a5a9b3ba93ba8393baa3b8a9b3ba83ba53b9a5a395a9b3ba8353b1
private theorem box26376_9_gram14_checked : box26376_9_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram14_run (by decide +kernel)

def box26376_9_gram12 : Tree 12 := .split 9 0xa3b8ba53a395a9b3ba83a3b8a395a9b1ba81 3 11 (-82204691149923) box26376_9_gram13 box26376_9_gram14
private theorem box26376_9_gram12_checked : box26376_9_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram12_run box26376_9_gram12_left_eq box26376_9_gram12_right_eq box26376_9_gram13_checked box26376_9_gram14_checked

private def box26376_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram11_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83a95353415410a3b8b3a8b9a5a9b3ba83ba53a39550b15341b0315410b165a9b3ba8365b150b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041))).map Grid.toRows)
private def box26376_9_gram15_run0 : Option (Grid 12) := box26376_9_gram15_run0Rows.map Grid.ofRows
private theorem box26376_9_gram15_run0_eq : (box26376_9_gram11_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83a95353415410a3b8b3a8b9a5a9b3ba83ba53a39550b15341b0315410b165a9b3ba8365b150b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041)) = box26376_9_gram15_run0 := by decide +kernel

private def box26376_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram15_run0.bind (run row26376Orientation.signs 15 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83))).map Grid.toRows)
private def box26376_9_gram15_run32 : Option (Grid 12) := box26376_9_gram15_run32Rows.map Grid.ofRows
private theorem box26376_9_gram15_run32_eq : (box26376_9_gram15_run0.bind (run row26376Orientation.signs 15 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83)) = box26376_9_gram15_run32 := by decide +kernel

private theorem box26376_9_gram15_run : box26376_9_gram11_right.bind (run row26376Orientation.signs 47 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83a95353415410a3b8b3a8b9a5a9b3ba83ba53a39550b15341b0315410b165a9b3ba8365b150b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041) = box26376_9_gram15_run32 :=
  run_from_eq row26376Orientation.signs 32 15 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83a95353415410a3b8b3a8b9a5a9b3ba83ba53a39550b15341b0315410b165a9b3ba8365b150b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041 box26376_9_gram15_run0_eq (box26376_9_gram15_run32_eq)

def box26376_9_gram15 : Tree 12 := .close 47 0xb3a9a3b8b3a8b9a5a9b3ba93ba83a95393baa3b8b3a8b9a5a395ba93ba83a95353415410a3b8b3a8b9a5a9b3ba83ba53a39550b15341b0315410b165a9b3ba8365b150b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041
private theorem box26376_9_gram15_checked : box26376_9_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram15_run (by decide +kernel)

def box26376_9_gram11 : Tree 12 := .split 0 0x0 1 11 (112109633689936) box26376_9_gram12 box26376_9_gram15
theorem box26376_9_gram11_checked : box26376_9_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram11_run box26376_9_gram11_left_eq box26376_9_gram11_right_eq box26376_9_gram12_checked box26376_9_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
