module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

/-! # Gram checks for row 26376 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_7_gram9_run0 : Option (Grid 12) := box26376_7_gram9_run0Rows.map Grid.ofRows
private theorem box26376_7_gram9_run0_eq : (box26376_7_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_7_gram9_run0 := by decide +kernel

private theorem box26376_7_gram9_run : box26376_7_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_7_gram9_run0 :=
  box26376_7_gram9_run0_eq

private def box26376_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram9_run0 0 0 1 11 (111806179405191) false).map Grid.toRows)
private def box26376_7_gram9_left : Option (Grid 12) := box26376_7_gram9_leftRows.map Grid.ofRows
private theorem box26376_7_gram9_left_eq : splitChild? row26376Orientation.signs box26376_7_gram9_run0 0 0 1 11 (111806179405191) false = box26376_7_gram9_left := by decide +kernel

private def box26376_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram9_run0 0 0 1 11 (111806179405191) true).map Grid.toRows)
private def box26376_7_gram9_right : Option (Grid 12) := box26376_7_gram9_rightRows.map Grid.ofRows
private theorem box26376_7_gram9_right_eq : splitChild? row26376Orientation.signs box26376_7_gram9_run0 0 0 1 11 (111806179405191) true = box26376_7_gram9_right := by decide +kernel

private def box26376_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram9_left.bind (run row26376Orientation.signs 26 0xb3a8a395ba9393baa3b8b3a8b9a5a9b3ba93ba83a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81))).map Grid.toRows)
private def box26376_7_gram10_run0 : Option (Grid 12) := box26376_7_gram10_run0Rows.map Grid.ofRows
private theorem box26376_7_gram10_run0_eq : (box26376_7_gram9_left.bind (run row26376Orientation.signs 26 0xb3a8a395ba9393baa3b8b3a8b9a5a9b3ba93ba83a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81)) = box26376_7_gram10_run0 := by decide +kernel

private theorem box26376_7_gram10_run : box26376_7_gram9_left.bind (run row26376Orientation.signs 26 0xb3a8a395ba9393baa3b8b3a8b9a5a9b3ba93ba83a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81) = box26376_7_gram10_run0 :=
  box26376_7_gram10_run0_eq

def box26376_7_gram10 : Tree 12 := .close 26 0xb3a8a395ba9393baa3b8b3a8b9a5a9b3ba93ba83a953a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b3ba83ba53a395a9b3ba81
private theorem box26376_7_gram10_checked : box26376_7_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram10_run (by decide +kernel)

private def box26376_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram9_right.bind (run row26376Orientation.signs 28 0xb3a8a39593b4b9a3ba93ba83a953b43193baa3b8b3a8ba93ba83a953a3b8b3a8b9a5b165a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81))).map Grid.toRows)
private def box26376_7_gram11_run0 : Option (Grid 12) := box26376_7_gram11_run0Rows.map Grid.ofRows
private theorem box26376_7_gram11_run0_eq : (box26376_7_gram9_right.bind (run row26376Orientation.signs 28 0xb3a8a39593b4b9a3ba93ba83a953b43193baa3b8b3a8ba93ba83a953a3b8b3a8b9a5b165a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81)) = box26376_7_gram11_run0 := by decide +kernel

private theorem box26376_7_gram11_run : box26376_7_gram9_right.bind (run row26376Orientation.signs 28 0xb3a8a39593b4b9a3ba93ba83a953b43193baa3b8b3a8ba93ba83a953a3b8b3a8b9a5b165a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81) = box26376_7_gram11_run0 :=
  box26376_7_gram11_run0_eq

def box26376_7_gram11 : Tree 12 := .close 28 0xb3a8a39593b4b9a3ba93ba83a953b43193baa3b8b3a8ba93ba83a953a3b8b3a8b9a5b165a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81
private theorem box26376_7_gram11_checked : box26376_7_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram11_run (by decide +kernel)

def box26376_7_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (111806179405191) box26376_7_gram10 box26376_7_gram11
theorem box26376_7_gram9_checked : box26376_7_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram9_run box26376_7_gram9_left_eq box26376_7_gram9_right_eq box26376_7_gram10_checked box26376_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
