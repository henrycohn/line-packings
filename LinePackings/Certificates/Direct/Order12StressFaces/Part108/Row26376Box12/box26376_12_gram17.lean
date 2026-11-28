module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

/-! # Gram checks for row 26376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram16_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_12_gram17_run0 : Option (Grid 12) := box26376_12_gram17_run0Rows.map Grid.ofRows
private theorem box26376_12_gram17_run0_eq : (box26376_12_gram16_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_12_gram17_run0 := by decide +kernel

private theorem box26376_12_gram17_run : box26376_12_gram16_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_12_gram17_run0 :=
  box26376_12_gram17_run0_eq

private def box26376_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram17_run0 0 0 1 11 (112500011009752) false).map Grid.toRows)
private def box26376_12_gram17_left : Option (Grid 12) := box26376_12_gram17_leftRows.map Grid.ofRows
private theorem box26376_12_gram17_left_eq : splitChild? row26376Orientation.signs box26376_12_gram17_run0 0 0 1 11 (112500011009752) false = box26376_12_gram17_left := by decide +kernel

private def box26376_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram17_run0 0 0 1 11 (112500011009752) true).map Grid.toRows)
private def box26376_12_gram17_right : Option (Grid 12) := box26376_12_gram17_rightRows.map Grid.ofRows
private theorem box26376_12_gram17_right_eq : splitChild? row26376Orientation.signs box26376_12_gram17_run0 0 0 1 11 (112500011009752) true = box26376_12_gram17_right := by decide +kernel

private def box26376_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram17_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5))).map Grid.toRows)
private def box26376_12_gram18_run0 : Option (Grid 12) := box26376_12_gram18_run0Rows.map Grid.ofRows
private theorem box26376_12_gram18_run0_eq : (box26376_12_gram17_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5)) = box26376_12_gram18_run0 := by decide +kernel

private theorem box26376_12_gram18_run : box26376_12_gram17_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5) = box26376_12_gram18_run0 :=
  box26376_12_gram18_run0_eq

private def box26376_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram18_run0 0 0 3 11 (-84774742793995) false).map Grid.toRows)
private def box26376_12_gram18_left : Option (Grid 12) := box26376_12_gram18_leftRows.map Grid.ofRows
private theorem box26376_12_gram18_left_eq : splitChild? row26376Orientation.signs box26376_12_gram18_run0 0 0 3 11 (-84774742793995) false = box26376_12_gram18_left := by decide +kernel

private def box26376_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram18_run0 0 0 3 11 (-84774742793995) true).map Grid.toRows)
private def box26376_12_gram18_right : Option (Grid 12) := box26376_12_gram18_rightRows.map Grid.ofRows
private theorem box26376_12_gram18_right_eq : splitChild? row26376Orientation.signs box26376_12_gram18_run0 0 0 3 11 (-84774742793995) true = box26376_12_gram18_right := by decide +kernel

private def box26376_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram18_left.bind (run row26376Orientation.signs 9 0xba95a9b3b9a3ba83a3b8a395a9b3ba83ba53))).map Grid.toRows)
private def box26376_12_gram19_run0 : Option (Grid 12) := box26376_12_gram19_run0Rows.map Grid.ofRows
private theorem box26376_12_gram19_run0_eq : (box26376_12_gram18_left.bind (run row26376Orientation.signs 9 0xba95a9b3b9a3ba83a3b8a395a9b3ba83ba53)) = box26376_12_gram19_run0 := by decide +kernel

private theorem box26376_12_gram19_run : box26376_12_gram18_left.bind (run row26376Orientation.signs 9 0xba95a9b3b9a3ba83a3b8a395a9b3ba83ba53) = box26376_12_gram19_run0 :=
  box26376_12_gram19_run0_eq

def box26376_12_gram19 : Tree 12 := .close 9 0xba95a9b3b9a3ba83a3b8a395a9b3ba83ba53
private theorem box26376_12_gram19_checked : box26376_12_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram19_run (by decide +kernel)

private def box26376_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram18_right.bind (run row26376Orientation.signs 18 0xa3b8b9a5a9b3ba83ba53a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3))).map Grid.toRows)
private def box26376_12_gram20_run0 : Option (Grid 12) := box26376_12_gram20_run0Rows.map Grid.ofRows
private theorem box26376_12_gram20_run0_eq : (box26376_12_gram18_right.bind (run row26376Orientation.signs 18 0xa3b8b9a5a9b3ba83ba53a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3)) = box26376_12_gram20_run0 := by decide +kernel

private theorem box26376_12_gram20_run : box26376_12_gram18_right.bind (run row26376Orientation.signs 18 0xa3b8b9a5a9b3ba83ba53a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3) = box26376_12_gram20_run0 :=
  box26376_12_gram20_run0_eq

private def box26376_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram20_run0 0 0 1 11 (99801937108143) false).map Grid.toRows)
private def box26376_12_gram20_left : Option (Grid 12) := box26376_12_gram20_leftRows.map Grid.ofRows
private theorem box26376_12_gram20_left_eq : splitChild? row26376Orientation.signs box26376_12_gram20_run0 0 0 1 11 (99801937108143) false = box26376_12_gram20_left := by decide +kernel

private def box26376_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram20_run0 0 0 1 11 (99801937108143) true).map Grid.toRows)
private def box26376_12_gram20_right : Option (Grid 12) := box26376_12_gram20_rightRows.map Grid.ofRows
private theorem box26376_12_gram20_right_eq : splitChild? row26376Orientation.signs box26376_12_gram20_run0 0 0 1 11 (99801937108143) true = box26376_12_gram20_right := by decide +kernel

private def box26376_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram20_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8ba83ba53a953a39553b1))).map Grid.toRows)
private def box26376_12_gram21_run0 : Option (Grid 12) := box26376_12_gram21_run0Rows.map Grid.ofRows
private theorem box26376_12_gram21_run0_eq : (box26376_12_gram20_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8ba83ba53a953a39553b1)) = box26376_12_gram21_run0 := by decide +kernel

private theorem box26376_12_gram21_run : box26376_12_gram20_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8ba83ba53a953a39553b1) = box26376_12_gram21_run0 :=
  box26376_12_gram21_run0_eq

def box26376_12_gram21 : Tree 12 := .close 7 0xb3a9a3b8ba83ba53a953a39553b1
private theorem box26376_12_gram21_checked : box26376_12_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram21_run (by decide +kernel)

private def box26376_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram20_right.bind (run row26376Orientation.signs 32 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3ba93ba83904193baa3b8b9a591a5a395a9b3ba83ba5393baa1b5b9a598a5a395a9b385b3ba8385ba93ba91baa3b8b9a5a9b3ba83ba53a39585b153b1b431b031))).map Grid.toRows)
private def box26376_12_gram22_run0 : Option (Grid 12) := box26376_12_gram22_run0Rows.map Grid.ofRows
private theorem box26376_12_gram22_run0_eq : (box26376_12_gram20_right.bind (run row26376Orientation.signs 32 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3ba93ba83904193baa3b8b9a591a5a395a9b3ba83ba5393baa1b5b9a598a5a395a9b385b3ba8385ba93ba91baa3b8b9a5a9b3ba83ba53a39585b153b1b431b031)) = box26376_12_gram22_run0 := by decide +kernel

private def box26376_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram22_run0.bind (run row26376Orientation.signs 29 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3))).map Grid.toRows)
private def box26376_12_gram22_run32 : Option (Grid 12) := box26376_12_gram22_run32Rows.map Grid.ofRows
private theorem box26376_12_gram22_run32_eq : (box26376_12_gram22_run0.bind (run row26376Orientation.signs 29 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3)) = box26376_12_gram22_run32 := by decide +kernel

private theorem box26376_12_gram22_run : box26376_12_gram20_right.bind (run row26376Orientation.signs 61 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3ba93ba83904193baa3b8b9a591a5a395a9b3ba83ba5393baa1b5b9a598a5a395a9b385b3ba8385ba93ba91baa3b8b9a5a9b3ba83ba53a39585b153b1b431b031) = box26376_12_gram22_run32 :=
  run_from_eq row26376Orientation.signs 32 29 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3ba93ba83904193baa3b8b9a591a5a395a9b3ba83ba5393baa1b5b9a598a5a395a9b385b3ba8385ba93ba91baa3b8b9a5a9b3ba83ba53a39585b153b1b431b031 box26376_12_gram22_run0_eq (box26376_12_gram22_run32_eq)

def box26376_12_gram22 : Tree 12 := .close 61 0xb9a4ba94a9b3a4b3b9a3ba93b493ba83a95353b1b43193baa4b9b3a9a9b8a3b8b9a5a395a9b398b3a4b3ba93ba83b49093baa3b8b9a5a395a9b3ba93ba83904193baa3b8b9a591a5a395a9b3ba83ba5393baa1b5b9a598a5a395a9b385b3ba8385ba93ba91baa3b8b9a5a9b3ba83ba53a39585b153b1b431b031
private theorem box26376_12_gram22_checked : box26376_12_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram22_run (by decide +kernel)

def box26376_12_gram20 : Tree 12 := .split 18 0xa3b8b9a5a9b3ba83ba53a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3 1 11 (99801937108143) box26376_12_gram21 box26376_12_gram22
private theorem box26376_12_gram20_checked : box26376_12_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram20_run box26376_12_gram20_left_eq box26376_12_gram20_right_eq box26376_12_gram21_checked box26376_12_gram22_checked

def box26376_12_gram18 : Tree 12 := .split 3 0xa395a9b191b5 3 11 (-84774742793995) box26376_12_gram19 box26376_12_gram20
private theorem box26376_12_gram18_checked : box26376_12_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram18_run box26376_12_gram18_left_eq box26376_12_gram18_right_eq box26376_12_gram19_checked box26376_12_gram20_checked

private def box26376_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram17_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8a39593b4ba93ba83a953b43193baa3b8b3a8b9a5ba83ba53a953b3a8a39553415410a9b3ba8350b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041))).map Grid.toRows)
private def box26376_12_gram23_run0 : Option (Grid 12) := box26376_12_gram23_run0Rows.map Grid.ofRows
private theorem box26376_12_gram23_run0_eq : (box26376_12_gram17_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8a39593b4ba93ba83a953b43193baa3b8b3a8b9a5ba83ba53a953b3a8a39553415410a9b3ba8350b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041)) = box26376_12_gram23_run0 := by decide +kernel

private def box26376_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram23_run0.bind (run row26376Orientation.signs 3 0xb3a9a3b8a395))).map Grid.toRows)
private def box26376_12_gram23_run32 : Option (Grid 12) := box26376_12_gram23_run32Rows.map Grid.ofRows
private theorem box26376_12_gram23_run32_eq : (box26376_12_gram23_run0.bind (run row26376Orientation.signs 3 0xb3a9a3b8a395)) = box26376_12_gram23_run32 := by decide +kernel

private theorem box26376_12_gram23_run : box26376_12_gram17_right.bind (run row26376Orientation.signs 35 0xb3a9a3b8a39593b4ba93ba83a953b43193baa3b8b3a8b9a5ba83ba53a953b3a8a39553415410a9b3ba8350b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041) = box26376_12_gram23_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xb3a9a3b8a39593b4ba93ba83a953b43193baa3b8b3a8b9a5ba83ba53a953b3a8a39553415410a9b3ba8350b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041 box26376_12_gram23_run0_eq (box26376_12_gram23_run32_eq)

def box26376_12_gram23 : Tree 12 := .close 35 0xb3a9a3b8a39593b4ba93ba83a953b43193baa3b8b3a8b9a5ba83ba53a953b3a8a39553415410a9b3ba8350b15041b031a395b165a9b365b15461a3b861b5b16565b1ba81b041
private theorem box26376_12_gram23_checked : box26376_12_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram23_run (by decide +kernel)

def box26376_12_gram17 : Tree 12 := .split 1 0xa3b8 1 11 (112500011009752) box26376_12_gram18 box26376_12_gram23
theorem box26376_12_gram17_checked : box26376_12_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram17_run box26376_12_gram17_left_eq box26376_12_gram17_right_eq box26376_12_gram18_checked box26376_12_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
