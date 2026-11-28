module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram14_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_11_gram15_run0 : Option (Grid 12) := box26376_11_gram15_run0Rows.map Grid.ofRows
private theorem box26376_11_gram15_run0_eq : (box26376_11_gram14_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_11_gram15_run0 := by decide +kernel

private theorem box26376_11_gram15_run : box26376_11_gram14_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_11_gram15_run0 :=
  box26376_11_gram15_run0_eq

private def box26376_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram15_run0 0 0 1 11 (112378962269535) false).map Grid.toRows)
private def box26376_11_gram15_left : Option (Grid 12) := box26376_11_gram15_leftRows.map Grid.ofRows
private theorem box26376_11_gram15_left_eq : splitChild? row26376Orientation.signs box26376_11_gram15_run0 0 0 1 11 (112378962269535) false = box26376_11_gram15_left := by decide +kernel

private def box26376_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram15_run0 0 0 1 11 (112378962269535) true).map Grid.toRows)
private def box26376_11_gram15_right : Option (Grid 12) := box26376_11_gram15_rightRows.map Grid.ofRows
private theorem box26376_11_gram15_right_eq : splitChild? row26376Orientation.signs box26376_11_gram15_run0 0 0 1 11 (112378962269535) true = box26376_11_gram15_right := by decide +kernel

private def box26376_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram15_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5))).map Grid.toRows)
private def box26376_11_gram16_run0 : Option (Grid 12) := box26376_11_gram16_run0Rows.map Grid.ofRows
private theorem box26376_11_gram16_run0_eq : (box26376_11_gram15_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5)) = box26376_11_gram16_run0 := by decide +kernel

private theorem box26376_11_gram16_run : box26376_11_gram15_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5) = box26376_11_gram16_run0 :=
  box26376_11_gram16_run0_eq

private def box26376_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram16_run0 0 0 3 11 (-84441986585797) false).map Grid.toRows)
private def box26376_11_gram16_left : Option (Grid 12) := box26376_11_gram16_leftRows.map Grid.ofRows
private theorem box26376_11_gram16_left_eq : splitChild? row26376Orientation.signs box26376_11_gram16_run0 0 0 3 11 (-84441986585797) false = box26376_11_gram16_left := by decide +kernel

private def box26376_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram16_run0 0 0 3 11 (-84441986585797) true).map Grid.toRows)
private def box26376_11_gram16_right : Option (Grid 12) := box26376_11_gram16_rightRows.map Grid.ofRows
private theorem box26376_11_gram16_right_eq : splitChild? row26376Orientation.signs box26376_11_gram16_run0 0 0 3 11 (-84441986585797) true = box26376_11_gram16_right := by decide +kernel

private def box26376_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram16_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53))).map Grid.toRows)
private def box26376_11_gram17_run0 : Option (Grid 12) := box26376_11_gram17_run0Rows.map Grid.ofRows
private theorem box26376_11_gram17_run0_eq : (box26376_11_gram16_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53)) = box26376_11_gram17_run0 := by decide +kernel

private theorem box26376_11_gram17_run : box26376_11_gram16_left.bind (run row26376Orientation.signs 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53) = box26376_11_gram17_run0 :=
  box26376_11_gram17_run0_eq

def box26376_11_gram17 : Tree 12 := .close 8 0xb9a3ba93ba83a3b8a395a9b3ba83ba53
private theorem box26376_11_gram17_checked : box26376_11_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram17_run (by decide +kernel)

private def box26376_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram16_right.bind (run row26376Orientation.signs 8 0xa9b3a3b8ba53a395a9b3ba83a395a9b3))).map Grid.toRows)
private def box26376_11_gram18_run0 : Option (Grid 12) := box26376_11_gram18_run0Rows.map Grid.ofRows
private theorem box26376_11_gram18_run0_eq : (box26376_11_gram16_right.bind (run row26376Orientation.signs 8 0xa9b3a3b8ba53a395a9b3ba83a395a9b3)) = box26376_11_gram18_run0 := by decide +kernel

private theorem box26376_11_gram18_run : box26376_11_gram16_right.bind (run row26376Orientation.signs 8 0xa9b3a3b8ba53a395a9b3ba83a395a9b3) = box26376_11_gram18_run0 :=
  box26376_11_gram18_run0_eq

private def box26376_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram18_run0 0 0 1 11 (99487009378140) false).map Grid.toRows)
private def box26376_11_gram18_left : Option (Grid 12) := box26376_11_gram18_leftRows.map Grid.ofRows
private theorem box26376_11_gram18_left_eq : splitChild? row26376Orientation.signs box26376_11_gram18_run0 0 0 1 11 (99487009378140) false = box26376_11_gram18_left := by decide +kernel

private def box26376_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram18_run0 0 0 1 11 (99487009378140) true).map Grid.toRows)
private def box26376_11_gram18_right : Option (Grid 12) := box26376_11_gram18_rightRows.map Grid.ofRows
private theorem box26376_11_gram18_right_eq : splitChild? row26376Orientation.signs box26376_11_gram18_run0 0 0 1 11 (99487009378140) true = box26376_11_gram18_right := by decide +kernel

private def box26376_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram18_left.bind (run row26376Orientation.signs 8 0xb3a9a3b8b3a8ba83ba53a953a39553b1))).map Grid.toRows)
private def box26376_11_gram19_run0 : Option (Grid 12) := box26376_11_gram19_run0Rows.map Grid.ofRows
private theorem box26376_11_gram19_run0_eq : (box26376_11_gram18_left.bind (run row26376Orientation.signs 8 0xb3a9a3b8b3a8ba83ba53a953a39553b1)) = box26376_11_gram19_run0 := by decide +kernel

private theorem box26376_11_gram19_run : box26376_11_gram18_left.bind (run row26376Orientation.signs 8 0xb3a9a3b8b3a8ba83ba53a953a39553b1) = box26376_11_gram19_run0 :=
  box26376_11_gram19_run0_eq

def box26376_11_gram19 : Tree 12 := .close 8 0xb3a9a3b8b3a8ba83ba53a953a39553b1
private theorem box26376_11_gram19_checked : box26376_11_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram19_run (by decide +kernel)

private def box26376_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram18_right.bind (run row26376Orientation.signs 13 0xb3a9a3b8a9b3ba93ba8393baa3b8b9a5a9b3ba83ba53a39553b1))).map Grid.toRows)
private def box26376_11_gram20_run0 : Option (Grid 12) := box26376_11_gram20_run0Rows.map Grid.ofRows
private theorem box26376_11_gram20_run0_eq : (box26376_11_gram18_right.bind (run row26376Orientation.signs 13 0xb3a9a3b8a9b3ba93ba8393baa3b8b9a5a9b3ba83ba53a39553b1)) = box26376_11_gram20_run0 := by decide +kernel

private theorem box26376_11_gram20_run : box26376_11_gram18_right.bind (run row26376Orientation.signs 13 0xb3a9a3b8a9b3ba93ba8393baa3b8b9a5a9b3ba83ba53a39553b1) = box26376_11_gram20_run0 :=
  box26376_11_gram20_run0_eq

def box26376_11_gram20 : Tree 12 := .close 13 0xb3a9a3b8a9b3ba93ba8393baa3b8b9a5a9b3ba83ba53a39553b1
private theorem box26376_11_gram20_checked : box26376_11_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram20_run (by decide +kernel)

def box26376_11_gram18 : Tree 12 := .split 8 0xa9b3a3b8ba53a395a9b3ba83a395a9b3 1 11 (99487009378140) box26376_11_gram19 box26376_11_gram20
private theorem box26376_11_gram18_checked : box26376_11_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram18_run box26376_11_gram18_left_eq box26376_11_gram18_right_eq box26376_11_gram19_checked box26376_11_gram20_checked

def box26376_11_gram16 : Tree 12 := .split 3 0xa395a9b191b5 3 11 (-84441986585797) box26376_11_gram17 box26376_11_gram18
private theorem box26376_11_gram16_checked : box26376_11_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram16_run box26376_11_gram16_left_eq box26376_11_gram16_right_eq box26376_11_gram17_checked box26376_11_gram18_checked

private def box26376_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram15_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b0315410a3b8b3a8a395b165a9b3ba83ba5365b150b153415041b0315410a395b165a9b3ba8365b150b1546150616041b031a3b861b5a395b165a9b365b1ba81b041))).map Grid.toRows)
private def box26376_11_gram21_run0 : Option (Grid 12) := box26376_11_gram21_run0Rows.map Grid.ofRows
private theorem box26376_11_gram21_run0_eq : (box26376_11_gram15_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b0315410a3b8b3a8a395b165a9b3ba83ba5365b150b153415041b0315410a395b165a9b3ba8365b150b1546150616041b031a3b861b5a395b165a9b365b1ba81b041)) = box26376_11_gram21_run0 := by decide +kernel

private def box26376_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram21_run0.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b031))).map Grid.toRows)
private def box26376_11_gram21_run32 : Option (Grid 12) := box26376_11_gram21_run32Rows.map Grid.ofRows
private theorem box26376_11_gram21_run32_eq : (box26376_11_gram21_run0.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b031)) = box26376_11_gram21_run32 := by decide +kernel

private def box26376_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram21_run32.bind (run row26376Orientation.signs 1 0xb3a9))).map Grid.toRows)
private def box26376_11_gram21_run64 : Option (Grid 12) := box26376_11_gram21_run64Rows.map Grid.ofRows
private theorem box26376_11_gram21_run64_eq : (box26376_11_gram21_run32.bind (run row26376Orientation.signs 1 0xb3a9)) = box26376_11_gram21_run64 := by decide +kernel

private theorem box26376_11_gram21_run : box26376_11_gram15_right.bind (run row26376Orientation.signs 65 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b0315410a3b8b3a8a395b165a9b3ba83ba5365b150b153415041b0315410a395b165a9b3ba8365b150b1546150616041b031a3b861b5a395b165a9b365b1ba81b041) = box26376_11_gram21_run64 :=
  run_from_eq row26376Orientation.signs 32 33 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b0315410a3b8b3a8a395b165a9b3ba83ba5365b150b153415041b0315410a395b165a9b3ba8365b150b1546150616041b031a3b861b5a395b165a9b365b1ba81b041 box26376_11_gram21_run0_eq (run_from_eq row26376Orientation.signs 32 1 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b031 box26376_11_gram21_run32_eq (box26376_11_gram21_run64_eq))

def box26376_11_gram21 : Tree 12 := .close 65 0xb3a9a3b8b3a893b4a9b3ba93ba83a953b43193baa3b8b3a8b9a5a39593b4ba83ba53a9535341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b15341b0315410a3b8b3a8a395b165a9b3ba83ba5365b150b153415041b0315410a395b165a9b3ba8365b150b1546150616041b031a3b861b5a395b165a9b365b1ba81b041
private theorem box26376_11_gram21_checked : box26376_11_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram21_run (by decide +kernel)

def box26376_11_gram15 : Tree 12 := .split 1 0xa3b8 1 11 (112378962269535) box26376_11_gram16 box26376_11_gram21
theorem box26376_11_gram15_checked : box26376_11_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram15_run box26376_11_gram15_left_eq box26376_11_gram15_right_eq box26376_11_gram16_checked box26376_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
