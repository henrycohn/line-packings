module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

/-! # Gram checks for row 26376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_13_gram19_run0 : Option (Grid 12) := box26376_13_gram19_run0Rows.map Grid.ofRows
private theorem box26376_13_gram19_run0_eq : (box26376_13_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_13_gram19_run0 := by decide +kernel

private theorem box26376_13_gram19_run : box26376_13_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_13_gram19_run0 :=
  box26376_13_gram19_run0_eq

private def box26376_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram19_run0 0 0 1 11 (112611526412012) false).map Grid.toRows)
private def box26376_13_gram19_left : Option (Grid 12) := box26376_13_gram19_leftRows.map Grid.ofRows
private theorem box26376_13_gram19_left_eq : splitChild? row26376Orientation.signs box26376_13_gram19_run0 0 0 1 11 (112611526412012) false = box26376_13_gram19_left := by decide +kernel

private def box26376_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram19_run0 0 0 1 11 (112611526412012) true).map Grid.toRows)
private def box26376_13_gram19_right : Option (Grid 12) := box26376_13_gram19_rightRows.map Grid.ofRows
private theorem box26376_13_gram19_right_eq : splitChild? row26376Orientation.signs box26376_13_gram19_run0 0 0 1 11 (112611526412012) true = box26376_13_gram19_right := by decide +kernel

private def box26376_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram19_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5))).map Grid.toRows)
private def box26376_13_gram20_run0 : Option (Grid 12) := box26376_13_gram20_run0Rows.map Grid.ofRows
private theorem box26376_13_gram20_run0_eq : (box26376_13_gram19_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5)) = box26376_13_gram20_run0 := by decide +kernel

private theorem box26376_13_gram20_run : box26376_13_gram19_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5) = box26376_13_gram20_run0 :=
  box26376_13_gram20_run0_eq

private def box26376_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram20_run0 0 0 3 11 (-85104198772887) false).map Grid.toRows)
private def box26376_13_gram20_left : Option (Grid 12) := box26376_13_gram20_leftRows.map Grid.ofRows
private theorem box26376_13_gram20_left_eq : splitChild? row26376Orientation.signs box26376_13_gram20_run0 0 0 3 11 (-85104198772887) false = box26376_13_gram20_left := by decide +kernel

private def box26376_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram20_run0 0 0 3 11 (-85104198772887) true).map Grid.toRows)
private def box26376_13_gram20_right : Option (Grid 12) := box26376_13_gram20_rightRows.map Grid.ofRows
private theorem box26376_13_gram20_right_eq : splitChild? row26376Orientation.signs box26376_13_gram20_run0 0 0 3 11 (-85104198772887) true = box26376_13_gram20_right := by decide +kernel

private def box26376_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram20_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8b9a5a9b3ba93ba83a3b8a395a9b3ba83ba53))).map Grid.toRows)
private def box26376_13_gram21_run0 : Option (Grid 12) := box26376_13_gram21_run0Rows.map Grid.ofRows
private theorem box26376_13_gram21_run0_eq : (box26376_13_gram20_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8b9a5a9b3ba93ba83a3b8a395a9b3ba83ba53)) = box26376_13_gram21_run0 := by decide +kernel

private theorem box26376_13_gram21_run : box26376_13_gram20_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8b9a5a9b3ba93ba83a3b8a395a9b3ba83ba53) = box26376_13_gram21_run0 :=
  box26376_13_gram21_run0_eq

def box26376_13_gram21 : Tree 12 := .close 11 0xb3a9a3b8b9a5a9b3ba93ba83a3b8a395a9b3ba83ba53
private theorem box26376_13_gram21_checked : box26376_13_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram21_run (by decide +kernel)

private def box26376_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram20_right.bind (run row26376Orientation.signs 14 0x85baa3b8a9b3ba83ba53a3b8a395a9b3ba53a395a9b3ba83a395a9b3))).map Grid.toRows)
private def box26376_13_gram22_run0 : Option (Grid 12) := box26376_13_gram22_run0Rows.map Grid.ofRows
private theorem box26376_13_gram22_run0_eq : (box26376_13_gram20_right.bind (run row26376Orientation.signs 14 0x85baa3b8a9b3ba83ba53a3b8a395a9b3ba53a395a9b3ba83a395a9b3)) = box26376_13_gram22_run0 := by decide +kernel

private theorem box26376_13_gram22_run : box26376_13_gram20_right.bind (run row26376Orientation.signs 14 0x85baa3b8a9b3ba83ba53a3b8a395a9b3ba53a395a9b3ba83a395a9b3) = box26376_13_gram22_run0 :=
  box26376_13_gram22_run0_eq

private def box26376_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram22_run0 0 0 1 11 (100109964813954) false).map Grid.toRows)
private def box26376_13_gram22_left : Option (Grid 12) := box26376_13_gram22_leftRows.map Grid.ofRows
private theorem box26376_13_gram22_left_eq : splitChild? row26376Orientation.signs box26376_13_gram22_run0 0 0 1 11 (100109964813954) false = box26376_13_gram22_left := by decide +kernel

private def box26376_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram22_run0 0 0 1 11 (100109964813954) true).map Grid.toRows)
private def box26376_13_gram22_right : Option (Grid 12) := box26376_13_gram22_rightRows.map Grid.ofRows
private theorem box26376_13_gram22_right_eq : splitChild? row26376Orientation.signs box26376_13_gram22_run0 0 0 1 11 (100109964813954) true = box26376_13_gram22_right := by decide +kernel

private def box26376_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram22_left.bind (run row26376Orientation.signs 20 0xb3a9a9b8a3b893b8b9a598a5a9b398b3ba83ba5398b185b1984191b598a5a39584b381b353b1b431))).map Grid.toRows)
private def box26376_13_gram23_run0 : Option (Grid 12) := box26376_13_gram23_run0Rows.map Grid.ofRows
private theorem box26376_13_gram23_run0_eq : (box26376_13_gram22_left.bind (run row26376Orientation.signs 20 0xb3a9a9b8a3b893b8b9a598a5a9b398b3ba83ba5398b185b1984191b598a5a39584b381b353b1b431)) = box26376_13_gram23_run0 := by decide +kernel

private theorem box26376_13_gram23_run : box26376_13_gram22_left.bind (run row26376Orientation.signs 20 0xb3a9a9b8a3b893b8b9a598a5a9b398b3ba83ba5398b185b1984191b598a5a39584b381b353b1b431) = box26376_13_gram23_run0 :=
  box26376_13_gram23_run0_eq

def box26376_13_gram23 : Tree 12 := .close 20 0xb3a9a9b8a3b893b8b9a598a5a9b398b3ba83ba5398b185b1984191b598a5a39584b381b353b1b431
private theorem box26376_13_gram23_checked : box26376_13_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram23_run (by decide +kernel)

private def box26376_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram22_right.bind (run row26376Orientation.signs 13 0x904185ba91b5b9a5a9b3ba83ba53984198a5a39584b353b1b431))).map Grid.toRows)
private def box26376_13_gram24_run0 : Option (Grid 12) := box26376_13_gram24_run0Rows.map Grid.ofRows
private theorem box26376_13_gram24_run0_eq : (box26376_13_gram22_right.bind (run row26376Orientation.signs 13 0x904185ba91b5b9a5a9b3ba83ba53984198a5a39584b353b1b431)) = box26376_13_gram24_run0 := by decide +kernel

private theorem box26376_13_gram24_run : box26376_13_gram22_right.bind (run row26376Orientation.signs 13 0x904185ba91b5b9a5a9b3ba83ba53984198a5a39584b353b1b431) = box26376_13_gram24_run0 :=
  box26376_13_gram24_run0_eq

private def box26376_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram24_run0 0 0 3 11 (-75533880994461) false).map Grid.toRows)
private def box26376_13_gram24_left : Option (Grid 12) := box26376_13_gram24_leftRows.map Grid.ofRows
private theorem box26376_13_gram24_left_eq : splitChild? row26376Orientation.signs box26376_13_gram24_run0 0 0 3 11 (-75533880994461) false = box26376_13_gram24_left := by decide +kernel

private def box26376_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram24_run0 0 0 3 11 (-75533880994461) true).map Grid.toRows)
private def box26376_13_gram24_right : Option (Grid 12) := box26376_13_gram24_rightRows.map Grid.ofRows
private theorem box26376_13_gram24_right_eq : splitChild? row26376Orientation.signs box26376_13_gram24_run0 0 0 3 11 (-75533880994461) true = box26376_13_gram24_right := by decide +kernel

private def box26376_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram24_left.bind (run row26376Orientation.signs 7 0xb3a9a9b8a3b8ba9898a598b385b3))).map Grid.toRows)
private def box26376_13_gram25_run0 : Option (Grid 12) := box26376_13_gram25_run0Rows.map Grid.ofRows
private theorem box26376_13_gram25_run0_eq : (box26376_13_gram24_left.bind (run row26376Orientation.signs 7 0xb3a9a9b8a3b8ba9898a598b385b3)) = box26376_13_gram25_run0 := by decide +kernel

private theorem box26376_13_gram25_run : box26376_13_gram24_left.bind (run row26376Orientation.signs 7 0xb3a9a9b8a3b8ba9898a598b385b3) = box26376_13_gram25_run0 :=
  box26376_13_gram25_run0_eq

def box26376_13_gram25 : Tree 12 := .close 7 0xb3a9a9b8a3b8ba9898a598b385b3
private theorem box26376_13_gram25_checked : box26376_13_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram25_run (by decide +kernel)

private def box26376_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram24_right.bind (run row26376Orientation.signs 15 0x80949084809390539043804393b898a598b385b384b353b150b1b431b031))).map Grid.toRows)
private def box26376_13_gram26_run0 : Option (Grid 12) := box26376_13_gram26_run0Rows.map Grid.ofRows
private theorem box26376_13_gram26_run0_eq : (box26376_13_gram24_right.bind (run row26376Orientation.signs 15 0x80949084809390539043804393b898a598b385b384b353b150b1b431b031)) = box26376_13_gram26_run0 := by decide +kernel

private theorem box26376_13_gram26_run : box26376_13_gram24_right.bind (run row26376Orientation.signs 15 0x80949084809390539043804393b898a598b385b384b353b150b1b431b031) = box26376_13_gram26_run0 :=
  box26376_13_gram26_run0_eq

def box26376_13_gram26 : Tree 12 := .close 15 0x80949084809390539043804393b898a598b385b384b353b150b1b431b031
private theorem box26376_13_gram26_checked : box26376_13_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram26_run (by decide +kernel)

def box26376_13_gram24 : Tree 12 := .split 13 0x904185ba91b5b9a5a9b3ba83ba53984198a5a39584b353b1b431 3 11 (-75533880994461) box26376_13_gram25 box26376_13_gram26
private theorem box26376_13_gram24_checked : box26376_13_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram24_run box26376_13_gram24_left_eq box26376_13_gram24_right_eq box26376_13_gram25_checked box26376_13_gram26_checked

def box26376_13_gram22 : Tree 12 := .split 14 0x85baa3b8a9b3ba83ba53a3b8a395a9b3ba53a395a9b3ba83a395a9b3 1 11 (100109964813954) box26376_13_gram23 box26376_13_gram24
private theorem box26376_13_gram22_checked : box26376_13_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram22_run box26376_13_gram22_left_eq box26376_13_gram22_right_eq box26376_13_gram23_checked box26376_13_gram24_checked

def box26376_13_gram20 : Tree 12 := .split 3 0xa395a9b191b5 3 11 (-85104198772887) box26376_13_gram21 box26376_13_gram22
private theorem box26376_13_gram20_checked : box26376_13_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram20_run box26376_13_gram20_left_eq box26376_13_gram20_right_eq box26376_13_gram21_checked box26376_13_gram22_checked

private def box26376_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram19_right.bind (run row26376Orientation.signs 32 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b153415410b3a8a395b165a9b3ba8365b150b153415041b0315410a395b165a9b365b150b1546150616041b031a3b861b5b16565b1ba81b041))).map Grid.toRows)
private def box26376_13_gram27_run0 : Option (Grid 12) := box26376_13_gram27_run0Rows.map Grid.ofRows
private theorem box26376_13_gram27_run0_eq : (box26376_13_gram19_right.bind (run row26376Orientation.signs 32 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b153415410b3a8a395b165a9b3ba8365b150b153415041b0315410a395b165a9b365b150b1546150616041b031a3b861b5b16565b1ba81b041)) = box26376_13_gram27_run0 := by decide +kernel

private def box26376_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram27_run0.bind (run row26376Orientation.signs 26 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83))).map Grid.toRows)
private def box26376_13_gram27_run32 : Option (Grid 12) := box26376_13_gram27_run32Rows.map Grid.ofRows
private theorem box26376_13_gram27_run32_eq : (box26376_13_gram27_run0.bind (run row26376Orientation.signs 26 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83)) = box26376_13_gram27_run32 := by decide +kernel

private theorem box26376_13_gram27_run : box26376_13_gram19_right.bind (run row26376Orientation.signs 58 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b153415410b3a8a395b165a9b3ba8365b150b153415041b0315410a395b165a9b365b150b1546150616041b031a3b861b5b16565b1ba81b041) = box26376_13_gram27_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b153415410b3a8a395b165a9b3ba8365b150b153415041b0315410a395b165a9b365b150b1546150616041b031a3b861b5b16565b1ba81b041 box26376_13_gram27_run0_eq (box26376_13_gram27_run32_eq)

def box26376_13_gram27 : Tree 12 := .close 58 0xba93ba83a953b943b43193bab3a9a3b8b3a8b9a5a395b16593b4ba83ba53a95365b15341b4315410a3b8b3a8b9a5a395b165ba83ba53a95365b150b153415410b3a8a395b165a9b3ba8365b150b153415041b0315410a395b165a9b365b150b1546150616041b031a3b861b5b16565b1ba81b041
private theorem box26376_13_gram27_checked : box26376_13_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram27_run (by decide +kernel)

def box26376_13_gram19 : Tree 12 := .split 1 0xa3b8 1 11 (112611526412012) box26376_13_gram20 box26376_13_gram27
theorem box26376_13_gram19_checked : box26376_13_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram19_run box26376_13_gram19_left_eq box26376_13_gram19_right_eq box26376_13_gram20_checked box26376_13_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
