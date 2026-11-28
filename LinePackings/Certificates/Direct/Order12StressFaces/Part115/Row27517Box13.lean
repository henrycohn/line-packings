module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27517_13_start : Option (Grid 12) := box27517_13_startRows.map Grid.ofRows
private theorem box27517_13_start_eq : (some (angleStart row27517Pattern row27517Cuts (209329421742506, 209698857649439))) = box27517_13_start := by decide +kernel

private def box27517_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641))).map Grid.toRows)
private def box27517_13_gram0_run0 : Option (Grid 12) := box27517_13_gram0_run0Rows.map Grid.ofRows
private theorem box27517_13_gram0_run0_eq : (box27517_13_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641)) = box27517_13_gram0_run0 := by decide +kernel

private theorem box27517_13_gram0_run : box27517_13_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641) = box27517_13_gram0_run0 :=
  box27517_13_gram0_run0_eq

private def box27517_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram0_run0 0 0 4 10 (115906242516301) false).map Grid.toRows)
private def box27517_13_gram0_left : Option (Grid 12) := box27517_13_gram0_leftRows.map Grid.ofRows
private theorem box27517_13_gram0_left_eq : splitChild? row27517Orientation.signs box27517_13_gram0_run0 0 0 4 10 (115906242516301) false = box27517_13_gram0_left := by decide +kernel

private def box27517_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram0_run0 0 0 4 10 (115906242516301) true).map Grid.toRows)
private def box27517_13_gram0_right : Option (Grid 12) := box27517_13_gram0_rightRows.map Grid.ofRows
private theorem box27517_13_gram0_right_eq : splitChild? row27517Orientation.signs box27517_13_gram0_run0 0 0 4 10 (115906242516301) true = box27517_13_gram0_right := by decide +kernel

private theorem box27517_13_gram1_run : box27517_13_gram0_left.bind (run row27517Orientation.signs 0 0x0) = box27517_13_gram0_left :=
  run_from_zero row27517Orientation.signs 0 box27517_13_gram0_left

private def box27517_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram0_left 0 0 4 11 (-95246790418778) false).map Grid.toRows)
private def box27517_13_gram1_left : Option (Grid 12) := box27517_13_gram1_leftRows.map Grid.ofRows
private theorem box27517_13_gram1_left_eq : splitChild? row27517Orientation.signs box27517_13_gram0_left 0 0 4 11 (-95246790418778) false = box27517_13_gram1_left := by decide +kernel

private def box27517_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram0_left 0 0 4 11 (-95246790418778) true).map Grid.toRows)
private def box27517_13_gram1_right : Option (Grid 12) := box27517_13_gram1_rightRows.map Grid.ofRows
private theorem box27517_13_gram1_right_eq : splitChild? row27517Orientation.signs box27517_13_gram0_left 0 0 4 11 (-95246790418778) true = box27517_13_gram1_right := by decide +kernel

private def box27517_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram1_left.bind (run row27517Orientation.signs 17 0xa1b5b174713070626094403196b471b4764263b143b1b431543143b942b742b6b184))).map Grid.toRows)
private def box27517_13_gram2_run0 : Option (Grid 12) := box27517_13_gram2_run0Rows.map Grid.ofRows
private theorem box27517_13_gram2_run0_eq : (box27517_13_gram1_left.bind (run row27517Orientation.signs 17 0xa1b5b174713070626094403196b471b4764263b143b1b431543143b942b742b6b184)) = box27517_13_gram2_run0 := by decide +kernel

private theorem box27517_13_gram2_run : box27517_13_gram1_left.bind (run row27517Orientation.signs 17 0xa1b5b174713070626094403196b471b4764263b143b1b431543143b942b742b6b184) = box27517_13_gram2_run0 :=
  box27517_13_gram2_run0_eq

private def box27517_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram2_run0 0 0 4 10 (74830063046596) false).map Grid.toRows)
private def box27517_13_gram2_left : Option (Grid 12) := box27517_13_gram2_leftRows.map Grid.ofRows
private theorem box27517_13_gram2_left_eq : splitChild? row27517Orientation.signs box27517_13_gram2_run0 0 0 4 10 (74830063046596) false = box27517_13_gram2_left := by decide +kernel

private def box27517_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram2_run0 0 0 4 10 (74830063046596) true).map Grid.toRows)
private def box27517_13_gram2_right : Option (Grid 12) := box27517_13_gram2_rightRows.map Grid.ofRows
private theorem box27517_13_gram2_right_eq : splitChild? row27517Orientation.signs box27517_13_gram2_run0 0 0 4 10 (74830063046596) true = box27517_13_gram2_right := by decide +kernel

private def box27517_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram2_left.bind (run row27517Orientation.signs 30 0x42b6b2a12130a1b5b1a5329552a4a27492649253a1b2a4729670321052baa287a1b582a452a4b1742174b26471627062764260219240214054ba42a7))).map Grid.toRows)
private def box27517_13_gram3_run0 : Option (Grid 12) := box27517_13_gram3_run0Rows.map Grid.ofRows
private theorem box27517_13_gram3_run0_eq : (box27517_13_gram2_left.bind (run row27517Orientation.signs 30 0x42b6b2a12130a1b5b1a5329552a4a27492649253a1b2a4729670321052baa287a1b582a452a4b1742174b26471627062764260219240214054ba42a7)) = box27517_13_gram3_run0 := by decide +kernel

private theorem box27517_13_gram3_run : box27517_13_gram2_left.bind (run row27517Orientation.signs 30 0x42b6b2a12130a1b5b1a5329552a4a27492649253a1b2a4729670321052baa287a1b582a452a4b1742174b26471627062764260219240214054ba42a7) = box27517_13_gram3_run0 :=
  box27517_13_gram3_run0_eq

def box27517_13_gram3 : Tree 12 := .close 30 0x42b6b2a12130a1b5b1a5329552a4a27492649253a1b2a4729670321052baa287a1b582a452a4b1742174b26471627062764260219240214054ba42a7
private theorem box27517_13_gram3_checked : box27517_13_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_13_gram3_run (by decide +kernel)

private def box27517_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram2_right.bind (run row27517Orientation.signs 26 0xb1646193637276b1b7a1b4a1321073a821a732a6a1b5b1a596b491b471b461b471a463949143a4b143b1b4a1a341a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_13_gram4_run0 : Option (Grid 12) := box27517_13_gram4_run0Rows.map Grid.ofRows
private theorem box27517_13_gram4_run0_eq : (box27517_13_gram2_right.bind (run row27517Orientation.signs 26 0xb1646193637276b1b7a1b4a1321073a821a732a6a1b5b1a596b491b471b461b471a463949143a4b143b1b4a1a341a1b5b1a5a1b4)) = box27517_13_gram4_run0 := by decide +kernel

private theorem box27517_13_gram4_run : box27517_13_gram2_right.bind (run row27517Orientation.signs 26 0xb1646193637276b1b7a1b4a1321073a821a732a6a1b5b1a596b491b471b461b471a463949143a4b143b1b4a1a341a1b5b1a5a1b4) = box27517_13_gram4_run0 :=
  box27517_13_gram4_run0_eq

def box27517_13_gram4 : Tree 12 := .close 26 0xb1646193637276b1b7a1b4a1321073a821a732a6a1b5b1a596b491b471b461b471a463949143a4b143b1b4a1a341a1b5b1a5a1b4
private theorem box27517_13_gram4_checked : box27517_13_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram4_run (by decide +kernel)

def box27517_13_gram2 : Tree 12 := .split 17 0xa1b5b174713070626094403196b471b4764263b143b1b431543143b942b742b6b184 4 10 (74830063046596) box27517_13_gram3 box27517_13_gram4
private theorem box27517_13_gram2_checked : box27517_13_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram2_run box27517_13_gram2_left_eq box27517_13_gram2_right_eq box27517_13_gram3_checked box27517_13_gram4_checked

private theorem box27517_13_gram5_run : box27517_13_gram1_right.bind (run row27517Orientation.signs 0 0x0) = box27517_13_gram1_right :=
  run_from_zero row27517Orientation.signs 0 box27517_13_gram1_right

private def box27517_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram1_right 0 0 4 10 (74830063046596) false).map Grid.toRows)
private def box27517_13_gram5_left : Option (Grid 12) := box27517_13_gram5_leftRows.map Grid.ofRows
private theorem box27517_13_gram5_left_eq : splitChild? row27517Orientation.signs box27517_13_gram1_right 0 0 4 10 (74830063046596) false = box27517_13_gram5_left := by decide +kernel

private def box27517_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram1_right 0 0 4 10 (74830063046596) true).map Grid.toRows)
private def box27517_13_gram5_right : Option (Grid 12) := box27517_13_gram5_rightRows.map Grid.ofRows
private theorem box27517_13_gram5_right_eq : splitChild? row27517Orientation.signs box27517_13_gram1_right 0 0 4 10 (74830063046596) true = box27517_13_gram5_right := by decide +kernel

private def box27517_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram5_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_13_gram6_run0 : Option (Grid 12) := box27517_13_gram6_run0Rows.map Grid.ofRows
private theorem box27517_13_gram6_run0_eq : (box27517_13_gram5_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_13_gram6_run0 := by decide +kernel

private theorem box27517_13_gram6_run : box27517_13_gram5_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_13_gram6_run0 :=
  box27517_13_gram6_run0_eq

private def box27517_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram6_run0 0 0 4 11 (-62561581186190) false).map Grid.toRows)
private def box27517_13_gram6_left : Option (Grid 12) := box27517_13_gram6_leftRows.map Grid.ofRows
private theorem box27517_13_gram6_left_eq : splitChild? row27517Orientation.signs box27517_13_gram6_run0 0 0 4 11 (-62561581186190) false = box27517_13_gram6_left := by decide +kernel

private def box27517_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram6_run0 0 0 4 11 (-62561581186190) true).map Grid.toRows)
private def box27517_13_gram6_right : Option (Grid 12) := box27517_13_gram6_rightRows.map Grid.ofRows
private theorem box27517_13_gram6_right_eq : splitChild? row27517Orientation.signs box27517_13_gram6_run0 0 0 4 11 (-62561581186190) true = box27517_13_gram6_right := by decide +kernel

private theorem box27517_13_gram7_run : box27517_13_gram6_left.bind (run row27517Orientation.signs 0 0x0) = box27517_13_gram6_left :=
  run_from_zero row27517Orientation.signs 0 box27517_13_gram6_left

private def box27517_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram6_left 0 0 4 10 (54291973311744) false).map Grid.toRows)
private def box27517_13_gram7_left : Option (Grid 12) := box27517_13_gram7_leftRows.map Grid.ofRows
private theorem box27517_13_gram7_left_eq : splitChild? row27517Orientation.signs box27517_13_gram6_left 0 0 4 10 (54291973311744) false = box27517_13_gram7_left := by decide +kernel

private def box27517_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram6_left 0 0 4 10 (54291973311744) true).map Grid.toRows)
private def box27517_13_gram7_right : Option (Grid 12) := box27517_13_gram7_rightRows.map Grid.ofRows
private theorem box27517_13_gram7_right_eq : splitChild? row27517Orientation.signs box27517_13_gram6_left 0 0 4 10 (54291973311744) true = box27517_13_gram7_right := by decide +kernel

private def box27517_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_13_gram8_run0 : Option (Grid 12) := box27517_13_gram8_run0Rows.map Grid.ofRows
private theorem box27517_13_gram8_run0_eq : (box27517_13_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_13_gram8_run0 := by decide +kernel

private theorem box27517_13_gram8_run : box27517_13_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_13_gram8_run0 :=
  box27517_13_gram8_run0_eq

def box27517_13_gram8 : Tree 12 := .close 2 0x42a742a6
private theorem box27517_13_gram8_checked : box27517_13_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27517_13_gram8_run (by decide +kernel)

private def box27517_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram7_right.bind (run row27517Orientation.signs 1 0x84a7))).map Grid.toRows)
private def box27517_13_gram9_run0 : Option (Grid 12) := box27517_13_gram9_run0Rows.map Grid.ofRows
private theorem box27517_13_gram9_run0_eq : (box27517_13_gram7_right.bind (run row27517Orientation.signs 1 0x84a7)) = box27517_13_gram9_run0 := by decide +kernel

private theorem box27517_13_gram9_run : box27517_13_gram7_right.bind (run row27517Orientation.signs 1 0x84a7) = box27517_13_gram9_run0 :=
  box27517_13_gram9_run0_eq

private def box27517_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram9_run0 0 0 4 11 (-78904185802484) false).map Grid.toRows)
private def box27517_13_gram9_left : Option (Grid 12) := box27517_13_gram9_leftRows.map Grid.ofRows
private theorem box27517_13_gram9_left_eq : splitChild? row27517Orientation.signs box27517_13_gram9_run0 0 0 4 11 (-78904185802484) false = box27517_13_gram9_left := by decide +kernel

private def box27517_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram9_run0 0 0 4 11 (-78904185802484) true).map Grid.toRows)
private def box27517_13_gram9_right : Option (Grid 12) := box27517_13_gram9_rightRows.map Grid.ofRows
private theorem box27517_13_gram9_right_eq : splitChild? row27517Orientation.signs box27517_13_gram9_run0 0 0 4 11 (-78904185802484) true = box27517_13_gram9_right := by decide +kernel

private def box27517_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram9_left.bind (run row27517Orientation.signs 3 0x42baa2b4b264))).map Grid.toRows)
private def box27517_13_gram10_run0 : Option (Grid 12) := box27517_13_gram10_run0Rows.map Grid.ofRows
private theorem box27517_13_gram10_run0_eq : (box27517_13_gram9_left.bind (run row27517Orientation.signs 3 0x42baa2b4b264)) = box27517_13_gram10_run0 := by decide +kernel

private theorem box27517_13_gram10_run : box27517_13_gram9_left.bind (run row27517Orientation.signs 3 0x42baa2b4b264) = box27517_13_gram10_run0 :=
  box27517_13_gram10_run0_eq

def box27517_13_gram10 : Tree 12 := .close 3 0x42baa2b4b264
private theorem box27517_13_gram10_checked : box27517_13_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27517_13_gram10_run (by decide +kernel)

private def box27517_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram9_right.bind (run row27517Orientation.signs 11 0x94b6b4868672764242ba42b696b482b4b8a4b2a4b264))).map Grid.toRows)
private def box27517_13_gram11_run0 : Option (Grid 12) := box27517_13_gram11_run0Rows.map Grid.ofRows
private theorem box27517_13_gram11_run0_eq : (box27517_13_gram9_right.bind (run row27517Orientation.signs 11 0x94b6b4868672764242ba42b696b482b4b8a4b2a4b264)) = box27517_13_gram11_run0 := by decide +kernel

private theorem box27517_13_gram11_run : box27517_13_gram9_right.bind (run row27517Orientation.signs 11 0x94b6b4868672764242ba42b696b482b4b8a4b2a4b264) = box27517_13_gram11_run0 :=
  box27517_13_gram11_run0_eq

def box27517_13_gram11 : Tree 12 := .close 11 0x94b6b4868672764242ba42b696b482b4b8a4b2a4b264
private theorem box27517_13_gram11_checked : box27517_13_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram11_run (by decide +kernel)

def box27517_13_gram9 : Tree 12 := .split 1 0x84a7 4 11 (-78904185802484) box27517_13_gram10 box27517_13_gram11
private theorem box27517_13_gram9_checked : box27517_13_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27517_13_gram9_run box27517_13_gram9_left_eq box27517_13_gram9_right_eq box27517_13_gram10_checked box27517_13_gram11_checked

def box27517_13_gram7 : Tree 12 := .split 0 0x0 4 10 (54291973311744) box27517_13_gram8 box27517_13_gram9
private theorem box27517_13_gram7_checked : box27517_13_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram7_run box27517_13_gram7_left_eq box27517_13_gram7_right_eq box27517_13_gram8_checked box27517_13_gram9_checked

private def box27517_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram6_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_13_gram12_run0 : Option (Grid 12) := box27517_13_gram12_run0Rows.map Grid.ofRows
private theorem box27517_13_gram12_run0_eq : (box27517_13_gram6_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_13_gram12_run0 := by decide +kernel

private theorem box27517_13_gram12_run : box27517_13_gram6_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_13_gram12_run0 :=
  box27517_13_gram12_run0_eq

def box27517_13_gram12 : Tree 12 := .close 1 0x96b4
private theorem box27517_13_gram12_checked : box27517_13_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram12_run (by decide +kernel)

def box27517_13_gram6 : Tree 12 := .split 2 0x42a742a6 4 11 (-62561581186190) box27517_13_gram7 box27517_13_gram12
private theorem box27517_13_gram6_checked : box27517_13_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram6_run box27517_13_gram6_left_eq box27517_13_gram6_right_eq box27517_13_gram7_checked box27517_13_gram12_checked

private def box27517_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram5_right.bind (run row27517Orientation.signs 9 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a18484a7))).map Grid.toRows)
private def box27517_13_gram13_run0 : Option (Grid 12) := box27517_13_gram13_run0Rows.map Grid.ofRows
private theorem box27517_13_gram13_run0_eq : (box27517_13_gram5_right.bind (run row27517Orientation.signs 9 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a18484a7)) = box27517_13_gram13_run0 := by decide +kernel

private theorem box27517_13_gram13_run : box27517_13_gram5_right.bind (run row27517Orientation.signs 9 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a18484a7) = box27517_13_gram13_run0 :=
  box27517_13_gram13_run0_eq

private def box27517_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram13_run0 0 0 4 11 (-62561581186190) false).map Grid.toRows)
private def box27517_13_gram13_left : Option (Grid 12) := box27517_13_gram13_leftRows.map Grid.ofRows
private theorem box27517_13_gram13_left_eq : splitChild? row27517Orientation.signs box27517_13_gram13_run0 0 0 4 11 (-62561581186190) false = box27517_13_gram13_left := by decide +kernel

private def box27517_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram13_run0 0 0 4 11 (-62561581186190) true).map Grid.toRows)
private def box27517_13_gram13_right : Option (Grid 12) := box27517_13_gram13_rightRows.map Grid.ofRows
private theorem box27517_13_gram13_right_eq : splitChild? row27517Orientation.signs box27517_13_gram13_run0 0 0 4 11 (-62561581186190) true = box27517_13_gram13_right := by decide +kernel

private def box27517_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram13_left.bind (run row27517Orientation.signs 3 0x869596b491b4))).map Grid.toRows)
private def box27517_13_gram14_run0 : Option (Grid 12) := box27517_13_gram14_run0Rows.map Grid.ofRows
private theorem box27517_13_gram14_run0_eq : (box27517_13_gram13_left.bind (run row27517Orientation.signs 3 0x869596b491b4)) = box27517_13_gram14_run0 := by decide +kernel

private theorem box27517_13_gram14_run : box27517_13_gram13_left.bind (run row27517Orientation.signs 3 0x869596b491b4) = box27517_13_gram14_run0 :=
  box27517_13_gram14_run0_eq

private def box27517_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram14_run0 0 0 4 10 (95368152781448) false).map Grid.toRows)
private def box27517_13_gram14_left : Option (Grid 12) := box27517_13_gram14_leftRows.map Grid.ofRows
private theorem box27517_13_gram14_left_eq : splitChild? row27517Orientation.signs box27517_13_gram14_run0 0 0 4 10 (95368152781448) false = box27517_13_gram14_left := by decide +kernel

private def box27517_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram14_run0 0 0 4 10 (95368152781448) true).map Grid.toRows)
private def box27517_13_gram14_right : Option (Grid 12) := box27517_13_gram14_rightRows.map Grid.ofRows
private theorem box27517_13_gram14_right_eq : splitChild? row27517Orientation.signs box27517_13_gram14_run0 0 0 4 10 (95368152781448) true = box27517_13_gram14_right := by decide +kernel

private def box27517_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram14_left.bind (run row27517Orientation.signs 13 0xb1a5a1b5b1a5a1b5b1a591849864a1b5b1a586a4a18484a742a7))).map Grid.toRows)
private def box27517_13_gram15_run0 : Option (Grid 12) := box27517_13_gram15_run0Rows.map Grid.ofRows
private theorem box27517_13_gram15_run0_eq : (box27517_13_gram14_left.bind (run row27517Orientation.signs 13 0xb1a5a1b5b1a5a1b5b1a591849864a1b5b1a586a4a18484a742a7)) = box27517_13_gram15_run0 := by decide +kernel

private theorem box27517_13_gram15_run : box27517_13_gram14_left.bind (run row27517Orientation.signs 13 0xb1a5a1b5b1a5a1b5b1a591849864a1b5b1a586a4a18484a742a7) = box27517_13_gram15_run0 :=
  box27517_13_gram15_run0_eq

private def box27517_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram15_run0 0 0 4 11 (-78904185802484) false).map Grid.toRows)
private def box27517_13_gram15_left : Option (Grid 12) := box27517_13_gram15_leftRows.map Grid.ofRows
private theorem box27517_13_gram15_left_eq : splitChild? row27517Orientation.signs box27517_13_gram15_run0 0 0 4 11 (-78904185802484) false = box27517_13_gram15_left := by decide +kernel

private def box27517_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram15_run0 0 0 4 11 (-78904185802484) true).map Grid.toRows)
private def box27517_13_gram15_right : Option (Grid 12) := box27517_13_gram15_rightRows.map Grid.ofRows
private theorem box27517_13_gram15_right_eq : splitChild? row27517Orientation.signs box27517_13_gram15_run0 0 0 4 11 (-78904185802484) true = box27517_13_gram15_right := by decide +kernel

private def box27517_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram15_left.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b154a15481a1b5b1a591b476a485a421a4a1849864826481938672a6b154a1a287a1b5b1a576b461947684a18498648264819354ba43b942b686b491b4b8a4b841))).map Grid.toRows)
private def box27517_13_gram16_run0 : Option (Grid 12) := box27517_13_gram16_run0Rows.map Grid.ofRows
private theorem box27517_13_gram16_run0_eq : (box27517_13_gram15_left.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b154a15481a1b5b1a591b476a485a421a4a1849864826481938672a6b154a1a287a1b5b1a576b461947684a18498648264819354ba43b942b686b491b4b8a4b841)) = box27517_13_gram16_run0 := by decide +kernel

private def box27517_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram16_run0.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b1))).map Grid.toRows)
private def box27517_13_gram16_run32 : Option (Grid 12) := box27517_13_gram16_run32Rows.map Grid.ofRows
private theorem box27517_13_gram16_run32_eq : (box27517_13_gram16_run0.bind (run row27517Orientation.signs 32 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b1)) = box27517_13_gram16_run32 := by decide +kernel

private def box27517_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram16_run32.bind (run row27517Orientation.signs 23 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a8))).map Grid.toRows)
private def box27517_13_gram16_run64 : Option (Grid 12) := box27517_13_gram16_run64Rows.map Grid.ofRows
private theorem box27517_13_gram16_run64_eq : (box27517_13_gram16_run32.bind (run row27517Orientation.signs 23 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a8)) = box27517_13_gram16_run64 := by decide +kernel

private theorem box27517_13_gram16_run : box27517_13_gram15_left.bind (run row27517Orientation.signs 87 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b154a15481a1b5b1a591b476a485a421a4a1849864826481938672a6b154a1a287a1b5b1a576b461947684a18498648264819354ba43b942b686b491b4b8a4b841) = box27517_13_gram16_run64 :=
  run_from_eq row27517Orientation.signs 32 55 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b154a15481a1b5b1a591b476a485a421a4a1849864826481938672a6b154a1a287a1b5b1a576b461947684a18498648264819354ba43b942b686b491b4b8a4b841 box27517_13_gram16_run0_eq (run_from_eq row27517Orientation.signs 32 23 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b1 box27517_13_gram16_run32_eq (box27517_13_gram16_run64_eq))

def box27517_13_gram16 : Tree 12 := .close 87 0x3210329792b621a6a1b5b1a5a184618497648193918398538672a6b186b182b1b8a1b2a1b26192312130321073a832a621a6a1b5b1a591b476a481a46394a18461849864926481938672a6b186b1b8a1a341a1b5b1a5438591b476a485a481a46194a1849864826481938672a6b154a15481a1b5b1a591b476a485a421a4a1849864826481938672a6b154a1a287a1b5b1a576b461947684a18498648264819354ba43b942b686b491b4b8a4b841
private theorem box27517_13_gram16_checked : box27517_13_gram16.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27517_13_gram16_run (by decide +kernel)

private def box27517_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram15_right.bind (run row27517Orientation.signs 22 0xa74171a8a1b5b1a581b471a4b184a184819391b498648672b1a576b47684a1848264819386b491b4b8a4b7a4))).map Grid.toRows)
private def box27517_13_gram17_run0 : Option (Grid 12) := box27517_13_gram17_run0Rows.map Grid.ofRows
private theorem box27517_13_gram17_run0_eq : (box27517_13_gram15_right.bind (run row27517Orientation.signs 22 0xa74171a8a1b5b1a581b471a4b184a184819391b498648672b1a576b47684a1848264819386b491b4b8a4b7a4)) = box27517_13_gram17_run0 := by decide +kernel

private theorem box27517_13_gram17_run : box27517_13_gram15_right.bind (run row27517Orientation.signs 22 0xa74171a8a1b5b1a581b471a4b184a184819391b498648672b1a576b47684a1848264819386b491b4b8a4b7a4) = box27517_13_gram17_run0 :=
  box27517_13_gram17_run0_eq

def box27517_13_gram17 : Tree 12 := .close 22 0xa74171a8a1b5b1a581b471a4b184a184819391b498648672b1a576b47684a1848264819386b491b4b8a4b7a4
private theorem box27517_13_gram17_checked : box27517_13_gram17.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram17_run (by decide +kernel)

def box27517_13_gram15 : Tree 12 := .split 13 0xb1a5a1b5b1a5a1b5b1a591849864a1b5b1a586a4a18484a742a7 4 11 (-78904185802484) box27517_13_gram16 box27517_13_gram17
private theorem box27517_13_gram15_checked : box27517_13_gram15.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram15_run box27517_13_gram15_left_eq box27517_13_gram15_right_eq box27517_13_gram16_checked box27517_13_gram17_checked

private def box27517_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram14_right.bind (run row27517Orientation.signs 32 0x61b991b6b1a56194a1848193918391b6a1b5b1a581a46194a18498648193918386b1b8a1b841a1b5b1a591b481a4619491849864a1b5b1a5869586a485a481a4a184986465b154a154ba84a7a1b5b1a586a4a184))).map Grid.toRows)
private def box27517_13_gram18_run0 : Option (Grid 12) := box27517_13_gram18_run0Rows.map Grid.ofRows
private theorem box27517_13_gram18_run0_eq : (box27517_13_gram14_right.bind (run row27517Orientation.signs 32 0x61b991b6b1a56194a1848193918391b6a1b5b1a581a46194a18498648193918386b1b8a1b841a1b5b1a591b481a4619491849864a1b5b1a5869586a485a481a4a184986465b154a154ba84a7a1b5b1a586a4a184)) = box27517_13_gram18_run0 := by decide +kernel

private def box27517_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram18_run0.bind (run row27517Orientation.signs 10 0x61b991b6b1a56194a1848193918391b6a1b5b1a5))).map Grid.toRows)
private def box27517_13_gram18_run32 : Option (Grid 12) := box27517_13_gram18_run32Rows.map Grid.ofRows
private theorem box27517_13_gram18_run32_eq : (box27517_13_gram18_run0.bind (run row27517Orientation.signs 10 0x61b991b6b1a56194a1848193918391b6a1b5b1a5)) = box27517_13_gram18_run32 := by decide +kernel

private theorem box27517_13_gram18_run : box27517_13_gram14_right.bind (run row27517Orientation.signs 42 0x61b991b6b1a56194a1848193918391b6a1b5b1a581a46194a18498648193918386b1b8a1b841a1b5b1a591b481a4619491849864a1b5b1a5869586a485a481a4a184986465b154a154ba84a7a1b5b1a586a4a184) = box27517_13_gram18_run32 :=
  run_from_eq row27517Orientation.signs 32 10 0x61b991b6b1a56194a1848193918391b6a1b5b1a581a46194a18498648193918386b1b8a1b841a1b5b1a591b481a4619491849864a1b5b1a5869586a485a481a4a184986465b154a154ba84a7a1b5b1a586a4a184 box27517_13_gram18_run0_eq (box27517_13_gram18_run32_eq)

def box27517_13_gram18 : Tree 12 := .close 42 0x61b991b6b1a56194a1848193918391b6a1b5b1a581a46194a18498648193918386b1b8a1b841a1b5b1a591b481a4619491849864a1b5b1a5869586a485a481a4a184986465b154a154ba84a7a1b5b1a586a4a184
private theorem box27517_13_gram18_checked : box27517_13_gram18.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram18_run (by decide +kernel)

def box27517_13_gram14 : Tree 12 := .split 3 0x869596b491b4 4 10 (95368152781448) box27517_13_gram15 box27517_13_gram18
private theorem box27517_13_gram14_checked : box27517_13_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram14_run box27517_13_gram14_left_eq box27517_13_gram14_right_eq box27517_13_gram15_checked box27517_13_gram18_checked

private def box27517_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram13_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_13_gram19_run0 : Option (Grid 12) := box27517_13_gram19_run0Rows.map Grid.ofRows
private theorem box27517_13_gram19_run0_eq : (box27517_13_gram13_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_13_gram19_run0 := by decide +kernel

private theorem box27517_13_gram19_run : box27517_13_gram13_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_13_gram19_run0 :=
  box27517_13_gram19_run0_eq

def box27517_13_gram19 : Tree 12 := .close 1 0x96b4
private theorem box27517_13_gram19_checked : box27517_13_gram19.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram19_run (by decide +kernel)

def box27517_13_gram13 : Tree 12 := .split 9 0xa1b5b1a565b1a1b5b1a5a1b5b1a5a18484a7 4 11 (-62561581186190) box27517_13_gram14 box27517_13_gram19
private theorem box27517_13_gram13_checked : box27517_13_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_13_gram13_run box27517_13_gram13_left_eq box27517_13_gram13_right_eq box27517_13_gram14_checked box27517_13_gram19_checked

def box27517_13_gram5 : Tree 12 := .split 0 0x0 4 10 (74830063046596) box27517_13_gram6 box27517_13_gram13
private theorem box27517_13_gram5_checked : box27517_13_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_13_gram5_run box27517_13_gram5_left_eq box27517_13_gram5_right_eq box27517_13_gram6_checked box27517_13_gram13_checked

def box27517_13_gram1 : Tree 12 := .split 0 0x0 4 11 (-95246790418778) box27517_13_gram2 box27517_13_gram5
private theorem box27517_13_gram1_checked : box27517_13_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_13_gram1_run box27517_13_gram1_left_eq box27517_13_gram1_right_eq box27517_13_gram2_checked box27517_13_gram5_checked

private def box27517_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram0_right.bind (run row27517Orientation.signs 3 0xa1b5b1a5a164))).map Grid.toRows)
private def box27517_13_gram20_run0 : Option (Grid 12) := box27517_13_gram20_run0Rows.map Grid.ofRows
private theorem box27517_13_gram20_run0_eq : (box27517_13_gram0_right.bind (run row27517Orientation.signs 3 0xa1b5b1a5a164)) = box27517_13_gram20_run0 := by decide +kernel

private theorem box27517_13_gram20_run : box27517_13_gram0_right.bind (run row27517Orientation.signs 3 0xa1b5b1a5a164) = box27517_13_gram20_run0 :=
  box27517_13_gram20_run0_eq

private def box27517_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram20_run0 0 0 4 11 (-65494816998905) false).map Grid.toRows)
private def box27517_13_gram20_left : Option (Grid 12) := box27517_13_gram20_leftRows.map Grid.ofRows
private theorem box27517_13_gram20_left_eq : splitChild? row27517Orientation.signs box27517_13_gram20_run0 0 0 4 11 (-65494816998905) false = box27517_13_gram20_left := by decide +kernel

private def box27517_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_13_gram20_run0 0 0 4 11 (-65494816998905) true).map Grid.toRows)
private def box27517_13_gram20_right : Option (Grid 12) := box27517_13_gram20_rightRows.map Grid.ofRows
private theorem box27517_13_gram20_right_eq : splitChild? row27517Orientation.signs box27517_13_gram20_run0 0 0 4 11 (-65494816998905) true = box27517_13_gram20_right := by decide +kernel

private def box27517_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram20_left.bind (run row27517Orientation.signs 5 0x96b4b4a1a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_13_gram21_run0 : Option (Grid 12) := box27517_13_gram21_run0Rows.map Grid.ofRows
private theorem box27517_13_gram21_run0_eq : (box27517_13_gram20_left.bind (run row27517Orientation.signs 5 0x96b4b4a1a1b5b1a5a1b4)) = box27517_13_gram21_run0 := by decide +kernel

private theorem box27517_13_gram21_run : box27517_13_gram20_left.bind (run row27517Orientation.signs 5 0x96b4b4a1a1b5b1a5a1b4) = box27517_13_gram21_run0 :=
  box27517_13_gram21_run0_eq

def box27517_13_gram21 : Tree 12 := .close 5 0x96b4b4a1a1b5b1a5a1b4
private theorem box27517_13_gram21_checked : box27517_13_gram21.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27517_13_gram21_run (by decide +kernel)

private def box27517_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_13_gram20_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_13_gram22_run0 : Option (Grid 12) := box27517_13_gram22_run0Rows.map Grid.ofRows
private theorem box27517_13_gram22_run0_eq : (box27517_13_gram20_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_13_gram22_run0 := by decide +kernel

private theorem box27517_13_gram22_run : box27517_13_gram20_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_13_gram22_run0 :=
  box27517_13_gram22_run0_eq

def box27517_13_gram22 : Tree 12 := .close 1 0x96b4
private theorem box27517_13_gram22_checked : box27517_13_gram22.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box27517_13_gram22_run (by decide +kernel)

def box27517_13_gram20 : Tree 12 := .split 3 0xa1b5b1a5a164 4 11 (-65494816998905) box27517_13_gram21 box27517_13_gram22
private theorem box27517_13_gram20_checked : box27517_13_gram20.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_13_gram20_run box27517_13_gram20_left_eq box27517_13_gram20_right_eq box27517_13_gram21_checked box27517_13_gram22_checked

def box27517_13_gram0 : Tree 12 := .split 5 0xb3979853b26152618641 4 10 (115906242516301) box27517_13_gram1 box27517_13_gram20
private theorem box27517_13_gram0_checked : box27517_13_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_13_start = true :=
  Tree.checkToFrom_split_eq box27517_13_gram0_run box27517_13_gram0_left_eq box27517_13_gram0_right_eq box27517_13_gram1_checked box27517_13_gram20_checked

def box27517_13 : CoherenceTree 12 := .box box27517_13_gram0

theorem box27517_13_checked : box27517_13.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27517_13_gram0)
    box27517_13_start_eq box27517_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
