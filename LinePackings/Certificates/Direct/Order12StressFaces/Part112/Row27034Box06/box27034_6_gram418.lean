module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram344_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram418_run0 : Option (Grid 12) := box27034_6_gram418_run0Rows.map Grid.ofRows
private theorem box27034_6_gram418_run0_eq : (box27034_6_gram344_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram418_run0 := by decide +kernel

private theorem box27034_6_gram418_run : box27034_6_gram344_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram418_run0 :=
  box27034_6_gram418_run0_eq

private def box27034_6_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram418_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box27034_6_gram418_left : Option (Grid 12) := box27034_6_gram418_leftRows.map Grid.ofRows
private theorem box27034_6_gram418_left_eq : splitChild? row27034Orientation.signs box27034_6_gram418_run0 0 0 4 6 (-113219021286511) false = box27034_6_gram418_left := by decide +kernel

private def box27034_6_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram418_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box27034_6_gram418_right : Option (Grid 12) := box27034_6_gram418_rightRows.map Grid.ofRows
private theorem box27034_6_gram418_right_eq : splitChild? row27034Orientation.signs box27034_6_gram418_run0 0 0 4 6 (-113219021286511) true = box27034_6_gram418_right := by decide +kernel

private def box27034_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram418_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_6_gram419_run0 : Option (Grid 12) := box27034_6_gram419_run0Rows.map Grid.ofRows
private theorem box27034_6_gram419_run0_eq : (box27034_6_gram418_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_6_gram419_run0 := by decide +kernel

private theorem box27034_6_gram419_run : box27034_6_gram418_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_6_gram419_run0 :=
  box27034_6_gram419_run0_eq

private def box27034_6_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram419_run0 0 0 0 11 (159072697795018) false).map Grid.toRows)
private def box27034_6_gram419_left : Option (Grid 12) := box27034_6_gram419_leftRows.map Grid.ofRows
private theorem box27034_6_gram419_left_eq : splitChild? row27034Orientation.signs box27034_6_gram419_run0 0 0 0 11 (159072697795018) false = box27034_6_gram419_left := by decide +kernel

private def box27034_6_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram419_run0 0 0 0 11 (159072697795018) true).map Grid.toRows)
private def box27034_6_gram419_right : Option (Grid 12) := box27034_6_gram419_rightRows.map Grid.ofRows
private theorem box27034_6_gram419_right_eq : splitChild? row27034Orientation.signs box27034_6_gram419_run0 0 0 0 11 (159072697795018) true = box27034_6_gram419_right := by decide +kernel

private theorem box27034_6_gram420_run : box27034_6_gram419_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram419_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram419_left

private def box27034_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram419_left 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram420_left : Option (Grid 12) := box27034_6_gram420_leftRows.map Grid.ofRows
private theorem box27034_6_gram420_left_eq : splitChild? row27034Orientation.signs box27034_6_gram419_left 0 0 0 6 (159796477886776) false = box27034_6_gram420_left := by decide +kernel

private def box27034_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram419_left 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram420_right : Option (Grid 12) := box27034_6_gram420_rightRows.map Grid.ofRows
private theorem box27034_6_gram420_right_eq : splitChild? row27034Orientation.signs box27034_6_gram419_left 0 0 0 6 (159796477886776) true = box27034_6_gram420_right := by decide +kernel

private def box27034_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram420_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_6_gram421_run0 : Option (Grid 12) := box27034_6_gram421_run0Rows.map Grid.ofRows
private theorem box27034_6_gram421_run0_eq : (box27034_6_gram420_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_6_gram421_run0 := by decide +kernel

private theorem box27034_6_gram421_run : box27034_6_gram420_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_6_gram421_run0 :=
  box27034_6_gram421_run0_eq

private def box27034_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram421_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram421_left : Option (Grid 12) := box27034_6_gram421_leftRows.map Grid.ofRows
private theorem box27034_6_gram421_left_eq : splitChild? row27034Orientation.signs box27034_6_gram421_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram421_left := by decide +kernel

private def box27034_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram421_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram421_right : Option (Grid 12) := box27034_6_gram421_rightRows.map Grid.ofRows
private theorem box27034_6_gram421_right_eq : splitChild? row27034Orientation.signs box27034_6_gram421_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram421_right := by decide +kernel

private def box27034_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram421_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_6_gram422_run0 : Option (Grid 12) := box27034_6_gram422_run0Rows.map Grid.ofRows
private theorem box27034_6_gram422_run0_eq : (box27034_6_gram421_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_6_gram422_run0 := by decide +kernel

private theorem box27034_6_gram422_run : box27034_6_gram421_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_6_gram422_run0 :=
  box27034_6_gram422_run0_eq

private def box27034_6_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram422_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram422_left : Option (Grid 12) := box27034_6_gram422_leftRows.map Grid.ofRows
private theorem box27034_6_gram422_left_eq : splitChild? row27034Orientation.signs box27034_6_gram422_run0 0 0 0 11 (135422079449005) false = box27034_6_gram422_left := by decide +kernel

private def box27034_6_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram422_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram422_right : Option (Grid 12) := box27034_6_gram422_rightRows.map Grid.ofRows
private theorem box27034_6_gram422_right_eq : splitChild? row27034Orientation.signs box27034_6_gram422_run0 0 0 0 11 (135422079449005) true = box27034_6_gram422_right := by decide +kernel

private def box27034_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram422_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_6_gram423_run0 : Option (Grid 12) := box27034_6_gram423_run0Rows.map Grid.ofRows
private theorem box27034_6_gram423_run0_eq : (box27034_6_gram422_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_6_gram423_run0 := by decide +kernel

private theorem box27034_6_gram423_run : box27034_6_gram422_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_6_gram423_run0 :=
  box27034_6_gram423_run0_eq

private def box27034_6_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram423_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram423_left : Option (Grid 12) := box27034_6_gram423_leftRows.map Grid.ofRows
private theorem box27034_6_gram423_left_eq : splitChild? row27034Orientation.signs box27034_6_gram423_run0 0 0 0 6 (136507749586643) false = box27034_6_gram423_left := by decide +kernel

private def box27034_6_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram423_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram423_right : Option (Grid 12) := box27034_6_gram423_rightRows.map Grid.ofRows
private theorem box27034_6_gram423_right_eq : splitChild? row27034Orientation.signs box27034_6_gram423_run0 0 0 0 6 (136507749586643) true = box27034_6_gram423_right := by decide +kernel

private def box27034_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram423_left.bind (run row27034Orientation.signs 30 0x42303210429692b4b9634231632132402140429692b3324142312140321042312140429692b3b9634231b410b310321021b0b1209364b26063406140))).map Grid.toRows)
private def box27034_6_gram424_run0 : Option (Grid 12) := box27034_6_gram424_run0Rows.map Grid.ofRows
private theorem box27034_6_gram424_run0_eq : (box27034_6_gram423_left.bind (run row27034Orientation.signs 30 0x42303210429692b4b9634231632132402140429692b3324142312140321042312140429692b3b9634231b410b310321021b0b1209364b26063406140)) = box27034_6_gram424_run0 := by decide +kernel

private theorem box27034_6_gram424_run : box27034_6_gram423_left.bind (run row27034Orientation.signs 30 0x42303210429692b4b9634231632132402140429692b3324142312140321042312140429692b3b9634231b410b310321021b0b1209364b26063406140) = box27034_6_gram424_run0 :=
  box27034_6_gram424_run0_eq

def box27034_6_gram424 : Tree 12 := .close 30 0x42303210429692b4b9634231632132402140429692b3324142312140321042312140429692b3b9634231b410b310321021b0b1209364b26063406140
private theorem box27034_6_gram424_checked : box27034_6_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram423_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram424_run (by decide +kernel)

private def box27034_6_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram423_right.bind (run row27034Orientation.signs 19 0x432132403210429692b4b96342312140b410b3104296936492b3b9634231b260b16063406120))).map Grid.toRows)
private def box27034_6_gram425_run0 : Option (Grid 12) := box27034_6_gram425_run0Rows.map Grid.ofRows
private theorem box27034_6_gram425_run0_eq : (box27034_6_gram423_right.bind (run row27034Orientation.signs 19 0x432132403210429692b4b96342312140b410b3104296936492b3b9634231b260b16063406120)) = box27034_6_gram425_run0 := by decide +kernel

private theorem box27034_6_gram425_run : box27034_6_gram423_right.bind (run row27034Orientation.signs 19 0x432132403210429692b4b96342312140b410b3104296936492b3b9634231b260b16063406120) = box27034_6_gram425_run0 :=
  box27034_6_gram425_run0_eq

def box27034_6_gram425 : Tree 12 := .close 19 0x432132403210429692b4b96342312140b410b3104296936492b3b9634231b260b16063406120
private theorem box27034_6_gram425_checked : box27034_6_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram425_run (by decide +kernel)

def box27034_6_gram423 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (136507749586643) box27034_6_gram424 box27034_6_gram425
private theorem box27034_6_gram423_checked : box27034_6_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram423_run box27034_6_gram423_left_eq box27034_6_gram423_right_eq box27034_6_gram424_checked box27034_6_gram425_checked

private def box27034_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram422_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_6_gram426_run0 : Option (Grid 12) := box27034_6_gram426_run0Rows.map Grid.ofRows
private theorem box27034_6_gram426_run0_eq : (box27034_6_gram422_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_6_gram426_run0 := by decide +kernel

private theorem box27034_6_gram426_run : box27034_6_gram422_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_6_gram426_run0 :=
  box27034_6_gram426_run0_eq

private def box27034_6_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram426_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram426_left : Option (Grid 12) := box27034_6_gram426_leftRows.map Grid.ofRows
private theorem box27034_6_gram426_left_eq : splitChild? row27034Orientation.signs box27034_6_gram426_run0 0 0 0 6 (136507749586643) false = box27034_6_gram426_left := by decide +kernel

private def box27034_6_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram426_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram426_right : Option (Grid 12) := box27034_6_gram426_rightRows.map Grid.ofRows
private theorem box27034_6_gram426_right_eq : splitChild? row27034Orientation.signs box27034_6_gram426_run0 0 0 0 6 (136507749586643) true = box27034_6_gram426_right := by decide +kernel

private def box27034_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram426_left.bind (run row27034Orientation.signs 22 0x32403210429692b4b963324142312140b410b310429692b3b9634231b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_6_gram427_run0 : Option (Grid 12) := box27034_6_gram427_run0Rows.map Grid.ofRows
private theorem box27034_6_gram427_run0_eq : (box27034_6_gram426_left.bind (run row27034Orientation.signs 22 0x32403210429692b4b963324142312140b410b310429692b3b9634231b120b3103210936421b0b260b1606340)) = box27034_6_gram427_run0 := by decide +kernel

private theorem box27034_6_gram427_run : box27034_6_gram426_left.bind (run row27034Orientation.signs 22 0x32403210429692b4b963324142312140b410b310429692b3b9634231b120b3103210936421b0b260b1606340) = box27034_6_gram427_run0 :=
  box27034_6_gram427_run0_eq

def box27034_6_gram427 : Tree 12 := .close 22 0x32403210429692b4b963324142312140b410b310429692b3b9634231b120b3103210936421b0b260b1606340
private theorem box27034_6_gram427_checked : box27034_6_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram426_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram427_run (by decide +kernel)

private def box27034_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram426_right.bind (run row27034Orientation.signs 17 0x324042303210429692b432412140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_6_gram428_run0 : Option (Grid 12) := box27034_6_gram428_run0Rows.map Grid.ofRows
private theorem box27034_6_gram428_run0_eq : (box27034_6_gram426_right.bind (run row27034Orientation.signs 17 0x324042303210429692b432412140b410429692b3b963423121b0b260b16063406120)) = box27034_6_gram428_run0 := by decide +kernel

private theorem box27034_6_gram428_run : box27034_6_gram426_right.bind (run row27034Orientation.signs 17 0x324042303210429692b432412140b410429692b3b963423121b0b260b16063406120) = box27034_6_gram428_run0 :=
  box27034_6_gram428_run0_eq

def box27034_6_gram428 : Tree 12 := .close 17 0x324042303210429692b432412140b410429692b3b963423121b0b260b16063406120
private theorem box27034_6_gram428_checked : box27034_6_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram426_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram428_run (by decide +kernel)

def box27034_6_gram426 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (136507749586643) box27034_6_gram427 box27034_6_gram428
private theorem box27034_6_gram426_checked : box27034_6_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram422_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram426_run box27034_6_gram426_left_eq box27034_6_gram426_right_eq box27034_6_gram427_checked box27034_6_gram428_checked

def box27034_6_gram422 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (135422079449005) box27034_6_gram423 box27034_6_gram426
private theorem box27034_6_gram422_checked : box27034_6_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram421_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram422_run box27034_6_gram422_left_eq box27034_6_gram422_right_eq box27034_6_gram423_checked box27034_6_gram426_checked

private theorem box27034_6_gram429_run : box27034_6_gram421_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram421_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram421_right

private def box27034_6_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram421_right 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram429_left : Option (Grid 12) := box27034_6_gram429_leftRows.map Grid.ofRows
private theorem box27034_6_gram429_left_eq : splitChild? row27034Orientation.signs box27034_6_gram421_right 0 0 0 11 (135422079449005) false = box27034_6_gram429_left := by decide +kernel

private def box27034_6_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram421_right 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram429_right : Option (Grid 12) := box27034_6_gram429_rightRows.map Grid.ofRows
private theorem box27034_6_gram429_right_eq : splitChild? row27034Orientation.signs box27034_6_gram421_right 0 0 0 11 (135422079449005) true = box27034_6_gram429_right := by decide +kernel

private def box27034_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram429_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130))).map Grid.toRows)
private def box27034_6_gram430_run0 : Option (Grid 12) := box27034_6_gram430_run0Rows.map Grid.ofRows
private theorem box27034_6_gram430_run0_eq : (box27034_6_gram429_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130)) = box27034_6_gram430_run0 := by decide +kernel

private theorem box27034_6_gram430_run : box27034_6_gram429_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130) = box27034_6_gram430_run0 :=
  box27034_6_gram430_run0_eq

private def box27034_6_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram430_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram430_left : Option (Grid 12) := box27034_6_gram430_leftRows.map Grid.ofRows
private theorem box27034_6_gram430_left_eq : splitChild? row27034Orientation.signs box27034_6_gram430_run0 0 0 0 6 (136507749586643) false = box27034_6_gram430_left := by decide +kernel

private def box27034_6_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram430_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram430_right : Option (Grid 12) := box27034_6_gram430_rightRows.map Grid.ofRows
private theorem box27034_6_gram430_right_eq : splitChild? row27034Orientation.signs box27034_6_gram430_run0 0 0 0 6 (136507749586643) true = box27034_6_gram430_right := by decide +kernel

private def box27034_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram430_left.bind (run row27034Orientation.signs 17 0x62406420429692b3b9636340b31063103210936461b021b0b2604260b16063406310))).map Grid.toRows)
private def box27034_6_gram431_run0 : Option (Grid 12) := box27034_6_gram431_run0Rows.map Grid.ofRows
private theorem box27034_6_gram431_run0_eq : (box27034_6_gram430_left.bind (run row27034Orientation.signs 17 0x62406420429692b3b9636340b31063103210936461b021b0b2604260b16063406310)) = box27034_6_gram431_run0 := by decide +kernel

private theorem box27034_6_gram431_run : box27034_6_gram430_left.bind (run row27034Orientation.signs 17 0x62406420429692b3b9636340b31063103210936461b021b0b2604260b16063406310) = box27034_6_gram431_run0 :=
  box27034_6_gram431_run0_eq

def box27034_6_gram431 : Tree 12 := .close 17 0x62406420429692b3b9636340b31063103210936461b021b0b2604260b16063406310
private theorem box27034_6_gram431_checked : box27034_6_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram431_run (by decide +kernel)

private def box27034_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram430_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_6_gram432_run0 : Option (Grid 12) := box27034_6_gram432_run0Rows.map Grid.ofRows
private theorem box27034_6_gram432_run0_eq : (box27034_6_gram430_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_6_gram432_run0 := by decide +kernel

private theorem box27034_6_gram432_run : box27034_6_gram430_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_6_gram432_run0 :=
  box27034_6_gram432_run0_eq

def box27034_6_gram432 : Tree 12 := .close 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_6_gram432_checked : box27034_6_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram430_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram432_run (by decide +kernel)

def box27034_6_gram430 : Tree 12 := .split 6 0x42314210321061b021b0b130 0 6 (136507749586643) box27034_6_gram431 box27034_6_gram432
private theorem box27034_6_gram430_checked : box27034_6_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram429_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram430_run box27034_6_gram430_left_eq box27034_6_gram430_right_eq box27034_6_gram431_checked box27034_6_gram432_checked

private def box27034_6_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram429_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120))).map Grid.toRows)
private def box27034_6_gram433_run0 : Option (Grid 12) := box27034_6_gram433_run0Rows.map Grid.ofRows
private theorem box27034_6_gram433_run0_eq : (box27034_6_gram429_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120)) = box27034_6_gram433_run0 := by decide +kernel

private theorem box27034_6_gram433_run : box27034_6_gram429_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120) = box27034_6_gram433_run0 :=
  box27034_6_gram433_run0_eq

private def box27034_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram433_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram433_left : Option (Grid 12) := box27034_6_gram433_leftRows.map Grid.ofRows
private theorem box27034_6_gram433_left_eq : splitChild? row27034Orientation.signs box27034_6_gram433_run0 0 0 0 6 (136507749586643) false = box27034_6_gram433_left := by decide +kernel

private def box27034_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram433_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram433_right : Option (Grid 12) := box27034_6_gram433_rightRows.map Grid.ofRows
private theorem box27034_6_gram433_right_eq : splitChild? row27034Orientation.signs box27034_6_gram433_run0 0 0 0 6 (136507749586643) true = box27034_6_gram433_right := by decide +kernel

private def box27034_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram433_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_6_gram434_run0 : Option (Grid 12) := box27034_6_gram434_run0Rows.map Grid.ofRows
private theorem box27034_6_gram434_run0_eq : (box27034_6_gram433_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_6_gram434_run0 := by decide +kernel

private theorem box27034_6_gram434_run : box27034_6_gram433_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_6_gram434_run0 :=
  box27034_6_gram434_run0_eq

def box27034_6_gram434 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_6_gram434_checked : box27034_6_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram433_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram434_run (by decide +kernel)

private def box27034_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram433_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120))).map Grid.toRows)
private def box27034_6_gram435_run0 : Option (Grid 12) := box27034_6_gram435_run0Rows.map Grid.ofRows
private theorem box27034_6_gram435_run0_eq : (box27034_6_gram433_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120)) = box27034_6_gram435_run0 := by decide +kernel

private theorem box27034_6_gram435_run : box27034_6_gram433_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120) = box27034_6_gram435_run0 :=
  box27034_6_gram435_run0_eq

def box27034_6_gram435 : Tree 12 := .close 20 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120
private theorem box27034_6_gram435_checked : box27034_6_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram433_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram435_run (by decide +kernel)

def box27034_6_gram433 : Tree 12 := .split 9 0x4231b3104210321061b021b0b430b130b120 0 6 (136507749586643) box27034_6_gram434 box27034_6_gram435
private theorem box27034_6_gram433_checked : box27034_6_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram429_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram433_run box27034_6_gram433_left_eq box27034_6_gram433_right_eq box27034_6_gram434_checked box27034_6_gram435_checked

def box27034_6_gram429 : Tree 12 := .split 0 0x0 0 11 (135422079449005) box27034_6_gram430 box27034_6_gram433
private theorem box27034_6_gram429_checked : box27034_6_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram421_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram429_run box27034_6_gram429_left_eq box27034_6_gram429_right_eq box27034_6_gram430_checked box27034_6_gram433_checked

def box27034_6_gram421 : Tree 12 := .split 1 0xb260 4 6 (-159796477886777) box27034_6_gram422 box27034_6_gram429
private theorem box27034_6_gram421_checked : box27034_6_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram420_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram421_run box27034_6_gram421_left_eq box27034_6_gram421_right_eq box27034_6_gram422_checked box27034_6_gram429_checked

private def box27034_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram420_right.bind (run row27034Orientation.signs 4 0x4261216061406120))).map Grid.toRows)
private def box27034_6_gram436_run0 : Option (Grid 12) := box27034_6_gram436_run0Rows.map Grid.ofRows
private theorem box27034_6_gram436_run0_eq : (box27034_6_gram420_right.bind (run row27034Orientation.signs 4 0x4261216061406120)) = box27034_6_gram436_run0 := by decide +kernel

private theorem box27034_6_gram436_run : box27034_6_gram420_right.bind (run row27034Orientation.signs 4 0x4261216061406120) = box27034_6_gram436_run0 :=
  box27034_6_gram436_run0_eq

private def box27034_6_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram436_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram436_left : Option (Grid 12) := box27034_6_gram436_leftRows.map Grid.ofRows
private theorem box27034_6_gram436_left_eq : splitChild? row27034Orientation.signs box27034_6_gram436_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram436_left := by decide +kernel

private def box27034_6_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram436_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram436_right : Option (Grid 12) := box27034_6_gram436_rightRows.map Grid.ofRows
private theorem box27034_6_gram436_right_eq : splitChild? row27034Orientation.signs box27034_6_gram436_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram436_right := by decide +kernel

private def box27034_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram436_left.bind (run row27034Orientation.signs 23 0x93646031b26021606140b12064316031b26061406031614063106031614060316140603161436310b49663946140))).map Grid.toRows)
private def box27034_6_gram437_run0 : Option (Grid 12) := box27034_6_gram437_run0Rows.map Grid.ofRows
private theorem box27034_6_gram437_run0_eq : (box27034_6_gram436_left.bind (run row27034Orientation.signs 23 0x93646031b26021606140b12064316031b26061406031614063106031614060316140603161436310b49663946140)) = box27034_6_gram437_run0 := by decide +kernel

private theorem box27034_6_gram437_run : box27034_6_gram436_left.bind (run row27034Orientation.signs 23 0x93646031b26021606140b12064316031b26061406031614063106031614060316140603161436310b49663946140) = box27034_6_gram437_run0 :=
  box27034_6_gram437_run0_eq

private def box27034_6_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram437_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram437_left : Option (Grid 12) := box27034_6_gram437_leftRows.map Grid.ofRows
private theorem box27034_6_gram437_left_eq : splitChild? row27034Orientation.signs box27034_6_gram437_run0 0 0 0 11 (135422079449005) false = box27034_6_gram437_left := by decide +kernel

private def box27034_6_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram437_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram437_right : Option (Grid 12) := box27034_6_gram437_rightRows.map Grid.ofRows
private theorem box27034_6_gram437_right_eq : splitChild? row27034Orientation.signs box27034_6_gram437_run0 0 0 0 11 (135422079449005) true = box27034_6_gram437_right := by decide +kernel

private def box27034_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram437_left.bind (run row27034Orientation.signs 31 0x403242313240214042303210429692b3b96332416431b26061402140b31032104296936492b3b96364314231603121b0b260b1406140b120b31063103210))).map Grid.toRows)
private def box27034_6_gram438_run0 : Option (Grid 12) := box27034_6_gram438_run0Rows.map Grid.ofRows
private theorem box27034_6_gram438_run0_eq : (box27034_6_gram437_left.bind (run row27034Orientation.signs 31 0x403242313240214042303210429692b3b96332416431b26061402140b31032104296936492b3b96364314231603121b0b260b1406140b120b31063103210)) = box27034_6_gram438_run0 := by decide +kernel

private theorem box27034_6_gram438_run : box27034_6_gram437_left.bind (run row27034Orientation.signs 31 0x403242313240214042303210429692b3b96332416431b26061402140b31032104296936492b3b96364314231603121b0b260b1406140b120b31063103210) = box27034_6_gram438_run0 :=
  box27034_6_gram438_run0_eq

def box27034_6_gram438 : Tree 12 := .close 31 0x403242313240214042303210429692b3b96332416431b26061402140b31032104296936492b3b96364314231603121b0b260b1406140b120b31063103210
private theorem box27034_6_gram438_checked : box27034_6_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram437_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram438_run (by decide +kernel)

private def box27034_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram437_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3324142312130b31032104296329692b3b96321b0b260b120b3103210))).map Grid.toRows)
private def box27034_6_gram439_run0 : Option (Grid 12) := box27034_6_gram439_run0Rows.map Grid.ofRows
private theorem box27034_6_gram439_run0_eq : (box27034_6_gram437_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3324142312130b31032104296329692b3b96321b0b260b120b3103210)) = box27034_6_gram439_run0 := by decide +kernel

private theorem box27034_6_gram439_run : box27034_6_gram437_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3324142312130b31032104296329692b3b96321b0b260b120b3103210) = box27034_6_gram439_run0 :=
  box27034_6_gram439_run0_eq

def box27034_6_gram439 : Tree 12 := .close 19 0x324042303210429692b3324142312130b31032104296329692b3b96321b0b260b120b3103210
private theorem box27034_6_gram439_checked : box27034_6_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram437_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram439_run (by decide +kernel)

def box27034_6_gram437 : Tree 12 := .split 23 0x93646031b26021606140b12064316031b26061406031614063106031614060316140603161436310b49663946140 0 11 (135422079449005) box27034_6_gram438 box27034_6_gram439
private theorem box27034_6_gram437_checked : box27034_6_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram437_run box27034_6_gram437_left_eq box27034_6_gram437_right_eq box27034_6_gram438_checked box27034_6_gram439_checked

private def box27034_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram436_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_6_gram440_run0 : Option (Grid 12) := box27034_6_gram440_run0Rows.map Grid.ofRows
private theorem box27034_6_gram440_run0_eq : (box27034_6_gram436_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_6_gram440_run0 := by decide +kernel

private theorem box27034_6_gram440_run : box27034_6_gram436_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_6_gram440_run0 :=
  box27034_6_gram440_run0_eq

private def box27034_6_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram440_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram440_left : Option (Grid 12) := box27034_6_gram440_leftRows.map Grid.ofRows
private theorem box27034_6_gram440_left_eq : splitChild? row27034Orientation.signs box27034_6_gram440_run0 0 0 0 11 (135422079449005) false = box27034_6_gram440_left := by decide +kernel

private def box27034_6_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram440_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram440_right : Option (Grid 12) := box27034_6_gram440_rightRows.map Grid.ofRows
private theorem box27034_6_gram440_right_eq : splitChild? row27034Orientation.signs box27034_6_gram440_run0 0 0 0 11 (135422079449005) true = box27034_6_gram440_right := by decide +kernel

private def box27034_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram440_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_6_gram441_run0 : Option (Grid 12) := box27034_6_gram441_run0Rows.map Grid.ofRows
private theorem box27034_6_gram441_run0_eq : (box27034_6_gram440_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_6_gram441_run0 := by decide +kernel

private theorem box27034_6_gram441_run : box27034_6_gram440_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_6_gram441_run0 :=
  box27034_6_gram441_run0_eq

private def box27034_6_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram441_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram441_left : Option (Grid 12) := box27034_6_gram441_leftRows.map Grid.ofRows
private theorem box27034_6_gram441_left_eq : splitChild? row27034Orientation.signs box27034_6_gram441_run0 0 0 0 6 (183085206186909) false = box27034_6_gram441_left := by decide +kernel

private def box27034_6_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram441_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram441_right : Option (Grid 12) := box27034_6_gram441_rightRows.map Grid.ofRows
private theorem box27034_6_gram441_right_eq : splitChild? row27034Orientation.signs box27034_6_gram441_run0 0 0 0 6 (183085206186909) true = box27034_6_gram441_right := by decide +kernel

private def box27034_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram441_left.bind (run row27034Orientation.signs 6 0x4231b310321021b0b260b160))).map Grid.toRows)
private def box27034_6_gram442_run0 : Option (Grid 12) := box27034_6_gram442_run0Rows.map Grid.ofRows
private theorem box27034_6_gram442_run0_eq : (box27034_6_gram441_left.bind (run row27034Orientation.signs 6 0x4231b310321021b0b260b160)) = box27034_6_gram442_run0 := by decide +kernel

private theorem box27034_6_gram442_run : box27034_6_gram441_left.bind (run row27034Orientation.signs 6 0x4231b310321021b0b260b160) = box27034_6_gram442_run0 :=
  box27034_6_gram442_run0_eq

private def box27034_6_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram442_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram442_left : Option (Grid 12) := box27034_6_gram442_leftRows.map Grid.ofRows
private theorem box27034_6_gram442_left_eq : splitChild? row27034Orientation.signs box27034_6_gram442_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram442_left := by decide +kernel

private def box27034_6_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram442_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram442_right : Option (Grid 12) := box27034_6_gram442_rightRows.map Grid.ofRows
private theorem box27034_6_gram442_right_eq : splitChild? row27034Orientation.signs box27034_6_gram442_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram442_right := by decide +kernel

private def box27034_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram442_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_6_gram443_run0 : Option (Grid 12) := box27034_6_gram443_run0Rows.map Grid.ofRows
private theorem box27034_6_gram443_run0_eq : (box27034_6_gram442_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_6_gram443_run0 := by decide +kernel

private theorem box27034_6_gram443_run : box27034_6_gram442_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_6_gram443_run0 :=
  box27034_6_gram443_run0_eq

def box27034_6_gram443 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_6_gram443_checked : box27034_6_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram442_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram443_run (by decide +kernel)

private def box27034_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram442_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340))).map Grid.toRows)
private def box27034_6_gram444_run0 : Option (Grid 12) := box27034_6_gram444_run0Rows.map Grid.ofRows
private theorem box27034_6_gram444_run0_eq : (box27034_6_gram442_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340)) = box27034_6_gram444_run0 := by decide +kernel

private theorem box27034_6_gram444_run : box27034_6_gram442_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340) = box27034_6_gram444_run0 :=
  box27034_6_gram444_run0_eq

def box27034_6_gram444 : Tree 12 := .close 5 0x429692b3b96342606340
private theorem box27034_6_gram444_checked : box27034_6_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram442_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram444_run (by decide +kernel)

def box27034_6_gram442 : Tree 12 := .split 6 0x4231b310321021b0b260b160 4 6 (-136507749586644) box27034_6_gram443 box27034_6_gram444
private theorem box27034_6_gram442_checked : box27034_6_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram441_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram442_run box27034_6_gram442_left_eq box27034_6_gram442_right_eq box27034_6_gram443_checked box27034_6_gram444_checked

private def box27034_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram441_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_6_gram445_run0 : Option (Grid 12) := box27034_6_gram445_run0Rows.map Grid.ofRows
private theorem box27034_6_gram445_run0_eq : (box27034_6_gram441_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_6_gram445_run0 := by decide +kernel

private theorem box27034_6_gram445_run : box27034_6_gram441_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_6_gram445_run0 :=
  box27034_6_gram445_run0_eq

def box27034_6_gram445 : Tree 12 := .close 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_6_gram445_checked : box27034_6_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram441_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram445_run (by decide +kernel)

def box27034_6_gram441 : Tree 12 := .split 2 0xb430b130 0 6 (183085206186909) box27034_6_gram442 box27034_6_gram445
private theorem box27034_6_gram441_checked : box27034_6_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram440_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram441_run box27034_6_gram441_left_eq box27034_6_gram441_right_eq box27034_6_gram442_checked box27034_6_gram445_checked

private def box27034_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram440_right.bind (run row27034Orientation.signs 23 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_6_gram446_run0 : Option (Grid 12) := box27034_6_gram446_run0Rows.map Grid.ofRows
private theorem box27034_6_gram446_run0_eq : (box27034_6_gram440_right.bind (run row27034Orientation.signs 23 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120b210b260b430b130)) = box27034_6_gram446_run0 := by decide +kernel

private theorem box27034_6_gram446_run : box27034_6_gram440_right.bind (run row27034Orientation.signs 23 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120b210b260b430b130) = box27034_6_gram446_run0 :=
  box27034_6_gram446_run0_eq

def box27034_6_gram446 : Tree 12 := .close 23 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120b210b260b430b130
private theorem box27034_6_gram446_checked : box27034_6_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram440_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram446_run (by decide +kernel)

def box27034_6_gram440 : Tree 12 := .split 2 0x93646340 0 11 (135422079449005) box27034_6_gram441 box27034_6_gram446
private theorem box27034_6_gram440_checked : box27034_6_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram436_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram440_run box27034_6_gram440_left_eq box27034_6_gram440_right_eq box27034_6_gram441_checked box27034_6_gram446_checked

def box27034_6_gram436 : Tree 12 := .split 4 0x4261216061406120 4 6 (-159796477886777) box27034_6_gram437 box27034_6_gram440
private theorem box27034_6_gram436_checked : box27034_6_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram420_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram436_run box27034_6_gram436_left_eq box27034_6_gram436_right_eq box27034_6_gram437_checked box27034_6_gram440_checked

def box27034_6_gram420 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27034_6_gram421 box27034_6_gram436
private theorem box27034_6_gram420_checked : box27034_6_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram419_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram420_run box27034_6_gram420_left_eq box27034_6_gram420_right_eq box27034_6_gram421_checked box27034_6_gram436_checked

private def box27034_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram419_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_6_gram447_run0 : Option (Grid 12) := box27034_6_gram447_run0Rows.map Grid.ofRows
private theorem box27034_6_gram447_run0_eq : (box27034_6_gram419_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_6_gram447_run0 := by decide +kernel

private theorem box27034_6_gram447_run : box27034_6_gram419_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_6_gram447_run0 :=
  box27034_6_gram447_run0_eq

private def box27034_6_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram447_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram447_left : Option (Grid 12) := box27034_6_gram447_leftRows.map Grid.ofRows
private theorem box27034_6_gram447_left_eq : splitChild? row27034Orientation.signs box27034_6_gram447_run0 0 0 0 6 (159796477886776) false = box27034_6_gram447_left := by decide +kernel

private def box27034_6_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram447_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram447_right : Option (Grid 12) := box27034_6_gram447_rightRows.map Grid.ofRows
private theorem box27034_6_gram447_right_eq : splitChild? row27034Orientation.signs box27034_6_gram447_run0 0 0 0 6 (159796477886776) true = box27034_6_gram447_right := by decide +kernel

private def box27034_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram447_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_6_gram448_run0 : Option (Grid 12) := box27034_6_gram448_run0Rows.map Grid.ofRows
private theorem box27034_6_gram448_run0_eq : (box27034_6_gram447_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_6_gram448_run0 := by decide +kernel

private theorem box27034_6_gram448_run : box27034_6_gram447_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_6_gram448_run0 :=
  box27034_6_gram448_run0_eq

private def box27034_6_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram448_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram448_left : Option (Grid 12) := box27034_6_gram448_leftRows.map Grid.ofRows
private theorem box27034_6_gram448_left_eq : splitChild? row27034Orientation.signs box27034_6_gram448_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram448_left := by decide +kernel

private def box27034_6_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram448_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram448_right : Option (Grid 12) := box27034_6_gram448_rightRows.map Grid.ofRows
private theorem box27034_6_gram448_right_eq : splitChild? row27034Orientation.signs box27034_6_gram448_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram448_right := by decide +kernel

private def box27034_6_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram448_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_6_gram449_run0 : Option (Grid 12) := box27034_6_gram449_run0Rows.map Grid.ofRows
private theorem box27034_6_gram449_run0_eq : (box27034_6_gram448_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_6_gram449_run0 := by decide +kernel

private theorem box27034_6_gram449_run : box27034_6_gram448_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_6_gram449_run0 :=
  box27034_6_gram449_run0_eq

private def box27034_6_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram449_run0 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram449_left : Option (Grid 12) := box27034_6_gram449_leftRows.map Grid.ofRows
private theorem box27034_6_gram449_left_eq : splitChild? row27034Orientation.signs box27034_6_gram449_run0 0 0 0 11 (182723316141030) false = box27034_6_gram449_left := by decide +kernel

private def box27034_6_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram449_run0 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram449_right : Option (Grid 12) := box27034_6_gram449_rightRows.map Grid.ofRows
private theorem box27034_6_gram449_right_eq : splitChild? row27034Orientation.signs box27034_6_gram449_run0 0 0 0 11 (182723316141030) true = box27034_6_gram449_right := by decide +kernel

private def box27034_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram449_left.bind (run row27034Orientation.signs 20 0x31203240429692b33241423132102140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_6_gram450_run0 : Option (Grid 12) := box27034_6_gram450_run0Rows.map Grid.ofRows
private theorem box27034_6_gram450_run0_eq : (box27034_6_gram449_left.bind (run row27034Orientation.signs 20 0x31203240429692b33241423132102140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_6_gram450_run0 := by decide +kernel

private theorem box27034_6_gram450_run : box27034_6_gram449_left.bind (run row27034Orientation.signs 20 0x31203240429692b33241423132102140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_6_gram450_run0 :=
  box27034_6_gram450_run0_eq

def box27034_6_gram450 : Tree 12 := .close 20 0x31203240429692b33241423132102140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_6_gram450_checked : box27034_6_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram449_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram450_run (by decide +kernel)

private def box27034_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram449_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram451_run0 : Option (Grid 12) := box27034_6_gram451_run0Rows.map Grid.ofRows
private theorem box27034_6_gram451_run0_eq : (box27034_6_gram449_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram451_run0 := by decide +kernel

private theorem box27034_6_gram451_run : box27034_6_gram449_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram451_run0 :=
  box27034_6_gram451_run0_eq

def box27034_6_gram451 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram451_checked : box27034_6_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram449_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram451_run (by decide +kernel)

def box27034_6_gram449 : Tree 12 := .split 3 0x936463946340 0 11 (182723316141030) box27034_6_gram450 box27034_6_gram451
private theorem box27034_6_gram449_checked : box27034_6_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram448_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram449_run box27034_6_gram449_left_eq box27034_6_gram449_right_eq box27034_6_gram450_checked box27034_6_gram451_checked

private theorem box27034_6_gram452_run : box27034_6_gram448_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram448_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram448_right

private def box27034_6_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram448_right 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram452_left : Option (Grid 12) := box27034_6_gram452_leftRows.map Grid.ofRows
private theorem box27034_6_gram452_left_eq : splitChild? row27034Orientation.signs box27034_6_gram448_right 0 0 0 11 (182723316141030) false = box27034_6_gram452_left := by decide +kernel

private def box27034_6_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram448_right 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram452_right : Option (Grid 12) := box27034_6_gram452_rightRows.map Grid.ofRows
private theorem box27034_6_gram452_right_eq : splitChild? row27034Orientation.signs box27034_6_gram448_right 0 0 0 11 (182723316141030) true = box27034_6_gram452_right := by decide +kernel

private def box27034_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram452_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410))).map Grid.toRows)
private def box27034_6_gram453_run0 : Option (Grid 12) := box27034_6_gram453_run0Rows.map Grid.ofRows
private theorem box27034_6_gram453_run0_eq : (box27034_6_gram452_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410)) = box27034_6_gram453_run0 := by decide +kernel

private theorem box27034_6_gram453_run : box27034_6_gram452_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410) = box27034_6_gram453_run0 :=
  box27034_6_gram453_run0_eq

def box27034_6_gram453 : Tree 12 := .close 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410
private theorem box27034_6_gram453_checked : box27034_6_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram452_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram453_run (by decide +kernel)

private def box27034_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram452_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram454_run0 : Option (Grid 12) := box27034_6_gram454_run0Rows.map Grid.ofRows
private theorem box27034_6_gram454_run0_eq : (box27034_6_gram452_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram454_run0 := by decide +kernel

private theorem box27034_6_gram454_run : box27034_6_gram452_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram454_run0 :=
  box27034_6_gram454_run0_eq

def box27034_6_gram454 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram454_checked : box27034_6_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram452_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram454_run (by decide +kernel)

def box27034_6_gram452 : Tree 12 := .split 0 0x0 0 11 (182723316141030) box27034_6_gram453 box27034_6_gram454
private theorem box27034_6_gram452_checked : box27034_6_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram448_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram452_run box27034_6_gram452_left_eq box27034_6_gram452_right_eq box27034_6_gram453_checked box27034_6_gram454_checked

def box27034_6_gram448 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-159796477886777) box27034_6_gram449 box27034_6_gram452
private theorem box27034_6_gram448_checked : box27034_6_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram447_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram448_run box27034_6_gram448_left_eq box27034_6_gram448_right_eq box27034_6_gram449_checked box27034_6_gram452_checked

private def box27034_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram447_right.bind (run row27034Orientation.signs 11 0x61b2b26121b0b1606120b21021b6b260b16061406120))).map Grid.toRows)
private def box27034_6_gram455_run0 : Option (Grid 12) := box27034_6_gram455_run0Rows.map Grid.ofRows
private theorem box27034_6_gram455_run0_eq : (box27034_6_gram447_right.bind (run row27034Orientation.signs 11 0x61b2b26121b0b1606120b21021b6b260b16061406120)) = box27034_6_gram455_run0 := by decide +kernel

private theorem box27034_6_gram455_run : box27034_6_gram447_right.bind (run row27034Orientation.signs 11 0x61b2b26121b0b1606120b21021b6b260b16061406120) = box27034_6_gram455_run0 :=
  box27034_6_gram455_run0_eq

def box27034_6_gram455 : Tree 12 := .close 11 0x61b2b26121b0b1606120b21021b6b260b16061406120
private theorem box27034_6_gram455_checked : box27034_6_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram447_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram455_run (by decide +kernel)

def box27034_6_gram447 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (159796477886776) box27034_6_gram448 box27034_6_gram455
private theorem box27034_6_gram447_checked : box27034_6_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram419_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram447_run box27034_6_gram447_left_eq box27034_6_gram447_right_eq box27034_6_gram448_checked box27034_6_gram455_checked

def box27034_6_gram419 : Tree 12 := .split 1 0x6394 0 11 (159072697795018) box27034_6_gram420 box27034_6_gram447
private theorem box27034_6_gram419_checked : box27034_6_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram418_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram419_run box27034_6_gram419_left_eq box27034_6_gram419_right_eq box27034_6_gram420_checked box27034_6_gram447_checked

private theorem box27034_6_gram456_run : box27034_6_gram418_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram418_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram418_right

private def box27034_6_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram418_right 0 0 0 11 (159072697795018) false).map Grid.toRows)
private def box27034_6_gram456_left : Option (Grid 12) := box27034_6_gram456_leftRows.map Grid.ofRows
private theorem box27034_6_gram456_left_eq : splitChild? row27034Orientation.signs box27034_6_gram418_right 0 0 0 11 (159072697795018) false = box27034_6_gram456_left := by decide +kernel

private def box27034_6_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram418_right 0 0 0 11 (159072697795018) true).map Grid.toRows)
private def box27034_6_gram456_right : Option (Grid 12) := box27034_6_gram456_rightRows.map Grid.ofRows
private theorem box27034_6_gram456_right_eq : splitChild? row27034Orientation.signs box27034_6_gram418_right 0 0 0 11 (159072697795018) true = box27034_6_gram456_right := by decide +kernel

private def box27034_6_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram456_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_6_gram457_run0 : Option (Grid 12) := box27034_6_gram457_run0Rows.map Grid.ofRows
private theorem box27034_6_gram457_run0_eq : (box27034_6_gram456_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_6_gram457_run0 := by decide +kernel

private theorem box27034_6_gram457_run : box27034_6_gram456_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_6_gram457_run0 :=
  box27034_6_gram457_run0_eq

private def box27034_6_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram457_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram457_left : Option (Grid 12) := box27034_6_gram457_leftRows.map Grid.ofRows
private theorem box27034_6_gram457_left_eq : splitChild? row27034Orientation.signs box27034_6_gram457_run0 0 0 0 6 (159796477886776) false = box27034_6_gram457_left := by decide +kernel

private def box27034_6_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram457_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram457_right : Option (Grid 12) := box27034_6_gram457_rightRows.map Grid.ofRows
private theorem box27034_6_gram457_right_eq : splitChild? row27034Orientation.signs box27034_6_gram457_run0 0 0 0 6 (159796477886776) true = box27034_6_gram457_right := by decide +kernel

private def box27034_6_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram457_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260))).map Grid.toRows)
private def box27034_6_gram458_run0 : Option (Grid 12) := box27034_6_gram458_run0Rows.map Grid.ofRows
private theorem box27034_6_gram458_run0_eq : (box27034_6_gram457_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260)) = box27034_6_gram458_run0 := by decide +kernel

private theorem box27034_6_gram458_run : box27034_6_gram457_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260) = box27034_6_gram458_run0 :=
  box27034_6_gram458_run0_eq

private def box27034_6_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram458_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram458_left : Option (Grid 12) := box27034_6_gram458_leftRows.map Grid.ofRows
private theorem box27034_6_gram458_left_eq : splitChild? row27034Orientation.signs box27034_6_gram458_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram458_left := by decide +kernel

private def box27034_6_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram458_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram458_right : Option (Grid 12) := box27034_6_gram458_rightRows.map Grid.ofRows
private theorem box27034_6_gram458_right_eq : splitChild? row27034Orientation.signs box27034_6_gram458_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram458_right := by decide +kernel

private def box27034_6_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram458_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_6_gram459_run0 : Option (Grid 12) := box27034_6_gram459_run0Rows.map Grid.ofRows
private theorem box27034_6_gram459_run0_eq : (box27034_6_gram458_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_6_gram459_run0 := by decide +kernel

private theorem box27034_6_gram459_run : box27034_6_gram458_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_6_gram459_run0 :=
  box27034_6_gram459_run0_eq

private def box27034_6_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram459_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram459_left : Option (Grid 12) := box27034_6_gram459_leftRows.map Grid.ofRows
private theorem box27034_6_gram459_left_eq : splitChild? row27034Orientation.signs box27034_6_gram459_run0 0 0 0 11 (135422079449005) false = box27034_6_gram459_left := by decide +kernel

private def box27034_6_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram459_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram459_right : Option (Grid 12) := box27034_6_gram459_rightRows.map Grid.ofRows
private theorem box27034_6_gram459_right_eq : splitChild? row27034Orientation.signs box27034_6_gram459_run0 0 0 0 11 (135422079449005) true = box27034_6_gram459_right := by decide +kernel

private def box27034_6_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram459_left.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b430b310))).map Grid.toRows)
private def box27034_6_gram460_run0 : Option (Grid 12) := box27034_6_gram460_run0Rows.map Grid.ofRows
private theorem box27034_6_gram460_run0_eq : (box27034_6_gram459_left.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b430b310)) = box27034_6_gram460_run0 := by decide +kernel

private theorem box27034_6_gram460_run : box27034_6_gram459_left.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b430b310) = box27034_6_gram460_run0 :=
  box27034_6_gram460_run0_eq

def box27034_6_gram460 : Tree 12 := .close 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b430b310
private theorem box27034_6_gram460_checked : box27034_6_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram459_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram460_run (by decide +kernel)

private def box27034_6_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram459_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310))).map Grid.toRows)
private def box27034_6_gram461_run0 : Option (Grid 12) := box27034_6_gram461_run0Rows.map Grid.ofRows
private theorem box27034_6_gram461_run0_eq : (box27034_6_gram459_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310)) = box27034_6_gram461_run0 := by decide +kernel

private theorem box27034_6_gram461_run : box27034_6_gram459_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310) = box27034_6_gram461_run0 :=
  box27034_6_gram461_run0_eq

def box27034_6_gram461 : Tree 12 := .close 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310
private theorem box27034_6_gram461_checked : box27034_6_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram459_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram461_run (by decide +kernel)

def box27034_6_gram459 : Tree 12 := .split 1 0x6340 0 11 (135422079449005) box27034_6_gram460 box27034_6_gram461
private theorem box27034_6_gram459_checked : box27034_6_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram459_run box27034_6_gram459_left_eq box27034_6_gram459_right_eq box27034_6_gram460_checked box27034_6_gram461_checked

private def box27034_6_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram458_right.bind (run row27034Orientation.signs 7 0x3241423121b04260b14042b6b460))).map Grid.toRows)
private def box27034_6_gram462_run0 : Option (Grid 12) := box27034_6_gram462_run0Rows.map Grid.ofRows
private theorem box27034_6_gram462_run0_eq : (box27034_6_gram458_right.bind (run row27034Orientation.signs 7 0x3241423121b04260b14042b6b460)) = box27034_6_gram462_run0 := by decide +kernel

private theorem box27034_6_gram462_run : box27034_6_gram458_right.bind (run row27034Orientation.signs 7 0x3241423121b04260b14042b6b460) = box27034_6_gram462_run0 :=
  box27034_6_gram462_run0_eq

def box27034_6_gram462 : Tree 12 := .close 7 0x3241423121b04260b14042b6b460
private theorem box27034_6_gram462_checked : box27034_6_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram458_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram462_run (by decide +kernel)

def box27034_6_gram458 : Tree 12 := .split 4 0x4210321021b0b260 4 6 (-66641564686245) box27034_6_gram459 box27034_6_gram462
private theorem box27034_6_gram458_checked : box27034_6_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram457_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram458_run box27034_6_gram458_left_eq box27034_6_gram458_right_eq box27034_6_gram459_checked box27034_6_gram462_checked

private def box27034_6_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram457_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120))).map Grid.toRows)
private def box27034_6_gram463_run0 : Option (Grid 12) := box27034_6_gram463_run0Rows.map Grid.ofRows
private theorem box27034_6_gram463_run0_eq : (box27034_6_gram457_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120)) = box27034_6_gram463_run0 := by decide +kernel

private theorem box27034_6_gram463_run : box27034_6_gram457_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120) = box27034_6_gram463_run0 :=
  box27034_6_gram463_run0_eq

private def box27034_6_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram463_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram463_left : Option (Grid 12) := box27034_6_gram463_leftRows.map Grid.ofRows
private theorem box27034_6_gram463_left_eq : splitChild? row27034Orientation.signs box27034_6_gram463_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram463_left := by decide +kernel

private def box27034_6_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram463_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram463_right : Option (Grid 12) := box27034_6_gram463_rightRows.map Grid.ofRows
private theorem box27034_6_gram463_right_eq : splitChild? row27034Orientation.signs box27034_6_gram463_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram463_right := by decide +kernel

private theorem box27034_6_gram464_run : box27034_6_gram463_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram463_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram463_left

private def box27034_6_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram463_left 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram464_left : Option (Grid 12) := box27034_6_gram464_leftRows.map Grid.ofRows
private theorem box27034_6_gram464_left_eq : splitChild? row27034Orientation.signs box27034_6_gram463_left 0 0 0 11 (135422079449005) false = box27034_6_gram464_left := by decide +kernel

private def box27034_6_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram463_left 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram464_right : Option (Grid 12) := box27034_6_gram464_rightRows.map Grid.ofRows
private theorem box27034_6_gram464_right_eq : splitChild? row27034Orientation.signs box27034_6_gram463_left 0 0 0 11 (135422079449005) true = box27034_6_gram464_right := by decide +kernel

private def box27034_6_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram464_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_6_gram465_run0 : Option (Grid 12) := box27034_6_gram465_run0Rows.map Grid.ofRows
private theorem box27034_6_gram465_run0_eq : (box27034_6_gram464_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_6_gram465_run0 := by decide +kernel

private theorem box27034_6_gram465_run : box27034_6_gram464_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_6_gram465_run0 :=
  box27034_6_gram465_run0_eq

private def box27034_6_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram465_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram465_left : Option (Grid 12) := box27034_6_gram465_leftRows.map Grid.ofRows
private theorem box27034_6_gram465_left_eq : splitChild? row27034Orientation.signs box27034_6_gram465_run0 0 0 0 6 (183085206186909) false = box27034_6_gram465_left := by decide +kernel

private def box27034_6_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram465_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram465_right : Option (Grid 12) := box27034_6_gram465_rightRows.map Grid.ofRows
private theorem box27034_6_gram465_right_eq : splitChild? row27034Orientation.signs box27034_6_gram465_run0 0 0 0 6 (183085206186909) true = box27034_6_gram465_right := by decide +kernel

private def box27034_6_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram465_left.bind (run row27034Orientation.signs 8 0xb064b430b064b431b32121b0b1606140))).map Grid.toRows)
private def box27034_6_gram466_run0 : Option (Grid 12) := box27034_6_gram466_run0Rows.map Grid.ofRows
private theorem box27034_6_gram466_run0_eq : (box27034_6_gram465_left.bind (run row27034Orientation.signs 8 0xb064b430b064b431b32121b0b1606140)) = box27034_6_gram466_run0 := by decide +kernel

private theorem box27034_6_gram466_run : box27034_6_gram465_left.bind (run row27034Orientation.signs 8 0xb064b430b064b431b32121b0b1606140) = box27034_6_gram466_run0 :=
  box27034_6_gram466_run0_eq

def box27034_6_gram466 : Tree 12 := .close 8 0xb064b430b064b431b32121b0b1606140
private theorem box27034_6_gram466_checked : box27034_6_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram465_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram466_run (by decide +kernel)

private def box27034_6_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram465_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936442316340b3106310321021b0b260b16061406120))).map Grid.toRows)
private def box27034_6_gram467_run0 : Option (Grid 12) := box27034_6_gram467_run0Rows.map Grid.ofRows
private theorem box27034_6_gram467_run0_eq : (box27034_6_gram465_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936442316340b3106310321021b0b260b16061406120)) = box27034_6_gram467_run0 := by decide +kernel

private theorem box27034_6_gram467_run : box27034_6_gram465_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936442316340b3106310321021b0b260b16061406120) = box27034_6_gram467_run0 :=
  box27034_6_gram467_run0_eq

def box27034_6_gram467 : Tree 12 := .close 15 0x6420429692b3b963936442316340b3106310321021b0b260b16061406120
private theorem box27034_6_gram467_checked : box27034_6_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram465_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram467_run (by decide +kernel)

def box27034_6_gram465 : Tree 12 := .split 1 0xb430 0 6 (183085206186909) box27034_6_gram466 box27034_6_gram467
private theorem box27034_6_gram465_checked : box27034_6_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram464_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram465_run box27034_6_gram465_left_eq box27034_6_gram465_right_eq box27034_6_gram466_checked box27034_6_gram467_checked

private def box27034_6_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram464_right.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_6_gram468_run0 : Option (Grid 12) := box27034_6_gram468_run0Rows.map Grid.ofRows
private theorem box27034_6_gram468_run0_eq : (box27034_6_gram464_right.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_6_gram468_run0 := by decide +kernel

private theorem box27034_6_gram468_run : box27034_6_gram464_right.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_6_gram468_run0 :=
  box27034_6_gram468_run0_eq

private def box27034_6_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram468_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram468_left : Option (Grid 12) := box27034_6_gram468_leftRows.map Grid.ofRows
private theorem box27034_6_gram468_left_eq : splitChild? row27034Orientation.signs box27034_6_gram468_run0 0 0 0 6 (183085206186909) false = box27034_6_gram468_left := by decide +kernel

private def box27034_6_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram468_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram468_right : Option (Grid 12) := box27034_6_gram468_rightRows.map Grid.ofRows
private theorem box27034_6_gram468_right_eq : splitChild? row27034Orientation.signs box27034_6_gram468_run0 0 0 0 6 (183085206186909) true = box27034_6_gram468_right := by decide +kernel

private def box27034_6_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram468_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_6_gram469_run0 : Option (Grid 12) := box27034_6_gram469_run0Rows.map Grid.ofRows
private theorem box27034_6_gram469_run0_eq : (box27034_6_gram468_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_6_gram469_run0 := by decide +kernel

private theorem box27034_6_gram469_run : box27034_6_gram468_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_6_gram469_run0 :=
  box27034_6_gram469_run0_eq

def box27034_6_gram469 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_6_gram469_checked : box27034_6_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram468_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram469_run (by decide +kernel)

private def box27034_6_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram468_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9634231b31063103210936461b021b0b260b160634061406120))).map Grid.toRows)
private def box27034_6_gram470_run0 : Option (Grid 12) := box27034_6_gram470_run0Rows.map Grid.ofRows
private theorem box27034_6_gram470_run0_eq : (box27034_6_gram468_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9634231b31063103210936461b021b0b260b160634061406120)) = box27034_6_gram470_run0 := by decide +kernel

private theorem box27034_6_gram470_run : box27034_6_gram468_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9634231b31063103210936461b021b0b260b160634061406120) = box27034_6_gram470_run0 :=
  box27034_6_gram470_run0_eq

def box27034_6_gram470 : Tree 12 := .close 16 0x6420429692b3b9634231b31063103210936461b021b0b260b160634061406120
private theorem box27034_6_gram470_checked : box27034_6_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram468_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram470_run (by decide +kernel)

def box27034_6_gram468 : Tree 12 := .split 2 0xb430b130 0 6 (183085206186909) box27034_6_gram469 box27034_6_gram470
private theorem box27034_6_gram468_checked : box27034_6_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram464_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram468_run box27034_6_gram468_left_eq box27034_6_gram468_right_eq box27034_6_gram469_checked box27034_6_gram470_checked

def box27034_6_gram464 : Tree 12 := .split 0 0x0 0 11 (135422079449005) box27034_6_gram465 box27034_6_gram468
private theorem box27034_6_gram464_checked : box27034_6_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram463_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram464_run box27034_6_gram464_left_eq box27034_6_gram464_right_eq box27034_6_gram465_checked box27034_6_gram468_checked

private def box27034_6_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram463_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460))).map Grid.toRows)
private def box27034_6_gram471_run0 : Option (Grid 12) := box27034_6_gram471_run0Rows.map Grid.ofRows
private theorem box27034_6_gram471_run0_eq : (box27034_6_gram463_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460)) = box27034_6_gram471_run0 := by decide +kernel

private theorem box27034_6_gram471_run : box27034_6_gram463_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460) = box27034_6_gram471_run0 :=
  box27034_6_gram471_run0_eq

def box27034_6_gram471 : Tree 12 := .close 8 0x2041423121b04260b140642042b6b460
private theorem box27034_6_gram471_checked : box27034_6_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram463_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram471_run (by decide +kernel)

def box27034_6_gram463 : Tree 12 := .split 5 0xb120421021b0b2606120 4 6 (-66641564686245) box27034_6_gram464 box27034_6_gram471
private theorem box27034_6_gram463_checked : box27034_6_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram457_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram463_run box27034_6_gram463_left_eq box27034_6_gram463_right_eq box27034_6_gram464_checked box27034_6_gram471_checked

def box27034_6_gram457 : Tree 12 := .split 1 0xb430 0 6 (159796477886776) box27034_6_gram458 box27034_6_gram463
private theorem box27034_6_gram457_checked : box27034_6_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram456_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram457_run box27034_6_gram457_left_eq box27034_6_gram457_right_eq box27034_6_gram458_checked box27034_6_gram463_checked

private def box27034_6_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram456_right.bind (run row27034Orientation.signs 4 0xb210b143b310b430))).map Grid.toRows)
private def box27034_6_gram472_run0 : Option (Grid 12) := box27034_6_gram472_run0Rows.map Grid.ofRows
private theorem box27034_6_gram472_run0_eq : (box27034_6_gram456_right.bind (run row27034Orientation.signs 4 0xb210b143b310b430)) = box27034_6_gram472_run0 := by decide +kernel

private theorem box27034_6_gram472_run : box27034_6_gram456_right.bind (run row27034Orientation.signs 4 0xb210b143b310b430) = box27034_6_gram472_run0 :=
  box27034_6_gram472_run0_eq

private def box27034_6_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram472_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram472_left : Option (Grid 12) := box27034_6_gram472_leftRows.map Grid.ofRows
private theorem box27034_6_gram472_left_eq : splitChild? row27034Orientation.signs box27034_6_gram472_run0 0 0 0 6 (159796477886776) false = box27034_6_gram472_left := by decide +kernel

private def box27034_6_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram472_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram472_right : Option (Grid 12) := box27034_6_gram472_rightRows.map Grid.ofRows
private theorem box27034_6_gram472_right_eq : splitChild? row27034Orientation.signs box27034_6_gram472_run0 0 0 0 6 (159796477886776) true = box27034_6_gram472_right := by decide +kernel

private def box27034_6_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram472_left.bind (run row27034Orientation.signs 10 0x63b861b086408430b21080b3b143b310b120b260))).map Grid.toRows)
private def box27034_6_gram473_run0 : Option (Grid 12) := box27034_6_gram473_run0Rows.map Grid.ofRows
private theorem box27034_6_gram473_run0_eq : (box27034_6_gram472_left.bind (run row27034Orientation.signs 10 0x63b861b086408430b21080b3b143b310b120b260)) = box27034_6_gram473_run0 := by decide +kernel

private theorem box27034_6_gram473_run : box27034_6_gram472_left.bind (run row27034Orientation.signs 10 0x63b861b086408430b21080b3b143b310b120b260) = box27034_6_gram473_run0 :=
  box27034_6_gram473_run0_eq

private def box27034_6_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram473_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram473_left : Option (Grid 12) := box27034_6_gram473_leftRows.map Grid.ofRows
private theorem box27034_6_gram473_left_eq : splitChild? row27034Orientation.signs box27034_6_gram473_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram473_left := by decide +kernel

private def box27034_6_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram473_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram473_right : Option (Grid 12) := box27034_6_gram473_rightRows.map Grid.ofRows
private theorem box27034_6_gram473_right_eq : splitChild? row27034Orientation.signs box27034_6_gram473_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram473_right := by decide +kernel

private theorem box27034_6_gram474_run : box27034_6_gram473_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram473_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram473_left

private def box27034_6_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram473_left 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram474_left : Option (Grid 12) := box27034_6_gram474_leftRows.map Grid.ofRows
private theorem box27034_6_gram474_left_eq : splitChild? row27034Orientation.signs box27034_6_gram473_left 0 0 0 11 (182723316141030) false = box27034_6_gram474_left := by decide +kernel

private def box27034_6_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram473_left 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram474_right : Option (Grid 12) := box27034_6_gram474_rightRows.map Grid.ofRows
private theorem box27034_6_gram474_right_eq : splitChild? row27034Orientation.signs box27034_6_gram473_left 0 0 0 11 (182723316141030) true = box27034_6_gram474_right := by decide +kernel

private def box27034_6_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram474_left.bind (run row27034Orientation.signs 11 0x432121b0426032402140b120b21042b6b260b430b130))).map Grid.toRows)
private def box27034_6_gram475_run0 : Option (Grid 12) := box27034_6_gram475_run0Rows.map Grid.ofRows
private theorem box27034_6_gram475_run0_eq : (box27034_6_gram474_left.bind (run row27034Orientation.signs 11 0x432121b0426032402140b120b21042b6b260b430b130)) = box27034_6_gram475_run0 := by decide +kernel

private theorem box27034_6_gram475_run : box27034_6_gram474_left.bind (run row27034Orientation.signs 11 0x432121b0426032402140b120b21042b6b260b430b130) = box27034_6_gram475_run0 :=
  box27034_6_gram475_run0_eq

def box27034_6_gram475 : Tree 12 := .close 11 0x432121b0426032402140b120b21042b6b260b430b130
private theorem box27034_6_gram475_checked : box27034_6_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram474_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram475_run (by decide +kernel)

private def box27034_6_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram474_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram476_run0 : Option (Grid 12) := box27034_6_gram476_run0Rows.map Grid.ofRows
private theorem box27034_6_gram476_run0_eq : (box27034_6_gram474_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram476_run0 := by decide +kernel

private theorem box27034_6_gram476_run : box27034_6_gram474_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram476_run0 :=
  box27034_6_gram476_run0_eq

def box27034_6_gram476 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram476_checked : box27034_6_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram474_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram476_run (by decide +kernel)

def box27034_6_gram474 : Tree 12 := .split 0 0x0 0 11 (182723316141030) box27034_6_gram475 box27034_6_gram476
private theorem box27034_6_gram474_checked : box27034_6_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram473_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram474_run box27034_6_gram474_left_eq box27034_6_gram474_right_eq box27034_6_gram475_checked box27034_6_gram476_checked

private def box27034_6_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram473_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340))).map Grid.toRows)
private def box27034_6_gram477_run0 : Option (Grid 12) := box27034_6_gram477_run0Rows.map Grid.ofRows
private theorem box27034_6_gram477_run0_eq : (box27034_6_gram473_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340)) = box27034_6_gram477_run0 := by decide +kernel

private theorem box27034_6_gram477_run : box27034_6_gram473_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340) = box27034_6_gram477_run0 :=
  box27034_6_gram477_run0_eq

def box27034_6_gram477 : Tree 12 := .close 10 0x32414231426021603240214042b6b46361436340
private theorem box27034_6_gram477_checked : box27034_6_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram473_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram477_run (by decide +kernel)

def box27034_6_gram473 : Tree 12 := .split 10 0x63b861b086408430b21080b3b143b310b120b260 4 6 (-66641564686245) box27034_6_gram474 box27034_6_gram477
private theorem box27034_6_gram473_checked : box27034_6_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram472_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram473_run box27034_6_gram473_left_eq box27034_6_gram473_right_eq box27034_6_gram474_checked box27034_6_gram477_checked

private def box27034_6_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram472_right.bind (run row27034Orientation.signs 14 0x432121b0b120b2104210321042b621b6b43161b021b0b120b2606120))).map Grid.toRows)
private def box27034_6_gram478_run0 : Option (Grid 12) := box27034_6_gram478_run0Rows.map Grid.ofRows
private theorem box27034_6_gram478_run0_eq : (box27034_6_gram472_right.bind (run row27034Orientation.signs 14 0x432121b0b120b2104210321042b621b6b43161b021b0b120b2606120)) = box27034_6_gram478_run0 := by decide +kernel

private theorem box27034_6_gram478_run : box27034_6_gram472_right.bind (run row27034Orientation.signs 14 0x432121b0b120b2104210321042b621b6b43161b021b0b120b2606120) = box27034_6_gram478_run0 :=
  box27034_6_gram478_run0_eq

def box27034_6_gram478 : Tree 12 := .close 14 0x432121b0b120b2104210321042b621b6b43161b021b0b120b2606120
private theorem box27034_6_gram478_checked : box27034_6_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram472_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram478_run (by decide +kernel)

def box27034_6_gram472 : Tree 12 := .split 4 0xb210b143b310b430 0 6 (159796477886776) box27034_6_gram473 box27034_6_gram478
private theorem box27034_6_gram472_checked : box27034_6_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram456_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram472_run box27034_6_gram472_left_eq box27034_6_gram472_right_eq box27034_6_gram473_checked box27034_6_gram478_checked

def box27034_6_gram456 : Tree 12 := .split 0 0x0 0 11 (159072697795018) box27034_6_gram457 box27034_6_gram472
private theorem box27034_6_gram456_checked : box27034_6_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram418_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram456_run box27034_6_gram456_left_eq box27034_6_gram456_right_eq box27034_6_gram457_checked box27034_6_gram472_checked

def box27034_6_gram418 : Tree 12 := .split 1 0x6120 4 6 (-113219021286511) box27034_6_gram419 box27034_6_gram456
theorem box27034_6_gram418_checked : box27034_6_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram418_run box27034_6_gram418_left_eq box27034_6_gram418_right_eq box27034_6_gram419_checked box27034_6_gram456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
