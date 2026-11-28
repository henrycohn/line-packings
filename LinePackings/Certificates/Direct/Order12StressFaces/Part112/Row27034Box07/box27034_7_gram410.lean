module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram338_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_7_gram410_run0 : Option (Grid 12) := box27034_7_gram410_run0Rows.map Grid.ofRows
private theorem box27034_7_gram410_run0_eq : (box27034_7_gram338_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram410_run0 := by decide +kernel

private theorem box27034_7_gram410_run : box27034_7_gram338_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram410_run0 :=
  box27034_7_gram410_run0_eq

private def box27034_7_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram410_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box27034_7_gram410_left : Option (Grid 12) := box27034_7_gram410_leftRows.map Grid.ofRows
private theorem box27034_7_gram410_left_eq : splitChild? row27034Orientation.signs box27034_7_gram410_run0 0 0 4 6 (-113944985933378) false = box27034_7_gram410_left := by decide +kernel

private def box27034_7_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram410_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box27034_7_gram410_right : Option (Grid 12) := box27034_7_gram410_rightRows.map Grid.ofRows
private theorem box27034_7_gram410_right_eq : splitChild? row27034Orientation.signs box27034_7_gram410_run0 0 0 4 6 (-113944985933378) true = box27034_7_gram410_right := by decide +kernel

private def box27034_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram410_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_7_gram411_run0 : Option (Grid 12) := box27034_7_gram411_run0Rows.map Grid.ofRows
private theorem box27034_7_gram411_run0_eq : (box27034_7_gram410_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_7_gram411_run0 := by decide +kernel

private theorem box27034_7_gram411_run : box27034_7_gram410_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_7_gram411_run0 :=
  box27034_7_gram411_run0_eq

private def box27034_7_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram411_run0 0 0 0 11 (159543174838146) false).map Grid.toRows)
private def box27034_7_gram411_left : Option (Grid 12) := box27034_7_gram411_leftRows.map Grid.ofRows
private theorem box27034_7_gram411_left_eq : splitChild? row27034Orientation.signs box27034_7_gram411_run0 0 0 0 11 (159543174838146) false = box27034_7_gram411_left := by decide +kernel

private def box27034_7_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram411_run0 0 0 0 11 (159543174838146) true).map Grid.toRows)
private def box27034_7_gram411_right : Option (Grid 12) := box27034_7_gram411_rightRows.map Grid.ofRows
private theorem box27034_7_gram411_right_eq : splitChild? row27034Orientation.signs box27034_7_gram411_run0 0 0 0 11 (159543174838146) true = box27034_7_gram411_right := by decide +kernel

private theorem box27034_7_gram412_run : box27034_7_gram411_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram411_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram411_left

private def box27034_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram411_left 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram412_left : Option (Grid 12) := box27034_7_gram412_leftRows.map Grid.ofRows
private theorem box27034_7_gram412_left_eq : splitChild? row27034Orientation.signs box27034_7_gram411_left 0 0 0 6 (160344178163677) false = box27034_7_gram412_left := by decide +kernel

private def box27034_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram411_left 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram412_right : Option (Grid 12) := box27034_7_gram412_rightRows.map Grid.ofRows
private theorem box27034_7_gram412_right_eq : splitChild? row27034Orientation.signs box27034_7_gram411_left 0 0 0 6 (160344178163677) true = box27034_7_gram412_right := by decide +kernel

private def box27034_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram412_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram413_run0 : Option (Grid 12) := box27034_7_gram413_run0Rows.map Grid.ofRows
private theorem box27034_7_gram413_run0_eq : (box27034_7_gram412_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram413_run0 := by decide +kernel

private theorem box27034_7_gram413_run : box27034_7_gram412_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram413_run0 :=
  box27034_7_gram413_run0_eq

private def box27034_7_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram413_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram413_left : Option (Grid 12) := box27034_7_gram413_leftRows.map Grid.ofRows
private theorem box27034_7_gram413_left_eq : splitChild? row27034Orientation.signs box27034_7_gram413_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram413_left := by decide +kernel

private def box27034_7_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram413_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram413_right : Option (Grid 12) := box27034_7_gram413_rightRows.map Grid.ofRows
private theorem box27034_7_gram413_right_eq : splitChild? row27034Orientation.signs box27034_7_gram413_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram413_right := by decide +kernel

private def box27034_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram413_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_7_gram414_run0 : Option (Grid 12) := box27034_7_gram414_run0Rows.map Grid.ofRows
private theorem box27034_7_gram414_run0_eq : (box27034_7_gram413_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_7_gram414_run0 := by decide +kernel

private theorem box27034_7_gram414_run : box27034_7_gram413_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_7_gram414_run0 :=
  box27034_7_gram414_run0_eq

private def box27034_7_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram414_run0 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram414_left : Option (Grid 12) := box27034_7_gram414_leftRows.map Grid.ofRows
private theorem box27034_7_gram414_left_eq : splitChild? row27034Orientation.signs box27034_7_gram414_run0 0 0 0 11 (135943077060231) false = box27034_7_gram414_left := by decide +kernel

private def box27034_7_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram414_run0 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram414_right : Option (Grid 12) := box27034_7_gram414_rightRows.map Grid.ofRows
private theorem box27034_7_gram414_right_eq : splitChild? row27034Orientation.signs box27034_7_gram414_run0 0 0 0 11 (135943077060231) true = box27034_7_gram414_right := by decide +kernel

private def box27034_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram414_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_7_gram415_run0 : Option (Grid 12) := box27034_7_gram415_run0Rows.map Grid.ofRows
private theorem box27034_7_gram415_run0_eq : (box27034_7_gram414_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_7_gram415_run0 := by decide +kernel

private theorem box27034_7_gram415_run : box27034_7_gram414_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_7_gram415_run0 :=
  box27034_7_gram415_run0_eq

private def box27034_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram415_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram415_left : Option (Grid 12) := box27034_7_gram415_leftRows.map Grid.ofRows
private theorem box27034_7_gram415_left_eq : splitChild? row27034Orientation.signs box27034_7_gram415_run0 0 0 0 6 (137144582048527) false = box27034_7_gram415_left := by decide +kernel

private def box27034_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram415_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram415_right : Option (Grid 12) := box27034_7_gram415_rightRows.map Grid.ofRows
private theorem box27034_7_gram415_right_eq : splitChild? row27034Orientation.signs box27034_7_gram415_run0 0 0 0 6 (137144582048527) true = box27034_7_gram415_right := by decide +kernel

private def box27034_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram415_left.bind (run row27034Orientation.signs 32 0x32403210429692b492b3b96342316321324021403210324142312140429692b3321042312140429692b3b9634231b410b310321021b0b1209364b26063406140))).map Grid.toRows)
private def box27034_7_gram416_run0 : Option (Grid 12) := box27034_7_gram416_run0Rows.map Grid.ofRows
private theorem box27034_7_gram416_run0_eq : (box27034_7_gram415_left.bind (run row27034Orientation.signs 32 0x32403210429692b492b3b96342316321324021403210324142312140429692b3321042312140429692b3b9634231b410b310321021b0b1209364b26063406140)) = box27034_7_gram416_run0 := by decide +kernel

private theorem box27034_7_gram416_run : box27034_7_gram415_left.bind (run row27034Orientation.signs 32 0x32403210429692b492b3b96342316321324021403210324142312140429692b3321042312140429692b3b9634231b410b310321021b0b1209364b26063406140) = box27034_7_gram416_run0 :=
  box27034_7_gram416_run0_eq

def box27034_7_gram416 : Tree 12 := .close 32 0x32403210429692b492b3b96342316321324021403210324142312140429692b3321042312140429692b3b9634231b410b310321021b0b1209364b26063406140
private theorem box27034_7_gram416_checked : box27034_7_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram415_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram416_run (by decide +kernel)

private def box27034_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram415_right.bind (run row27034Orientation.signs 21 0x432132403210429692b4b96342312140b410b31032104296936492b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_7_gram417_run0 : Option (Grid 12) := box27034_7_gram417_run0Rows.map Grid.ofRows
private theorem box27034_7_gram417_run0_eq : (box27034_7_gram415_right.bind (run row27034Orientation.signs 21 0x432132403210429692b4b96342312140b410b31032104296936492b3b963423121b0b260b16063406120)) = box27034_7_gram417_run0 := by decide +kernel

private theorem box27034_7_gram417_run : box27034_7_gram415_right.bind (run row27034Orientation.signs 21 0x432132403210429692b4b96342312140b410b31032104296936492b3b963423121b0b260b16063406120) = box27034_7_gram417_run0 :=
  box27034_7_gram417_run0_eq

def box27034_7_gram417 : Tree 12 := .close 21 0x432132403210429692b4b96342312140b410b31032104296936492b3b963423121b0b260b16063406120
private theorem box27034_7_gram417_checked : box27034_7_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram415_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram417_run (by decide +kernel)

def box27034_7_gram415 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (137144582048527) box27034_7_gram416 box27034_7_gram417
private theorem box27034_7_gram415_checked : box27034_7_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram414_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram415_run box27034_7_gram415_left_eq box27034_7_gram415_right_eq box27034_7_gram416_checked box27034_7_gram417_checked

private def box27034_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram414_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_7_gram418_run0 : Option (Grid 12) := box27034_7_gram418_run0Rows.map Grid.ofRows
private theorem box27034_7_gram418_run0_eq : (box27034_7_gram414_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_7_gram418_run0 := by decide +kernel

private theorem box27034_7_gram418_run : box27034_7_gram414_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_7_gram418_run0 :=
  box27034_7_gram418_run0_eq

private def box27034_7_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram418_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram418_left : Option (Grid 12) := box27034_7_gram418_leftRows.map Grid.ofRows
private theorem box27034_7_gram418_left_eq : splitChild? row27034Orientation.signs box27034_7_gram418_run0 0 0 0 6 (137144582048527) false = box27034_7_gram418_left := by decide +kernel

private def box27034_7_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram418_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram418_right : Option (Grid 12) := box27034_7_gram418_rightRows.map Grid.ofRows
private theorem box27034_7_gram418_right_eq : splitChild? row27034Orientation.signs box27034_7_gram418_run0 0 0 0 6 (137144582048527) true = box27034_7_gram418_right := by decide +kernel

private def box27034_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram418_left.bind (run row27034Orientation.signs 23 0x321032402140429692b4b963324142312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160))).map Grid.toRows)
private def box27034_7_gram419_run0 : Option (Grid 12) := box27034_7_gram419_run0Rows.map Grid.ofRows
private theorem box27034_7_gram419_run0_eq : (box27034_7_gram418_left.bind (run row27034Orientation.signs 23 0x321032402140429692b4b963324142312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160)) = box27034_7_gram419_run0 := by decide +kernel

private theorem box27034_7_gram419_run : box27034_7_gram418_left.bind (run row27034Orientation.signs 23 0x321032402140429692b4b963324142312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160) = box27034_7_gram419_run0 :=
  box27034_7_gram419_run0_eq

def box27034_7_gram419 : Tree 12 := .close 23 0x321032402140429692b4b963324142312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160
private theorem box27034_7_gram419_checked : box27034_7_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram418_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram419_run (by decide +kernel)

private def box27034_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram418_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_7_gram420_run0 : Option (Grid 12) := box27034_7_gram420_run0Rows.map Grid.ofRows
private theorem box27034_7_gram420_run0_eq : (box27034_7_gram418_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423121b0b260b16063406120)) = box27034_7_gram420_run0 := by decide +kernel

private theorem box27034_7_gram420_run : box27034_7_gram418_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423121b0b260b16063406120) = box27034_7_gram420_run0 :=
  box27034_7_gram420_run0_eq

def box27034_7_gram420 : Tree 12 := .close 18 0x324042303210429692b4324142312140b410429692b3b963423121b0b260b16063406120
private theorem box27034_7_gram420_checked : box27034_7_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram418_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram420_run (by decide +kernel)

def box27034_7_gram418 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (137144582048527) box27034_7_gram419 box27034_7_gram420
private theorem box27034_7_gram418_checked : box27034_7_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram414_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram418_run box27034_7_gram418_left_eq box27034_7_gram418_right_eq box27034_7_gram419_checked box27034_7_gram420_checked

def box27034_7_gram414 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (135943077060231) box27034_7_gram415 box27034_7_gram418
private theorem box27034_7_gram414_checked : box27034_7_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram413_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram414_run box27034_7_gram414_left_eq box27034_7_gram414_right_eq box27034_7_gram415_checked box27034_7_gram418_checked

private theorem box27034_7_gram421_run : box27034_7_gram413_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram413_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram413_right

private def box27034_7_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram413_right 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram421_left : Option (Grid 12) := box27034_7_gram421_leftRows.map Grid.ofRows
private theorem box27034_7_gram421_left_eq : splitChild? row27034Orientation.signs box27034_7_gram413_right 0 0 0 11 (135943077060231) false = box27034_7_gram421_left := by decide +kernel

private def box27034_7_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram413_right 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram421_right : Option (Grid 12) := box27034_7_gram421_rightRows.map Grid.ofRows
private theorem box27034_7_gram421_right_eq : splitChild? row27034Orientation.signs box27034_7_gram413_right 0 0 0 11 (135943077060231) true = box27034_7_gram421_right := by decide +kernel

private def box27034_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram421_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130))).map Grid.toRows)
private def box27034_7_gram422_run0 : Option (Grid 12) := box27034_7_gram422_run0Rows.map Grid.ofRows
private theorem box27034_7_gram422_run0_eq : (box27034_7_gram421_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130)) = box27034_7_gram422_run0 := by decide +kernel

private theorem box27034_7_gram422_run : box27034_7_gram421_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130) = box27034_7_gram422_run0 :=
  box27034_7_gram422_run0_eq

private def box27034_7_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram422_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram422_left : Option (Grid 12) := box27034_7_gram422_leftRows.map Grid.ofRows
private theorem box27034_7_gram422_left_eq : splitChild? row27034Orientation.signs box27034_7_gram422_run0 0 0 0 6 (137144582048527) false = box27034_7_gram422_left := by decide +kernel

private def box27034_7_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram422_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram422_right : Option (Grid 12) := box27034_7_gram422_rightRows.map Grid.ofRows
private theorem box27034_7_gram422_right_eq : splitChild? row27034Orientation.signs box27034_7_gram422_run0 0 0 0 6 (137144582048527) true = box27034_7_gram422_right := by decide +kernel

private def box27034_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram422_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_7_gram423_run0 : Option (Grid 12) := box27034_7_gram423_run0Rows.map Grid.ofRows
private theorem box27034_7_gram423_run0_eq : (box27034_7_gram422_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_7_gram423_run0 := by decide +kernel

private theorem box27034_7_gram423_run : box27034_7_gram422_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_7_gram423_run0 :=
  box27034_7_gram423_run0_eq

private def box27034_7_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram423_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram423_left : Option (Grid 12) := box27034_7_gram423_leftRows.map Grid.ofRows
private theorem box27034_7_gram423_left_eq : splitChild? row27034Orientation.signs box27034_7_gram423_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram423_left := by decide +kernel

private def box27034_7_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram423_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram423_right : Option (Grid 12) := box27034_7_gram423_rightRows.map Grid.ofRows
private theorem box27034_7_gram423_right_eq : splitChild? row27034Orientation.signs box27034_7_gram423_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram423_right := by decide +kernel

private def box27034_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram423_left.bind (run row27034Orientation.signs 15 0x6294926492b3b96342b0b4603240b410b310631093644260b16063406140))).map Grid.toRows)
private def box27034_7_gram424_run0 : Option (Grid 12) := box27034_7_gram424_run0Rows.map Grid.ofRows
private theorem box27034_7_gram424_run0_eq : (box27034_7_gram423_left.bind (run row27034Orientation.signs 15 0x6294926492b3b96342b0b4603240b410b310631093644260b16063406140)) = box27034_7_gram424_run0 := by decide +kernel

private theorem box27034_7_gram424_run : box27034_7_gram423_left.bind (run row27034Orientation.signs 15 0x6294926492b3b96342b0b4603240b410b310631093644260b16063406140) = box27034_7_gram424_run0 :=
  box27034_7_gram424_run0_eq

def box27034_7_gram424 : Tree 12 := .close 15 0x6294926492b3b96342b0b4603240b410b310631093644260b16063406140
private theorem box27034_7_gram424_checked : box27034_7_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram423_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram424_run (by decide +kernel)

private def box27034_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram423_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_7_gram425_run0 : Option (Grid 12) := box27034_7_gram425_run0Rows.map Grid.ofRows
private theorem box27034_7_gram425_run0_eq : (box27034_7_gram423_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_7_gram425_run0 := by decide +kernel

private theorem box27034_7_gram425_run : box27034_7_gram423_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_7_gram425_run0 :=
  box27034_7_gram425_run0_eq

def box27034_7_gram425 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_7_gram425_checked : box27034_7_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram425_run (by decide +kernel)

def box27034_7_gram423 : Tree 12 := .split 3 0x631061b0b260 4 6 (-137144582048528) box27034_7_gram424 box27034_7_gram425
private theorem box27034_7_gram423_checked : box27034_7_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram423_run box27034_7_gram423_left_eq box27034_7_gram423_right_eq box27034_7_gram424_checked box27034_7_gram425_checked

private def box27034_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram422_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936421b0b2604260b160634061406120))).map Grid.toRows)
private def box27034_7_gram426_run0 : Option (Grid 12) := box27034_7_gram426_run0Rows.map Grid.ofRows
private theorem box27034_7_gram426_run0_eq : (box27034_7_gram422_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936421b0b2604260b160634061406120)) = box27034_7_gram426_run0 := by decide +kernel

private theorem box27034_7_gram426_run : box27034_7_gram422_right.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936421b0b2604260b160634061406120) = box27034_7_gram426_run0 :=
  box27034_7_gram426_run0_eq

def box27034_7_gram426 : Tree 12 := .close 16 0x6420429692b3b9636340b31063103210936421b0b2604260b160634061406120
private theorem box27034_7_gram426_checked : box27034_7_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram422_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram426_run (by decide +kernel)

def box27034_7_gram422 : Tree 12 := .split 6 0x42314210321021b0b430b130 0 6 (137144582048527) box27034_7_gram423 box27034_7_gram426
private theorem box27034_7_gram422_checked : box27034_7_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram421_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram422_run box27034_7_gram422_left_eq box27034_7_gram422_right_eq box27034_7_gram423_checked box27034_7_gram426_checked

private def box27034_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram421_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120))).map Grid.toRows)
private def box27034_7_gram427_run0 : Option (Grid 12) := box27034_7_gram427_run0Rows.map Grid.ofRows
private theorem box27034_7_gram427_run0_eq : (box27034_7_gram421_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120)) = box27034_7_gram427_run0 := by decide +kernel

private theorem box27034_7_gram427_run : box27034_7_gram421_right.bind (run row27034Orientation.signs 9 0x4231b3104210321061b021b0b430b130b120) = box27034_7_gram427_run0 :=
  box27034_7_gram427_run0_eq

private def box27034_7_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram427_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram427_left : Option (Grid 12) := box27034_7_gram427_leftRows.map Grid.ofRows
private theorem box27034_7_gram427_left_eq : splitChild? row27034Orientation.signs box27034_7_gram427_run0 0 0 0 6 (137144582048527) false = box27034_7_gram427_left := by decide +kernel

private def box27034_7_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram427_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram427_right : Option (Grid 12) := box27034_7_gram427_rightRows.map Grid.ofRows
private theorem box27034_7_gram427_right_eq : splitChild? row27034Orientation.signs box27034_7_gram427_run0 0 0 0 6 (137144582048527) true = box27034_7_gram427_right := by decide +kernel

private def box27034_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram427_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_7_gram428_run0 : Option (Grid 12) := box27034_7_gram428_run0Rows.map Grid.ofRows
private theorem box27034_7_gram428_run0_eq : (box27034_7_gram427_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_7_gram428_run0 := by decide +kernel

private theorem box27034_7_gram428_run : box27034_7_gram427_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_7_gram428_run0 :=
  box27034_7_gram428_run0_eq

def box27034_7_gram428 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_7_gram428_checked : box27034_7_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram427_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram428_run (by decide +kernel)

private def box27034_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram427_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96342b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120))).map Grid.toRows)
private def box27034_7_gram429_run0 : Option (Grid 12) := box27034_7_gram429_run0Rows.map Grid.ofRows
private theorem box27034_7_gram429_run0_eq : (box27034_7_gram427_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96342b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120)) = box27034_7_gram429_run0 := by decide +kernel

private theorem box27034_7_gram429_run : box27034_7_gram427_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96342b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120) = box27034_7_gram429_run0 :=
  box27034_7_gram429_run0_eq

def box27034_7_gram429 : Tree 12 := .close 19 0xb294b96492b3b96342b0b460b410b3106310321093b4b964b43121b0b2604260b16061406120
private theorem box27034_7_gram429_checked : box27034_7_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram429_run (by decide +kernel)

def box27034_7_gram427 : Tree 12 := .split 9 0x4231b3104210321061b021b0b430b130b120 0 6 (137144582048527) box27034_7_gram428 box27034_7_gram429
private theorem box27034_7_gram427_checked : box27034_7_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram421_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram427_run box27034_7_gram427_left_eq box27034_7_gram427_right_eq box27034_7_gram428_checked box27034_7_gram429_checked

def box27034_7_gram421 : Tree 12 := .split 0 0x0 0 11 (135943077060231) box27034_7_gram422 box27034_7_gram427
private theorem box27034_7_gram421_checked : box27034_7_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram413_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram421_run box27034_7_gram421_left_eq box27034_7_gram421_right_eq box27034_7_gram422_checked box27034_7_gram427_checked

def box27034_7_gram413 : Tree 12 := .split 1 0xb260 4 6 (-160344178163677) box27034_7_gram414 box27034_7_gram421
private theorem box27034_7_gram413_checked : box27034_7_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram412_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram413_run box27034_7_gram413_left_eq box27034_7_gram413_right_eq box27034_7_gram414_checked box27034_7_gram421_checked

private def box27034_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram412_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_7_gram430_run0 : Option (Grid 12) := box27034_7_gram430_run0Rows.map Grid.ofRows
private theorem box27034_7_gram430_run0_eq : (box27034_7_gram412_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_7_gram430_run0 := by decide +kernel

private theorem box27034_7_gram430_run : box27034_7_gram412_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_7_gram430_run0 :=
  box27034_7_gram430_run0_eq

private def box27034_7_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram430_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram430_left : Option (Grid 12) := box27034_7_gram430_leftRows.map Grid.ofRows
private theorem box27034_7_gram430_left_eq : splitChild? row27034Orientation.signs box27034_7_gram430_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram430_left := by decide +kernel

private def box27034_7_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram430_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram430_right : Option (Grid 12) := box27034_7_gram430_rightRows.map Grid.ofRows
private theorem box27034_7_gram430_right_eq : splitChild? row27034Orientation.signs box27034_7_gram430_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram430_right := by decide +kernel

private def box27034_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram430_left.bind (run row27034Orientation.signs 32 0x324042303210429692b3b96332416431b260634061402140b31032106431423160316340614021402130b12042963296936492b3b9636431b310631032109364643142316031b26021606140b120631032106031b260216061406031639442616140))).map Grid.toRows)
private def box27034_7_gram431_run0 : Option (Grid 12) := box27034_7_gram431_run0Rows.map Grid.ofRows
private theorem box27034_7_gram431_run0_eq : (box27034_7_gram430_left.bind (run row27034Orientation.signs 32 0x324042303210429692b3b96332416431b260634061402140b31032106431423160316340614021402130b12042963296936492b3b9636431b310631032109364643142316031b26021606140b120631032106031b260216061406031639442616140)) = box27034_7_gram431_run0 := by decide +kernel

private def box27034_7_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram431_run0.bind (run row27034Orientation.signs 17 0x324042303210429692b3b96332416431b260634061402140b3103210643142316031))).map Grid.toRows)
private def box27034_7_gram431_run32 : Option (Grid 12) := box27034_7_gram431_run32Rows.map Grid.ofRows
private theorem box27034_7_gram431_run32_eq : (box27034_7_gram431_run0.bind (run row27034Orientation.signs 17 0x324042303210429692b3b96332416431b260634061402140b3103210643142316031)) = box27034_7_gram431_run32 := by decide +kernel

private theorem box27034_7_gram431_run : box27034_7_gram430_left.bind (run row27034Orientation.signs 49 0x324042303210429692b3b96332416431b260634061402140b31032106431423160316340614021402130b12042963296936492b3b9636431b310631032109364643142316031b26021606140b120631032106031b260216061406031639442616140) = box27034_7_gram431_run32 :=
  run_from_eq row27034Orientation.signs 32 17 0x324042303210429692b3b96332416431b260634061402140b31032106431423160316340614021402130b12042963296936492b3b9636431b310631032109364643142316031b26021606140b120631032106031b260216061406031639442616140 box27034_7_gram431_run0_eq (box27034_7_gram431_run32_eq)

def box27034_7_gram431 : Tree 12 := .close 49 0x324042303210429692b3b96332416431b260634061402140b31032106431423160316340614021402130b12042963296936492b3b9636431b310631032109364643142316031b26021606140b120631032106031b260216061406031639442616140
private theorem box27034_7_gram431_checked : box27034_7_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram431_run (by decide +kernel)

private def box27034_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram430_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_7_gram432_run0 : Option (Grid 12) := box27034_7_gram432_run0Rows.map Grid.ofRows
private theorem box27034_7_gram432_run0_eq : (box27034_7_gram430_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_7_gram432_run0 := by decide +kernel

private theorem box27034_7_gram432_run : box27034_7_gram430_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_7_gram432_run0 :=
  box27034_7_gram432_run0_eq

private def box27034_7_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram432_run0 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram432_left : Option (Grid 12) := box27034_7_gram432_leftRows.map Grid.ofRows
private theorem box27034_7_gram432_left_eq : splitChild? row27034Orientation.signs box27034_7_gram432_run0 0 0 0 11 (135943077060231) false = box27034_7_gram432_left := by decide +kernel

private def box27034_7_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram432_run0 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram432_right : Option (Grid 12) := box27034_7_gram432_rightRows.map Grid.ofRows
private theorem box27034_7_gram432_right_eq : splitChild? row27034Orientation.signs box27034_7_gram432_run0 0 0 0 11 (135943077060231) true = box27034_7_gram432_right := by decide +kernel

private def box27034_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram432_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_7_gram433_run0 : Option (Grid 12) := box27034_7_gram433_run0Rows.map Grid.ofRows
private theorem box27034_7_gram433_run0_eq : (box27034_7_gram432_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_7_gram433_run0 := by decide +kernel

private theorem box27034_7_gram433_run : box27034_7_gram432_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_7_gram433_run0 :=
  box27034_7_gram433_run0_eq

private def box27034_7_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram433_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram433_left : Option (Grid 12) := box27034_7_gram433_leftRows.map Grid.ofRows
private theorem box27034_7_gram433_left_eq : splitChild? row27034Orientation.signs box27034_7_gram433_run0 0 0 0 6 (183543774278826) false = box27034_7_gram433_left := by decide +kernel

private def box27034_7_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram433_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram433_right : Option (Grid 12) := box27034_7_gram433_rightRows.map Grid.ofRows
private theorem box27034_7_gram433_right_eq : splitChild? row27034Orientation.signs box27034_7_gram433_run0 0 0 0 6 (183543774278826) true = box27034_7_gram433_right := by decide +kernel

private def box27034_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram433_left.bind (run row27034Orientation.signs 9 0x4231b3103210936432b021b0b260b1606340))).map Grid.toRows)
private def box27034_7_gram434_run0 : Option (Grid 12) := box27034_7_gram434_run0Rows.map Grid.ofRows
private theorem box27034_7_gram434_run0_eq : (box27034_7_gram433_left.bind (run row27034Orientation.signs 9 0x4231b3103210936432b021b0b260b1606340)) = box27034_7_gram434_run0 := by decide +kernel

private theorem box27034_7_gram434_run : box27034_7_gram433_left.bind (run row27034Orientation.signs 9 0x4231b3103210936432b021b0b260b1606340) = box27034_7_gram434_run0 :=
  box27034_7_gram434_run0_eq

private def box27034_7_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram434_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram434_left : Option (Grid 12) := box27034_7_gram434_leftRows.map Grid.ofRows
private theorem box27034_7_gram434_left_eq : splitChild? row27034Orientation.signs box27034_7_gram434_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram434_left := by decide +kernel

private def box27034_7_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram434_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram434_right : Option (Grid 12) := box27034_7_gram434_rightRows.map Grid.ofRows
private theorem box27034_7_gram434_right_eq : splitChild? row27034Orientation.signs box27034_7_gram434_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram434_right := by decide +kernel

private def box27034_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram434_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_7_gram435_run0 : Option (Grid 12) := box27034_7_gram435_run0Rows.map Grid.ofRows
private theorem box27034_7_gram435_run0_eq : (box27034_7_gram434_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_7_gram435_run0 := by decide +kernel

private theorem box27034_7_gram435_run : box27034_7_gram434_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_7_gram435_run0 :=
  box27034_7_gram435_run0_eq

def box27034_7_gram435 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_7_gram435_checked : box27034_7_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram434_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram435_run (by decide +kernel)

private def box27034_7_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram434_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340))).map Grid.toRows)
private def box27034_7_gram436_run0 : Option (Grid 12) := box27034_7_gram436_run0Rows.map Grid.ofRows
private theorem box27034_7_gram436_run0_eq : (box27034_7_gram434_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340)) = box27034_7_gram436_run0 := by decide +kernel

private theorem box27034_7_gram436_run : box27034_7_gram434_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340) = box27034_7_gram436_run0 :=
  box27034_7_gram436_run0_eq

def box27034_7_gram436 : Tree 12 := .close 5 0x429692b3b96342606340
private theorem box27034_7_gram436_checked : box27034_7_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram434_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram436_run (by decide +kernel)

def box27034_7_gram434 : Tree 12 := .split 9 0x4231b3103210936432b021b0b260b1606340 4 6 (-137144582048528) box27034_7_gram435 box27034_7_gram436
private theorem box27034_7_gram434_checked : box27034_7_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram433_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram434_run box27034_7_gram434_left_eq box27034_7_gram434_right_eq box27034_7_gram435_checked box27034_7_gram436_checked

private def box27034_7_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram433_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_7_gram437_run0 : Option (Grid 12) := box27034_7_gram437_run0Rows.map Grid.ofRows
private theorem box27034_7_gram437_run0_eq : (box27034_7_gram433_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120)) = box27034_7_gram437_run0 := by decide +kernel

private theorem box27034_7_gram437_run : box27034_7_gram433_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120) = box27034_7_gram437_run0 :=
  box27034_7_gram437_run0_eq

def box27034_7_gram437 : Tree 12 := .close 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120
private theorem box27034_7_gram437_checked : box27034_7_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram433_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram437_run (by decide +kernel)

def box27034_7_gram433 : Tree 12 := .split 2 0xb430b130 0 6 (183543774278826) box27034_7_gram434 box27034_7_gram437
private theorem box27034_7_gram433_checked : box27034_7_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram432_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram433_run box27034_7_gram433_left_eq box27034_7_gram433_right_eq box27034_7_gram434_checked box27034_7_gram437_checked

private def box27034_7_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram432_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_7_gram438_run0 : Option (Grid 12) := box27034_7_gram438_run0Rows.map Grid.ofRows
private theorem box27034_7_gram438_run0_eq : (box27034_7_gram432_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130)) = box27034_7_gram438_run0 := by decide +kernel

private theorem box27034_7_gram438_run : box27034_7_gram432_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130) = box27034_7_gram438_run0 :=
  box27034_7_gram438_run0_eq

def box27034_7_gram438 : Tree 12 := .close 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130
private theorem box27034_7_gram438_checked : box27034_7_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram432_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram438_run (by decide +kernel)

def box27034_7_gram432 : Tree 12 := .split 2 0x93646340 0 11 (135943077060231) box27034_7_gram433 box27034_7_gram438
private theorem box27034_7_gram432_checked : box27034_7_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram430_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram432_run box27034_7_gram432_left_eq box27034_7_gram432_right_eq box27034_7_gram433_checked box27034_7_gram438_checked

def box27034_7_gram430 : Tree 12 := .split 3 0x426161406120 4 6 (-160344178163677) box27034_7_gram431 box27034_7_gram432
private theorem box27034_7_gram430_checked : box27034_7_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram412_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram430_run box27034_7_gram430_left_eq box27034_7_gram430_right_eq box27034_7_gram431_checked box27034_7_gram432_checked

def box27034_7_gram412 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box27034_7_gram413 box27034_7_gram430
private theorem box27034_7_gram412_checked : box27034_7_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram412_run box27034_7_gram412_left_eq box27034_7_gram412_right_eq box27034_7_gram413_checked box27034_7_gram430_checked

private def box27034_7_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram411_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_7_gram439_run0 : Option (Grid 12) := box27034_7_gram439_run0Rows.map Grid.ofRows
private theorem box27034_7_gram439_run0_eq : (box27034_7_gram411_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_7_gram439_run0 := by decide +kernel

private theorem box27034_7_gram439_run : box27034_7_gram411_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_7_gram439_run0 :=
  box27034_7_gram439_run0_eq

private def box27034_7_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram439_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram439_left : Option (Grid 12) := box27034_7_gram439_leftRows.map Grid.ofRows
private theorem box27034_7_gram439_left_eq : splitChild? row27034Orientation.signs box27034_7_gram439_run0 0 0 0 6 (160344178163677) false = box27034_7_gram439_left := by decide +kernel

private def box27034_7_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram439_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram439_right : Option (Grid 12) := box27034_7_gram439_rightRows.map Grid.ofRows
private theorem box27034_7_gram439_right_eq : splitChild? row27034Orientation.signs box27034_7_gram439_run0 0 0 0 6 (160344178163677) true = box27034_7_gram439_right := by decide +kernel

private def box27034_7_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram439_left.bind (run row27034Orientation.signs 2 0xb120b260))).map Grid.toRows)
private def box27034_7_gram440_run0 : Option (Grid 12) := box27034_7_gram440_run0Rows.map Grid.ofRows
private theorem box27034_7_gram440_run0_eq : (box27034_7_gram439_left.bind (run row27034Orientation.signs 2 0xb120b260)) = box27034_7_gram440_run0 := by decide +kernel

private theorem box27034_7_gram440_run : box27034_7_gram439_left.bind (run row27034Orientation.signs 2 0xb120b260) = box27034_7_gram440_run0 :=
  box27034_7_gram440_run0_eq

private def box27034_7_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram440_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram440_left : Option (Grid 12) := box27034_7_gram440_leftRows.map Grid.ofRows
private theorem box27034_7_gram440_left_eq : splitChild? row27034Orientation.signs box27034_7_gram440_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram440_left := by decide +kernel

private def box27034_7_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram440_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram440_right : Option (Grid 12) := box27034_7_gram440_rightRows.map Grid.ofRows
private theorem box27034_7_gram440_right_eq : splitChild? row27034Orientation.signs box27034_7_gram440_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram440_right := by decide +kernel

private def box27034_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram440_left.bind (run row27034Orientation.signs 3 0x639493646340))).map Grid.toRows)
private def box27034_7_gram441_run0 : Option (Grid 12) := box27034_7_gram441_run0Rows.map Grid.ofRows
private theorem box27034_7_gram441_run0_eq : (box27034_7_gram440_left.bind (run row27034Orientation.signs 3 0x639493646340)) = box27034_7_gram441_run0 := by decide +kernel

private theorem box27034_7_gram441_run : box27034_7_gram440_left.bind (run row27034Orientation.signs 3 0x639493646340) = box27034_7_gram441_run0 :=
  box27034_7_gram441_run0_eq

private def box27034_7_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram441_run0 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram441_left : Option (Grid 12) := box27034_7_gram441_leftRows.map Grid.ofRows
private theorem box27034_7_gram441_left_eq : splitChild? row27034Orientation.signs box27034_7_gram441_run0 0 0 0 11 (183143272616061) false = box27034_7_gram441_left := by decide +kernel

private def box27034_7_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram441_run0 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram441_right : Option (Grid 12) := box27034_7_gram441_rightRows.map Grid.ofRows
private theorem box27034_7_gram441_right_eq : splitChild? row27034Orientation.signs box27034_7_gram441_run0 0 0 0 11 (183143272616061) true = box27034_7_gram441_right := by decide +kernel

private def box27034_7_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram441_left.bind (run row27034Orientation.signs 26 0x3120324042303210429692b3324121403210429692b3b963214093b4b9634231b410b310321042b621b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_7_gram442_run0 : Option (Grid 12) := box27034_7_gram442_run0Rows.map Grid.ofRows
private theorem box27034_7_gram442_run0_eq : (box27034_7_gram441_left.bind (run row27034Orientation.signs 26 0x3120324042303210429692b3324121403210429692b3b963214093b4b9634231b410b310321042b621b0b120b210b260b430b130)) = box27034_7_gram442_run0 := by decide +kernel

private theorem box27034_7_gram442_run : box27034_7_gram441_left.bind (run row27034Orientation.signs 26 0x3120324042303210429692b3324121403210429692b3b963214093b4b9634231b410b310321042b621b0b120b210b260b430b130) = box27034_7_gram442_run0 :=
  box27034_7_gram442_run0_eq

def box27034_7_gram442 : Tree 12 := .close 26 0x3120324042303210429692b3324121403210429692b3b963214093b4b9634231b410b310321042b621b0b120b210b260b430b130
private theorem box27034_7_gram442_checked : box27034_7_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram441_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram442_run (by decide +kernel)

private def box27034_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram441_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram443_run0 : Option (Grid 12) := box27034_7_gram443_run0Rows.map Grid.ofRows
private theorem box27034_7_gram443_run0_eq : (box27034_7_gram441_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram443_run0 := by decide +kernel

private theorem box27034_7_gram443_run : box27034_7_gram441_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram443_run0 :=
  box27034_7_gram443_run0_eq

def box27034_7_gram443 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram443_checked : box27034_7_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram441_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram443_run (by decide +kernel)

def box27034_7_gram441 : Tree 12 := .split 3 0x639493646340 0 11 (183143272616061) box27034_7_gram442 box27034_7_gram443
private theorem box27034_7_gram441_checked : box27034_7_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram440_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram441_run box27034_7_gram441_left_eq box27034_7_gram441_right_eq box27034_7_gram442_checked box27034_7_gram443_checked

private theorem box27034_7_gram444_run : box27034_7_gram440_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram440_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram440_right

private def box27034_7_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram440_right 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram444_left : Option (Grid 12) := box27034_7_gram444_leftRows.map Grid.ofRows
private theorem box27034_7_gram444_left_eq : splitChild? row27034Orientation.signs box27034_7_gram440_right 0 0 0 11 (183143272616061) false = box27034_7_gram444_left := by decide +kernel

private def box27034_7_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram440_right 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram444_right : Option (Grid 12) := box27034_7_gram444_rightRows.map Grid.ofRows
private theorem box27034_7_gram444_right_eq : splitChild? row27034Orientation.signs box27034_7_gram440_right 0 0 0 11 (183143272616061) true = box27034_7_gram444_right := by decide +kernel

private def box27034_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram444_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410))).map Grid.toRows)
private def box27034_7_gram445_run0 : Option (Grid 12) := box27034_7_gram445_run0Rows.map Grid.ofRows
private theorem box27034_7_gram445_run0_eq : (box27034_7_gram444_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410)) = box27034_7_gram445_run0 := by decide +kernel

private theorem box27034_7_gram445_run : box27034_7_gram444_left.bind (run row27034Orientation.signs 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410) = box27034_7_gram445_run0 :=
  box27034_7_gram445_run0_eq

def box27034_7_gram445 : Tree 12 := .close 15 0x40323241423121b03240b120b2104210321042b6b14321b0b460b260b410
private theorem box27034_7_gram445_checked : box27034_7_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram444_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram445_run (by decide +kernel)

private def box27034_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram444_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram446_run0 : Option (Grid 12) := box27034_7_gram446_run0Rows.map Grid.ofRows
private theorem box27034_7_gram446_run0_eq : (box27034_7_gram444_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram446_run0 := by decide +kernel

private theorem box27034_7_gram446_run : box27034_7_gram444_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram446_run0 :=
  box27034_7_gram446_run0_eq

def box27034_7_gram446 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram446_checked : box27034_7_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram444_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram446_run (by decide +kernel)

def box27034_7_gram444 : Tree 12 := .split 0 0x0 0 11 (183143272616061) box27034_7_gram445 box27034_7_gram446
private theorem box27034_7_gram444_checked : box27034_7_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram440_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram444_run box27034_7_gram444_left_eq box27034_7_gram444_right_eq box27034_7_gram445_checked box27034_7_gram446_checked

def box27034_7_gram440 : Tree 12 := .split 2 0xb120b260 4 6 (-160344178163677) box27034_7_gram441 box27034_7_gram444
private theorem box27034_7_gram440_checked : box27034_7_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram439_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram440_run box27034_7_gram440_left_eq box27034_7_gram440_right_eq box27034_7_gram441_checked box27034_7_gram444_checked

private def box27034_7_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram439_right.bind (run row27034Orientation.signs 7 0xb031b160612021b6b16061406120))).map Grid.toRows)
private def box27034_7_gram447_run0 : Option (Grid 12) := box27034_7_gram447_run0Rows.map Grid.ofRows
private theorem box27034_7_gram447_run0_eq : (box27034_7_gram439_right.bind (run row27034Orientation.signs 7 0xb031b160612021b6b16061406120)) = box27034_7_gram447_run0 := by decide +kernel

private theorem box27034_7_gram447_run : box27034_7_gram439_right.bind (run row27034Orientation.signs 7 0xb031b160612021b6b16061406120) = box27034_7_gram447_run0 :=
  box27034_7_gram447_run0_eq

def box27034_7_gram447 : Tree 12 := .close 7 0xb031b160612021b6b16061406120
private theorem box27034_7_gram447_checked : box27034_7_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram447_run (by decide +kernel)

def box27034_7_gram439 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (160344178163677) box27034_7_gram440 box27034_7_gram447
private theorem box27034_7_gram439_checked : box27034_7_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram411_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram439_run box27034_7_gram439_left_eq box27034_7_gram439_right_eq box27034_7_gram440_checked box27034_7_gram447_checked

def box27034_7_gram411 : Tree 12 := .split 1 0x6394 0 11 (159543174838146) box27034_7_gram412 box27034_7_gram439
private theorem box27034_7_gram411_checked : box27034_7_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram410_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram411_run box27034_7_gram411_left_eq box27034_7_gram411_right_eq box27034_7_gram412_checked box27034_7_gram439_checked

private theorem box27034_7_gram448_run : box27034_7_gram410_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram410_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram410_right

private def box27034_7_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram410_right 0 0 0 11 (159543174838146) false).map Grid.toRows)
private def box27034_7_gram448_left : Option (Grid 12) := box27034_7_gram448_leftRows.map Grid.ofRows
private theorem box27034_7_gram448_left_eq : splitChild? row27034Orientation.signs box27034_7_gram410_right 0 0 0 11 (159543174838146) false = box27034_7_gram448_left := by decide +kernel

private def box27034_7_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram410_right 0 0 0 11 (159543174838146) true).map Grid.toRows)
private def box27034_7_gram448_right : Option (Grid 12) := box27034_7_gram448_rightRows.map Grid.ofRows
private theorem box27034_7_gram448_right_eq : splitChild? row27034Orientation.signs box27034_7_gram410_right 0 0 0 11 (159543174838146) true = box27034_7_gram448_right := by decide +kernel

private def box27034_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram448_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_7_gram449_run0 : Option (Grid 12) := box27034_7_gram449_run0Rows.map Grid.ofRows
private theorem box27034_7_gram449_run0_eq : (box27034_7_gram448_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_7_gram449_run0 := by decide +kernel

private theorem box27034_7_gram449_run : box27034_7_gram448_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_7_gram449_run0 :=
  box27034_7_gram449_run0_eq

private def box27034_7_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram449_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram449_left : Option (Grid 12) := box27034_7_gram449_leftRows.map Grid.ofRows
private theorem box27034_7_gram449_left_eq : splitChild? row27034Orientation.signs box27034_7_gram449_run0 0 0 0 6 (160344178163677) false = box27034_7_gram449_left := by decide +kernel

private def box27034_7_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram449_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram449_right : Option (Grid 12) := box27034_7_gram449_rightRows.map Grid.ofRows
private theorem box27034_7_gram449_right_eq : splitChild? row27034Orientation.signs box27034_7_gram449_run0 0 0 0 6 (160344178163677) true = box27034_7_gram449_right := by decide +kernel

private def box27034_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram449_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260))).map Grid.toRows)
private def box27034_7_gram450_run0 : Option (Grid 12) := box27034_7_gram450_run0Rows.map Grid.ofRows
private theorem box27034_7_gram450_run0_eq : (box27034_7_gram449_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260)) = box27034_7_gram450_run0 := by decide +kernel

private theorem box27034_7_gram450_run : box27034_7_gram449_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260) = box27034_7_gram450_run0 :=
  box27034_7_gram450_run0_eq

private def box27034_7_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram450_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram450_left : Option (Grid 12) := box27034_7_gram450_leftRows.map Grid.ofRows
private theorem box27034_7_gram450_left_eq : splitChild? row27034Orientation.signs box27034_7_gram450_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram450_left := by decide +kernel

private def box27034_7_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram450_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram450_right : Option (Grid 12) := box27034_7_gram450_rightRows.map Grid.ofRows
private theorem box27034_7_gram450_right_eq : splitChild? row27034Orientation.signs box27034_7_gram450_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram450_right := by decide +kernel

private def box27034_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram450_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_7_gram451_run0 : Option (Grid 12) := box27034_7_gram451_run0Rows.map Grid.ofRows
private theorem box27034_7_gram451_run0_eq : (box27034_7_gram450_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_7_gram451_run0 := by decide +kernel

private theorem box27034_7_gram451_run : box27034_7_gram450_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_7_gram451_run0 :=
  box27034_7_gram451_run0_eq

private def box27034_7_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram451_run0 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram451_left : Option (Grid 12) := box27034_7_gram451_leftRows.map Grid.ofRows
private theorem box27034_7_gram451_left_eq : splitChild? row27034Orientation.signs box27034_7_gram451_run0 0 0 0 11 (135943077060231) false = box27034_7_gram451_left := by decide +kernel

private def box27034_7_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram451_run0 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram451_right : Option (Grid 12) := box27034_7_gram451_rightRows.map Grid.ofRows
private theorem box27034_7_gram451_right_eq : splitChild? row27034Orientation.signs box27034_7_gram451_run0 0 0 0 11 (135943077060231) true = box27034_7_gram451_right := by decide +kernel

private def box27034_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram451_left.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310))).map Grid.toRows)
private def box27034_7_gram452_run0 : Option (Grid 12) := box27034_7_gram452_run0Rows.map Grid.ofRows
private theorem box27034_7_gram452_run0_eq : (box27034_7_gram451_left.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310)) = box27034_7_gram452_run0 := by decide +kernel

private theorem box27034_7_gram452_run : box27034_7_gram451_left.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310) = box27034_7_gram452_run0 :=
  box27034_7_gram452_run0_eq

def box27034_7_gram452 : Tree 12 := .close 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310
private theorem box27034_7_gram452_checked : box27034_7_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram452_run (by decide +kernel)

private def box27034_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram451_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310))).map Grid.toRows)
private def box27034_7_gram453_run0 : Option (Grid 12) := box27034_7_gram453_run0Rows.map Grid.ofRows
private theorem box27034_7_gram453_run0_eq : (box27034_7_gram451_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310)) = box27034_7_gram453_run0 := by decide +kernel

private theorem box27034_7_gram453_run : box27034_7_gram451_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310) = box27034_7_gram453_run0 :=
  box27034_7_gram453_run0_eq

def box27034_7_gram453 : Tree 12 := .close 19 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b120b310
private theorem box27034_7_gram453_checked : box27034_7_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram453_run (by decide +kernel)

def box27034_7_gram451 : Tree 12 := .split 1 0x6340 0 11 (135943077060231) box27034_7_gram452 box27034_7_gram453
private theorem box27034_7_gram451_checked : box27034_7_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram451_run box27034_7_gram451_left_eq box27034_7_gram451_right_eq box27034_7_gram452_checked box27034_7_gram453_checked

private def box27034_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram450_right.bind (run row27034Orientation.signs 8 0x3241423121b04260b140642042b6b460))).map Grid.toRows)
private def box27034_7_gram454_run0 : Option (Grid 12) := box27034_7_gram454_run0Rows.map Grid.ofRows
private theorem box27034_7_gram454_run0_eq : (box27034_7_gram450_right.bind (run row27034Orientation.signs 8 0x3241423121b04260b140642042b6b460)) = box27034_7_gram454_run0 := by decide +kernel

private theorem box27034_7_gram454_run : box27034_7_gram450_right.bind (run row27034Orientation.signs 8 0x3241423121b04260b140642042b6b460) = box27034_7_gram454_run0 :=
  box27034_7_gram454_run0_eq

def box27034_7_gram454 : Tree 12 := .close 8 0x3241423121b04260b140642042b6b460
private theorem box27034_7_gram454_checked : box27034_7_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram450_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram454_run (by decide +kernel)

def box27034_7_gram450 : Tree 12 := .split 4 0x4210321021b0b260 4 6 (-67545793703079) box27034_7_gram451 box27034_7_gram454
private theorem box27034_7_gram450_checked : box27034_7_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram450_run box27034_7_gram450_left_eq box27034_7_gram450_right_eq box27034_7_gram451_checked box27034_7_gram454_checked

private def box27034_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram449_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120))).map Grid.toRows)
private def box27034_7_gram455_run0 : Option (Grid 12) := box27034_7_gram455_run0Rows.map Grid.ofRows
private theorem box27034_7_gram455_run0_eq : (box27034_7_gram449_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120)) = box27034_7_gram455_run0 := by decide +kernel

private theorem box27034_7_gram455_run : box27034_7_gram449_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120) = box27034_7_gram455_run0 :=
  box27034_7_gram455_run0_eq

private def box27034_7_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram455_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram455_left : Option (Grid 12) := box27034_7_gram455_leftRows.map Grid.ofRows
private theorem box27034_7_gram455_left_eq : splitChild? row27034Orientation.signs box27034_7_gram455_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram455_left := by decide +kernel

private def box27034_7_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram455_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram455_right : Option (Grid 12) := box27034_7_gram455_rightRows.map Grid.ofRows
private theorem box27034_7_gram455_right_eq : splitChild? row27034Orientation.signs box27034_7_gram455_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram455_right := by decide +kernel

private theorem box27034_7_gram456_run : box27034_7_gram455_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram455_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram455_left

private def box27034_7_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram455_left 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram456_left : Option (Grid 12) := box27034_7_gram456_leftRows.map Grid.ofRows
private theorem box27034_7_gram456_left_eq : splitChild? row27034Orientation.signs box27034_7_gram455_left 0 0 0 11 (135943077060231) false = box27034_7_gram456_left := by decide +kernel

private def box27034_7_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram455_left 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram456_right : Option (Grid 12) := box27034_7_gram456_rightRows.map Grid.ofRows
private theorem box27034_7_gram456_right_eq : splitChild? row27034Orientation.signs box27034_7_gram455_left 0 0 0 11 (135943077060231) true = box27034_7_gram456_right := by decide +kernel

private def box27034_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram456_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_7_gram457_run0 : Option (Grid 12) := box27034_7_gram457_run0Rows.map Grid.ofRows
private theorem box27034_7_gram457_run0_eq : (box27034_7_gram456_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_7_gram457_run0 := by decide +kernel

private theorem box27034_7_gram457_run : box27034_7_gram456_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_7_gram457_run0 :=
  box27034_7_gram457_run0_eq

private def box27034_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram457_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram457_left : Option (Grid 12) := box27034_7_gram457_leftRows.map Grid.ofRows
private theorem box27034_7_gram457_left_eq : splitChild? row27034Orientation.signs box27034_7_gram457_run0 0 0 0 6 (183543774278826) false = box27034_7_gram457_left := by decide +kernel

private def box27034_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram457_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram457_right : Option (Grid 12) := box27034_7_gram457_rightRows.map Grid.ofRows
private theorem box27034_7_gram457_right_eq : splitChild? row27034Orientation.signs box27034_7_gram457_run0 0 0 0 6 (183543774278826) true = box27034_7_gram457_right := by decide +kernel

private def box27034_7_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram457_left.bind (run row27034Orientation.signs 19 0x926492b3b96364b063b042b032b0b460b260b3109364b064b431b32121b0b160634061406310))).map Grid.toRows)
private def box27034_7_gram458_run0 : Option (Grid 12) := box27034_7_gram458_run0Rows.map Grid.ofRows
private theorem box27034_7_gram458_run0_eq : (box27034_7_gram457_left.bind (run row27034Orientation.signs 19 0x926492b3b96364b063b042b032b0b460b260b3109364b064b431b32121b0b160634061406310)) = box27034_7_gram458_run0 := by decide +kernel

private theorem box27034_7_gram458_run : box27034_7_gram457_left.bind (run row27034Orientation.signs 19 0x926492b3b96364b063b042b032b0b460b260b3109364b064b431b32121b0b160634061406310) = box27034_7_gram458_run0 :=
  box27034_7_gram458_run0_eq

def box27034_7_gram458 : Tree 12 := .close 19 0x926492b3b96364b063b042b032b0b460b260b3109364b064b431b32121b0b160634061406310
private theorem box27034_7_gram458_checked : box27034_7_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram457_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram458_run (by decide +kernel)

private def box27034_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram457_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963936442316340b3106310321061b021b0b260b16061406120))).map Grid.toRows)
private def box27034_7_gram459_run0 : Option (Grid 12) := box27034_7_gram459_run0Rows.map Grid.ofRows
private theorem box27034_7_gram459_run0_eq : (box27034_7_gram457_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963936442316340b3106310321061b021b0b260b16061406120)) = box27034_7_gram459_run0 := by decide +kernel

private theorem box27034_7_gram459_run : box27034_7_gram457_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963936442316340b3106310321061b021b0b260b16061406120) = box27034_7_gram459_run0 :=
  box27034_7_gram459_run0_eq

def box27034_7_gram459 : Tree 12 := .close 16 0x6420429692b3b963936442316340b3106310321061b021b0b260b16061406120
private theorem box27034_7_gram459_checked : box27034_7_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram457_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram459_run (by decide +kernel)

def box27034_7_gram457 : Tree 12 := .split 2 0xb430b130 0 6 (183543774278826) box27034_7_gram458 box27034_7_gram459
private theorem box27034_7_gram457_checked : box27034_7_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram456_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram457_run box27034_7_gram457_left_eq box27034_7_gram457_right_eq box27034_7_gram458_checked box27034_7_gram459_checked

private def box27034_7_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram456_right.bind (run row27034Orientation.signs 32 0x32403210429692b332414231214064203210b9649364423163216340214064206320321042b6423132b02140b410b310321042b6423121b0b120b410b210321061b021b0b260b430b130b120))).map Grid.toRows)
private def box27034_7_gram460_run0 : Option (Grid 12) := box27034_7_gram460_run0Rows.map Grid.ofRows
private theorem box27034_7_gram460_run0_eq : (box27034_7_gram456_right.bind (run row27034Orientation.signs 32 0x32403210429692b332414231214064203210b9649364423163216340214064206320321042b6423132b02140b410b310321042b6423121b0b120b410b210321061b021b0b260b430b130b120)) = box27034_7_gram460_run0 := by decide +kernel

private def box27034_7_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram460_run0.bind (run row27034Orientation.signs 6 0x32403210429692b332414231))).map Grid.toRows)
private def box27034_7_gram460_run32 : Option (Grid 12) := box27034_7_gram460_run32Rows.map Grid.ofRows
private theorem box27034_7_gram460_run32_eq : (box27034_7_gram460_run0.bind (run row27034Orientation.signs 6 0x32403210429692b332414231)) = box27034_7_gram460_run32 := by decide +kernel

private theorem box27034_7_gram460_run : box27034_7_gram456_right.bind (run row27034Orientation.signs 38 0x32403210429692b332414231214064203210b9649364423163216340214064206320321042b6423132b02140b410b310321042b6423121b0b120b410b210321061b021b0b260b430b130b120) = box27034_7_gram460_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x32403210429692b332414231214064203210b9649364423163216340214064206320321042b6423132b02140b410b310321042b6423121b0b120b410b210321061b021b0b260b430b130b120 box27034_7_gram460_run0_eq (box27034_7_gram460_run32_eq)

def box27034_7_gram460 : Tree 12 := .close 38 0x32403210429692b332414231214064203210b9649364423163216340214064206320321042b6423132b02140b410b310321042b6423121b0b120b410b210321061b021b0b260b430b130b120
private theorem box27034_7_gram460_checked : box27034_7_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram456_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram460_run (by decide +kernel)

def box27034_7_gram456 : Tree 12 := .split 0 0x0 0 11 (135943077060231) box27034_7_gram457 box27034_7_gram460
private theorem box27034_7_gram456_checked : box27034_7_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram455_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram456_run box27034_7_gram456_left_eq box27034_7_gram456_right_eq box27034_7_gram457_checked box27034_7_gram460_checked

private def box27034_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram455_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460))).map Grid.toRows)
private def box27034_7_gram461_run0 : Option (Grid 12) := box27034_7_gram461_run0Rows.map Grid.ofRows
private theorem box27034_7_gram461_run0_eq : (box27034_7_gram455_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460)) = box27034_7_gram461_run0 := by decide +kernel

private theorem box27034_7_gram461_run : box27034_7_gram455_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460) = box27034_7_gram461_run0 :=
  box27034_7_gram461_run0_eq

def box27034_7_gram461 : Tree 12 := .close 11 0x2140423021303210324121b03240b140214042b6b460
private theorem box27034_7_gram461_checked : box27034_7_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram455_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram461_run (by decide +kernel)

def box27034_7_gram455 : Tree 12 := .split 5 0xb120421021b0b2606120 4 6 (-67545793703079) box27034_7_gram456 box27034_7_gram461
private theorem box27034_7_gram455_checked : box27034_7_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram449_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram455_run box27034_7_gram455_left_eq box27034_7_gram455_right_eq box27034_7_gram456_checked box27034_7_gram461_checked

def box27034_7_gram449 : Tree 12 := .split 1 0xb430 0 6 (160344178163677) box27034_7_gram450 box27034_7_gram455
private theorem box27034_7_gram449_checked : box27034_7_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram448_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram449_run box27034_7_gram449_left_eq box27034_7_gram449_right_eq box27034_7_gram450_checked box27034_7_gram455_checked

private def box27034_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram448_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_7_gram462_run0 : Option (Grid 12) := box27034_7_gram462_run0Rows.map Grid.ofRows
private theorem box27034_7_gram462_run0_eq : (box27034_7_gram448_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_7_gram462_run0 := by decide +kernel

private theorem box27034_7_gram462_run : box27034_7_gram448_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_7_gram462_run0 :=
  box27034_7_gram462_run0_eq

private def box27034_7_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram462_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram462_left : Option (Grid 12) := box27034_7_gram462_leftRows.map Grid.ofRows
private theorem box27034_7_gram462_left_eq : splitChild? row27034Orientation.signs box27034_7_gram462_run0 0 0 0 6 (160344178163677) false = box27034_7_gram462_left := by decide +kernel

private def box27034_7_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram462_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram462_right : Option (Grid 12) := box27034_7_gram462_rightRows.map Grid.ofRows
private theorem box27034_7_gram462_right_eq : splitChild? row27034Orientation.signs box27034_7_gram462_run0 0 0 0 6 (160344178163677) true = box27034_7_gram462_right := by decide +kernel

private def box27034_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram462_left.bind (run row27034Orientation.signs 7 0x63b88640843080b3b310b120b260))).map Grid.toRows)
private def box27034_7_gram463_run0 : Option (Grid 12) := box27034_7_gram463_run0Rows.map Grid.ofRows
private theorem box27034_7_gram463_run0_eq : (box27034_7_gram462_left.bind (run row27034Orientation.signs 7 0x63b88640843080b3b310b120b260)) = box27034_7_gram463_run0 := by decide +kernel

private theorem box27034_7_gram463_run : box27034_7_gram462_left.bind (run row27034Orientation.signs 7 0x63b88640843080b3b310b120b260) = box27034_7_gram463_run0 :=
  box27034_7_gram463_run0_eq

private def box27034_7_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram463_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram463_left : Option (Grid 12) := box27034_7_gram463_leftRows.map Grid.ofRows
private theorem box27034_7_gram463_left_eq : splitChild? row27034Orientation.signs box27034_7_gram463_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram463_left := by decide +kernel

private def box27034_7_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram463_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram463_right : Option (Grid 12) := box27034_7_gram463_rightRows.map Grid.ofRows
private theorem box27034_7_gram463_right_eq : splitChild? row27034Orientation.signs box27034_7_gram463_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram463_right := by decide +kernel

private theorem box27034_7_gram464_run : box27034_7_gram463_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram463_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram463_left

private def box27034_7_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram463_left 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram464_left : Option (Grid 12) := box27034_7_gram464_leftRows.map Grid.ofRows
private theorem box27034_7_gram464_left_eq : splitChild? row27034Orientation.signs box27034_7_gram463_left 0 0 0 11 (183143272616061) false = box27034_7_gram464_left := by decide +kernel

private def box27034_7_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram463_left 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram464_right : Option (Grid 12) := box27034_7_gram464_rightRows.map Grid.ofRows
private theorem box27034_7_gram464_right_eq : splitChild? row27034Orientation.signs box27034_7_gram463_left 0 0 0 11 (183143272616061) true = box27034_7_gram464_right := by decide +kernel

private def box27034_7_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram464_left.bind (run row27034Orientation.signs 8 0x432121b04260b120421042b621b0b260))).map Grid.toRows)
private def box27034_7_gram465_run0 : Option (Grid 12) := box27034_7_gram465_run0Rows.map Grid.ofRows
private theorem box27034_7_gram465_run0_eq : (box27034_7_gram464_left.bind (run row27034Orientation.signs 8 0x432121b04260b120421042b621b0b260)) = box27034_7_gram465_run0 := by decide +kernel

private theorem box27034_7_gram465_run : box27034_7_gram464_left.bind (run row27034Orientation.signs 8 0x432121b04260b120421042b621b0b260) = box27034_7_gram465_run0 :=
  box27034_7_gram465_run0_eq

def box27034_7_gram465 : Tree 12 := .close 8 0x432121b04260b120421042b621b0b260
private theorem box27034_7_gram465_checked : box27034_7_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram464_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram465_run (by decide +kernel)

private def box27034_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram464_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram466_run0 : Option (Grid 12) := box27034_7_gram466_run0Rows.map Grid.ofRows
private theorem box27034_7_gram466_run0_eq : (box27034_7_gram464_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram466_run0 := by decide +kernel

private theorem box27034_7_gram466_run : box27034_7_gram464_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram466_run0 :=
  box27034_7_gram466_run0_eq

def box27034_7_gram466 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram466_checked : box27034_7_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram464_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram466_run (by decide +kernel)

def box27034_7_gram464 : Tree 12 := .split 0 0x0 0 11 (183143272616061) box27034_7_gram465 box27034_7_gram466
private theorem box27034_7_gram464_checked : box27034_7_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram463_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram464_run box27034_7_gram464_left_eq box27034_7_gram464_right_eq box27034_7_gram465_checked box27034_7_gram466_checked

private def box27034_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram463_right.bind (run row27034Orientation.signs 8 0x3241423142603240214042b6b4636340))).map Grid.toRows)
private def box27034_7_gram467_run0 : Option (Grid 12) := box27034_7_gram467_run0Rows.map Grid.ofRows
private theorem box27034_7_gram467_run0_eq : (box27034_7_gram463_right.bind (run row27034Orientation.signs 8 0x3241423142603240214042b6b4636340)) = box27034_7_gram467_run0 := by decide +kernel

private theorem box27034_7_gram467_run : box27034_7_gram463_right.bind (run row27034Orientation.signs 8 0x3241423142603240214042b6b4636340) = box27034_7_gram467_run0 :=
  box27034_7_gram467_run0_eq

def box27034_7_gram467 : Tree 12 := .close 8 0x3241423142603240214042b6b4636340
private theorem box27034_7_gram467_checked : box27034_7_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram463_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram467_run (by decide +kernel)

def box27034_7_gram463 : Tree 12 := .split 7 0x63b88640843080b3b310b120b260 4 6 (-67545793703079) box27034_7_gram464 box27034_7_gram467
private theorem box27034_7_gram463_checked : box27034_7_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram462_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram463_run box27034_7_gram463_left_eq box27034_7_gram463_right_eq box27034_7_gram464_checked box27034_7_gram467_checked

private def box27034_7_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram462_right.bind (run row27034Orientation.signs 13 0xb140b420b120b210421042b621b6b43161b021b0b120b2606120))).map Grid.toRows)
private def box27034_7_gram468_run0 : Option (Grid 12) := box27034_7_gram468_run0Rows.map Grid.ofRows
private theorem box27034_7_gram468_run0_eq : (box27034_7_gram462_right.bind (run row27034Orientation.signs 13 0xb140b420b120b210421042b621b6b43161b021b0b120b2606120)) = box27034_7_gram468_run0 := by decide +kernel

private theorem box27034_7_gram468_run : box27034_7_gram462_right.bind (run row27034Orientation.signs 13 0xb140b420b120b210421042b621b6b43161b021b0b120b2606120) = box27034_7_gram468_run0 :=
  box27034_7_gram468_run0_eq

def box27034_7_gram468 : Tree 12 := .close 13 0xb140b420b120b210421042b621b6b43161b021b0b120b2606120
private theorem box27034_7_gram468_checked : box27034_7_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram462_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram468_run (by decide +kernel)

def box27034_7_gram462 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (160344178163677) box27034_7_gram463 box27034_7_gram468
private theorem box27034_7_gram462_checked : box27034_7_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram448_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram462_run box27034_7_gram462_left_eq box27034_7_gram462_right_eq box27034_7_gram463_checked box27034_7_gram468_checked

def box27034_7_gram448 : Tree 12 := .split 0 0x0 0 11 (159543174838146) box27034_7_gram449 box27034_7_gram462
private theorem box27034_7_gram448_checked : box27034_7_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram410_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram448_run box27034_7_gram448_left_eq box27034_7_gram448_right_eq box27034_7_gram449_checked box27034_7_gram462_checked

def box27034_7_gram410 : Tree 12 := .split 1 0x6120 4 6 (-113944985933378) box27034_7_gram411 box27034_7_gram448
theorem box27034_7_gram410_checked : box27034_7_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram338_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram410_run box27034_7_gram410_left_eq box27034_7_gram410_right_eq box27034_7_gram411_checked box27034_7_gram448_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
