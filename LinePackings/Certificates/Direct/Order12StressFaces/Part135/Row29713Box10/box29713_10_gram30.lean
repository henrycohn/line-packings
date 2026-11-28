module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

/-! # Gram checks for row 29713 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_10_gram30_run0 : Option (Grid 12) := box29713_10_gram30_run0Rows.map Grid.ofRows
private theorem box29713_10_gram30_run0_eq : (box29713_10_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_10_gram30_run0 := by decide +kernel

private theorem box29713_10_gram30_run : box29713_10_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_10_gram30_run0 :=
  box29713_10_gram30_run0_eq

private def box29713_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram30_run0 0 0 5 10 (-72716786087152) false).map Grid.toRows)
private def box29713_10_gram30_left : Option (Grid 12) := box29713_10_gram30_leftRows.map Grid.ofRows
private theorem box29713_10_gram30_left_eq : splitChild? row29713Orientation.signs box29713_10_gram30_run0 0 0 5 10 (-72716786087152) false = box29713_10_gram30_left := by decide +kernel

private def box29713_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram30_run0 0 0 5 10 (-72716786087152) true).map Grid.toRows)
private def box29713_10_gram30_right : Option (Grid 12) := box29713_10_gram30_rightRows.map Grid.ofRows
private theorem box29713_10_gram30_right_eq : splitChild? row29713Orientation.signs box29713_10_gram30_run0 0 0 5 10 (-72716786087152) true = box29713_10_gram30_right := by decide +kernel

private def box29713_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram30_left.bind (run row29713Orientation.signs 4 0x71a5a27591a3a153))).map Grid.toRows)
private def box29713_10_gram31_run0 : Option (Grid 12) := box29713_10_gram31_run0Rows.map Grid.ofRows
private theorem box29713_10_gram31_run0_eq : (box29713_10_gram30_left.bind (run row29713Orientation.signs 4 0x71a5a27591a3a153)) = box29713_10_gram31_run0 := by decide +kernel

private theorem box29713_10_gram31_run : box29713_10_gram30_left.bind (run row29713Orientation.signs 4 0x71a5a27591a3a153) = box29713_10_gram31_run0 :=
  box29713_10_gram31_run0_eq

private def box29713_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram31_run0 0 0 1 10 (142574326179487) false).map Grid.toRows)
private def box29713_10_gram31_left : Option (Grid 12) := box29713_10_gram31_leftRows.map Grid.ofRows
private theorem box29713_10_gram31_left_eq : splitChild? row29713Orientation.signs box29713_10_gram31_run0 0 0 1 10 (142574326179487) false = box29713_10_gram31_left := by decide +kernel

private def box29713_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram31_run0 0 0 1 10 (142574326179487) true).map Grid.toRows)
private def box29713_10_gram31_right : Option (Grid 12) := box29713_10_gram31_rightRows.map Grid.ofRows
private theorem box29713_10_gram31_right_eq : splitChild? row29713Orientation.signs box29713_10_gram31_run0 0 0 1 10 (142574326179487) true = box29713_10_gram31_right := by decide +kernel

private def box29713_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram31_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031))).map Grid.toRows)
private def box29713_10_gram32_run0 : Option (Grid 12) := box29713_10_gram32_run0Rows.map Grid.ofRows
private theorem box29713_10_gram32_run0_eq : (box29713_10_gram31_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031)) = box29713_10_gram32_run0 := by decide +kernel

private theorem box29713_10_gram32_run : box29713_10_gram31_left.bind (run row29713Orientation.signs 4 0x96b1b6a5a541a031) = box29713_10_gram32_run0 :=
  box29713_10_gram32_run0_eq

private def box29713_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram32_run0 0 0 5 10 (-87357374599068) false).map Grid.toRows)
private def box29713_10_gram32_left : Option (Grid 12) := box29713_10_gram32_leftRows.map Grid.ofRows
private theorem box29713_10_gram32_left_eq : splitChild? row29713Orientation.signs box29713_10_gram32_run0 0 0 5 10 (-87357374599068) false = box29713_10_gram32_left := by decide +kernel

private def box29713_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram32_run0 0 0 5 10 (-87357374599068) true).map Grid.toRows)
private def box29713_10_gram32_right : Option (Grid 12) := box29713_10_gram32_rightRows.map Grid.ofRows
private theorem box29713_10_gram32_right_eq : splitChild? row29713Orientation.signs box29713_10_gram32_run0 0 0 5 10 (-87357374599068) true = box29713_10_gram32_right := by decide +kernel

private def box29713_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram32_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_10_gram33_run0 : Option (Grid 12) := box29713_10_gram33_run0Rows.map Grid.ofRows
private theorem box29713_10_gram33_run0_eq : (box29713_10_gram32_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_10_gram33_run0 := by decide +kernel

private theorem box29713_10_gram33_run : box29713_10_gram32_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_10_gram33_run0 :=
  box29713_10_gram33_run0_eq

def box29713_10_gram33 : Tree 12 := .close 1 0x41a5
private theorem box29713_10_gram33_checked : box29713_10_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram33_run (by decide +kernel)

private def box29713_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram32_right.bind (run row29713Orientation.signs 14 0x64b5b461839664b5b36596b19681b861b46176b5b6a5b4a573a561a5))).map Grid.toRows)
private def box29713_10_gram34_run0 : Option (Grid 12) := box29713_10_gram34_run0Rows.map Grid.ofRows
private theorem box29713_10_gram34_run0_eq : (box29713_10_gram32_right.bind (run row29713Orientation.signs 14 0x64b5b461839664b5b36596b19681b861b46176b5b6a5b4a573a561a5)) = box29713_10_gram34_run0 := by decide +kernel

private theorem box29713_10_gram34_run : box29713_10_gram32_right.bind (run row29713Orientation.signs 14 0x64b5b461839664b5b36596b19681b861b46176b5b6a5b4a573a561a5) = box29713_10_gram34_run0 :=
  box29713_10_gram34_run0_eq

private def box29713_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram34_run0 0 0 1 10 (129097004635377) false).map Grid.toRows)
private def box29713_10_gram34_left : Option (Grid 12) := box29713_10_gram34_leftRows.map Grid.ofRows
private theorem box29713_10_gram34_left_eq : splitChild? row29713Orientation.signs box29713_10_gram34_run0 0 0 1 10 (129097004635377) false = box29713_10_gram34_left := by decide +kernel

private def box29713_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram34_run0 0 0 1 10 (129097004635377) true).map Grid.toRows)
private def box29713_10_gram34_right : Option (Grid 12) := box29713_10_gram34_rightRows.map Grid.ofRows
private theorem box29713_10_gram34_right_eq : splitChild? row29713Orientation.signs box29713_10_gram34_run0 0 0 1 10 (129097004635377) true = box29713_10_gram34_right := by decide +kernel

private def box29713_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram34_left.bind (run row29713Orientation.signs 8 0x8563836443a173a171a0a874a451a031))).map Grid.toRows)
private def box29713_10_gram35_run0 : Option (Grid 12) := box29713_10_gram35_run0Rows.map Grid.ofRows
private theorem box29713_10_gram35_run0_eq : (box29713_10_gram34_left.bind (run row29713Orientation.signs 8 0x8563836443a173a171a0a874a451a031)) = box29713_10_gram35_run0 := by decide +kernel

private theorem box29713_10_gram35_run : box29713_10_gram34_left.bind (run row29713Orientation.signs 8 0x8563836443a173a171a0a874a451a031) = box29713_10_gram35_run0 :=
  box29713_10_gram35_run0_eq

private def box29713_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram35_run0 0 0 5 10 (-80037080343110) false).map Grid.toRows)
private def box29713_10_gram35_left : Option (Grid 12) := box29713_10_gram35_leftRows.map Grid.ofRows
private theorem box29713_10_gram35_left_eq : splitChild? row29713Orientation.signs box29713_10_gram35_run0 0 0 5 10 (-80037080343110) false = box29713_10_gram35_left := by decide +kernel

private def box29713_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram35_run0 0 0 5 10 (-80037080343110) true).map Grid.toRows)
private def box29713_10_gram35_right : Option (Grid 12) := box29713_10_gram35_rightRows.map Grid.ofRows
private theorem box29713_10_gram35_right_eq : splitChild? row29713Orientation.signs box29713_10_gram35_run0 0 0 5 10 (-80037080343110) true = box29713_10_gram35_right := by decide +kernel

private def box29713_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram35_left.bind (run row29713Orientation.signs 23 0x816461546483618381638643867287a18361a83163ba83b964b5b6a576a5b4a5b3a561a581748753854343a1a451))).map Grid.toRows)
private def box29713_10_gram36_run0 : Option (Grid 12) := box29713_10_gram36_run0Rows.map Grid.ofRows
private theorem box29713_10_gram36_run0_eq : (box29713_10_gram35_left.bind (run row29713Orientation.signs 23 0x816461546483618381638643867287a18361a83163ba83b964b5b6a576a5b4a5b3a561a581748753854343a1a451)) = box29713_10_gram36_run0 := by decide +kernel

private theorem box29713_10_gram36_run : box29713_10_gram35_left.bind (run row29713Orientation.signs 23 0x816461546483618381638643867287a18361a83163ba83b964b5b6a576a5b4a5b3a561a581748753854343a1a451) = box29713_10_gram36_run0 :=
  box29713_10_gram36_run0_eq

def box29713_10_gram36 : Tree 12 := .close 23 0x816461546483618381638643867287a18361a83163ba83b964b5b6a576a5b4a5b3a561a581748753854343a1a451
private theorem box29713_10_gram36_checked : box29713_10_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram36_run (by decide +kernel)

private def box29713_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram35_right.bind (run row29713Orientation.signs 17 0x83b9b8a6a86583646483856386438543867287a1a83163ba83b964b576a5b4a5b3a5))).map Grid.toRows)
private def box29713_10_gram37_run0 : Option (Grid 12) := box29713_10_gram37_run0Rows.map Grid.ofRows
private theorem box29713_10_gram37_run0_eq : (box29713_10_gram35_right.bind (run row29713Orientation.signs 17 0x83b9b8a6a86583646483856386438543867287a1a83163ba83b964b576a5b4a5b3a5)) = box29713_10_gram37_run0 := by decide +kernel

private theorem box29713_10_gram37_run : box29713_10_gram35_right.bind (run row29713Orientation.signs 17 0x83b9b8a6a86583646483856386438543867287a1a83163ba83b964b576a5b4a5b3a5) = box29713_10_gram37_run0 :=
  box29713_10_gram37_run0_eq

def box29713_10_gram37 : Tree 12 := .close 17 0x83b9b8a6a86583646483856386438543867287a1a83163ba83b964b576a5b4a5b3a5
private theorem box29713_10_gram37_checked : box29713_10_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram37_run (by decide +kernel)

def box29713_10_gram35 : Tree 12 := .split 8 0x8563836443a173a171a0a874a451a031 5 10 (-80037080343110) box29713_10_gram36 box29713_10_gram37
private theorem box29713_10_gram35_checked : box29713_10_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram35_run box29713_10_gram35_left_eq box29713_10_gram35_right_eq box29713_10_gram36_checked box29713_10_gram37_checked

private def box29713_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram34_right.bind (run row29713Orientation.signs 32 0x8631862163ba83b981b9b39821a7b8a6839686a5b3a5b1a561a5a27585a483a463a471a48174a86491a371a38753a8438543a9b185a173a153a143a152a1a45171a0))).map Grid.toRows)
private def box29713_10_gram38_run0 : Option (Grid 12) := box29713_10_gram38_run0Rows.map Grid.ofRows
private theorem box29713_10_gram38_run0_eq : (box29713_10_gram34_right.bind (run row29713Orientation.signs 32 0x8631862163ba83b981b9b39821a7b8a6839686a5b3a5b1a561a5a27585a483a463a471a48174a86491a371a38753a8438543a9b185a173a153a143a152a1a45171a0)) = box29713_10_gram38_run0 := by decide +kernel

private def box29713_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram38_run0.bind (run row29713Orientation.signs 1 0x8631))).map Grid.toRows)
private def box29713_10_gram38_run32 : Option (Grid 12) := box29713_10_gram38_run32Rows.map Grid.ofRows
private theorem box29713_10_gram38_run32_eq : (box29713_10_gram38_run0.bind (run row29713Orientation.signs 1 0x8631)) = box29713_10_gram38_run32 := by decide +kernel

private theorem box29713_10_gram38_run : box29713_10_gram34_right.bind (run row29713Orientation.signs 33 0x8631862163ba83b981b9b39821a7b8a6839686a5b3a5b1a561a5a27585a483a463a471a48174a86491a371a38753a8438543a9b185a173a153a143a152a1a45171a0) = box29713_10_gram38_run32 :=
  run_from_eq row29713Orientation.signs 32 1 0x8631862163ba83b981b9b39821a7b8a6839686a5b3a5b1a561a5a27585a483a463a471a48174a86491a371a38753a8438543a9b185a173a153a143a152a1a45171a0 box29713_10_gram38_run0_eq (box29713_10_gram38_run32_eq)

def box29713_10_gram38 : Tree 12 := .close 33 0x8631862163ba83b981b9b39821a7b8a6839686a5b3a5b1a561a5a27585a483a463a471a48174a86491a371a38753a8438543a9b185a173a153a143a152a1a45171a0
private theorem box29713_10_gram38_checked : box29713_10_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram38_run (by decide +kernel)

def box29713_10_gram34 : Tree 12 := .split 14 0x64b5b461839664b5b36596b19681b861b46176b5b6a5b4a573a561a5 1 10 (129097004635377) box29713_10_gram35 box29713_10_gram38
private theorem box29713_10_gram34_checked : box29713_10_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram34_run box29713_10_gram34_left_eq box29713_10_gram34_right_eq box29713_10_gram35_checked box29713_10_gram38_checked

def box29713_10_gram32 : Tree 12 := .split 4 0x96b1b6a5a541a031 5 10 (-87357374599068) box29713_10_gram33 box29713_10_gram34
private theorem box29713_10_gram32_checked : box29713_10_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram32_run box29713_10_gram32_left_eq box29713_10_gram32_right_eq box29713_10_gram33_checked box29713_10_gram34_checked

private def box29713_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram31_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_10_gram39_run0 : Option (Grid 12) := box29713_10_gram39_run0Rows.map Grid.ofRows
private theorem box29713_10_gram39_run0_eq : (box29713_10_gram31_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_10_gram39_run0 := by decide +kernel

private theorem box29713_10_gram39_run : box29713_10_gram31_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_10_gram39_run0 :=
  box29713_10_gram39_run0_eq

def box29713_10_gram39 : Tree 12 := .close 1 0xa051
private theorem box29713_10_gram39_checked : box29713_10_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram39_run (by decide +kernel)

def box29713_10_gram31 : Tree 12 := .split 4 0x71a5a27591a3a153 1 10 (142574326179487) box29713_10_gram32 box29713_10_gram39
private theorem box29713_10_gram31_checked : box29713_10_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram31_run box29713_10_gram31_left_eq box29713_10_gram31_right_eq box29713_10_gram32_checked box29713_10_gram39_checked

private def box29713_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram30_right.bind (run row29713Orientation.signs 6 0x76b5b365a5b6b6a5a5b6b6a5))).map Grid.toRows)
private def box29713_10_gram40_run0 : Option (Grid 12) := box29713_10_gram40_run0Rows.map Grid.ofRows
private theorem box29713_10_gram40_run0_eq : (box29713_10_gram30_right.bind (run row29713Orientation.signs 6 0x76b5b365a5b6b6a5a5b6b6a5)) = box29713_10_gram40_run0 := by decide +kernel

private theorem box29713_10_gram40_run : box29713_10_gram30_right.bind (run row29713Orientation.signs 6 0x76b5b365a5b6b6a5a5b6b6a5) = box29713_10_gram40_run0 :=
  box29713_10_gram40_run0_eq

private def box29713_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram40_run0 0 0 1 10 (148148024436606) false).map Grid.toRows)
private def box29713_10_gram40_left : Option (Grid 12) := box29713_10_gram40_leftRows.map Grid.ofRows
private theorem box29713_10_gram40_left_eq : splitChild? row29713Orientation.signs box29713_10_gram40_run0 0 0 1 10 (148148024436606) false = box29713_10_gram40_left := by decide +kernel

private def box29713_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram40_run0 0 0 1 10 (148148024436606) true).map Grid.toRows)
private def box29713_10_gram40_right : Option (Grid 12) := box29713_10_gram40_rightRows.map Grid.ofRows
private theorem box29713_10_gram40_right_eq : splitChild? row29713Orientation.signs box29713_10_gram40_run0 0 0 1 10 (148148024436606) true = box29713_10_gram40_right := by decide +kernel

private def box29713_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram40_left.bind (run row29713Orientation.signs 29 0x8763a83163ba83b964b576a5b3a573a561a58563b861b46163baa5b664b5b6a5b4a5b3a561a5a5b6b6a5a5b6b6a5b461a5b6b6a561a5a5b6b6a5))).map Grid.toRows)
private def box29713_10_gram41_run0 : Option (Grid 12) := box29713_10_gram41_run0Rows.map Grid.ofRows
private theorem box29713_10_gram41_run0_eq : (box29713_10_gram40_left.bind (run row29713Orientation.signs 29 0x8763a83163ba83b964b576a5b3a573a561a58563b861b46163baa5b664b5b6a5b4a5b3a561a5a5b6b6a5a5b6b6a5b461a5b6b6a561a5a5b6b6a5)) = box29713_10_gram41_run0 := by decide +kernel

private theorem box29713_10_gram41_run : box29713_10_gram40_left.bind (run row29713Orientation.signs 29 0x8763a83163ba83b964b576a5b3a573a561a58563b861b46163baa5b664b5b6a5b4a5b3a561a5a5b6b6a5a5b6b6a5b461a5b6b6a561a5a5b6b6a5) = box29713_10_gram41_run0 :=
  box29713_10_gram41_run0_eq

private def box29713_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram41_run0 0 0 1 10 (131883853763937) false).map Grid.toRows)
private def box29713_10_gram41_left : Option (Grid 12) := box29713_10_gram41_leftRows.map Grid.ofRows
private theorem box29713_10_gram41_left_eq : splitChild? row29713Orientation.signs box29713_10_gram41_run0 0 0 1 10 (131883853763937) false = box29713_10_gram41_left := by decide +kernel

private def box29713_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram41_run0 0 0 1 10 (131883853763937) true).map Grid.toRows)
private def box29713_10_gram41_right : Option (Grid 12) := box29713_10_gram41_rightRows.map Grid.ofRows
private theorem box29713_10_gram41_right_eq : splitChild? row29713Orientation.signs box29713_10_gram41_run0 0 0 1 10 (131883853763937) true = box29713_10_gram41_right := by decide +kernel

private def box29713_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram41_left.bind (run row29713Orientation.signs 32 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183875385436043706243a1b86171a0a47083b943868174836487538543604386727062b86143868174875385436043867287a143a171a0a470a87440a1a451a031))).map Grid.toRows)
private def box29713_10_gram42_run0 : Option (Grid 12) := box29713_10_gram42_run0Rows.map Grid.ofRows
private theorem box29713_10_gram42_run0_eq : (box29713_10_gram41_left.bind (run row29713Orientation.signs 32 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183875385436043706243a1b86171a0a47083b943868174836487538543604386727062b86143868174875385436043867287a143a171a0a470a87440a1a451a031)) = box29713_10_gram42_run0 := by decide +kernel

private def box29713_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram42_run0.bind (run row29713Orientation.signs 32 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183))).map Grid.toRows)
private def box29713_10_gram42_run32 : Option (Grid 12) := box29713_10_gram42_run32Rows.map Grid.ofRows
private theorem box29713_10_gram42_run32_eq : (box29713_10_gram42_run0.bind (run row29713Orientation.signs 32 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183)) = box29713_10_gram42_run32 := by decide +kernel

private def box29713_10_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram42_run32.bind (run row29713Orientation.signs 11 0x518481a38563534163ba83b9438664b5b4a5b3a5a875))).map Grid.toRows)
private def box29713_10_gram42_run64 : Option (Grid 12) := box29713_10_gram42_run64Rows.map Grid.ofRows
private theorem box29713_10_gram42_run64_eq : (box29713_10_gram42_run32.bind (run row29713Orientation.signs 11 0x518481a38563534163ba83b9438664b5b4a5b3a5a875)) = box29713_10_gram42_run64 := by decide +kernel

private theorem box29713_10_gram42_run : box29713_10_gram41_left.bind (run row29713Orientation.signs 75 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183875385436043706243a1b86171a0a47083b943868174836487538543604386727062b86143868174875385436043867287a143a171a0a470a87440a1a451a031) = box29713_10_gram42_run64 :=
  run_from_eq row29713Orientation.signs 32 43 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183875385436043706243a1b86171a0a47083b943868174836487538543604386727062b86143868174875385436043867287a143a171a0a470a87440a1a451a031 box29713_10_gram42_run0_eq (run_from_eq row29713Orientation.signs 32 11 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183 box29713_10_gram42_run32_eq (box29713_10_gram42_run64_eq))

def box29713_10_gram42 : Tree 12 := .close 75 0x518481a38563534163ba83b9438664b5b4a5b3a5a87585638753854343a1b861b4615341a431a47063ba83b9438664b5b4a5b3a573a5817483646183706243a140a1b861b4615341a43171a0a47083b9438681746183875385436043706243a1b86171a0a47083b943868174836487538543604386727062b86143868174875385436043867287a143a171a0a470a87440a1a451a031
private theorem box29713_10_gram42_checked : box29713_10_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram42_run (by decide +kernel)

private def box29713_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram41_right.bind (run row29713Orientation.signs 11 0x7064768286b1b89161a591a387538543a9b143a1a451))).map Grid.toRows)
private def box29713_10_gram43_run0 : Option (Grid 12) := box29713_10_gram43_run0Rows.map Grid.ofRows
private theorem box29713_10_gram43_run0_eq : (box29713_10_gram41_right.bind (run row29713Orientation.signs 11 0x7064768286b1b89161a591a387538543a9b143a1a451)) = box29713_10_gram43_run0 := by decide +kernel

private theorem box29713_10_gram43_run : box29713_10_gram41_right.bind (run row29713Orientation.signs 11 0x7064768286b1b89161a591a387538543a9b143a1a451) = box29713_10_gram43_run0 :=
  box29713_10_gram43_run0_eq

def box29713_10_gram43 : Tree 12 := .close 11 0x7064768286b1b89161a591a387538543a9b143a1a451
private theorem box29713_10_gram43_checked : box29713_10_gram43.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram43_run (by decide +kernel)

def box29713_10_gram41 : Tree 12 := .split 29 0x8763a83163ba83b964b576a5b3a573a561a58563b861b46163baa5b664b5b6a5b4a5b3a561a5a5b6b6a5a5b6b6a5b461a5b6b6a561a5a5b6b6a5 1 10 (131883853763937) box29713_10_gram42 box29713_10_gram43
private theorem box29713_10_gram41_checked : box29713_10_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram41_run box29713_10_gram41_left_eq box29713_10_gram41_right_eq box29713_10_gram42_checked box29713_10_gram43_checked

private def box29713_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram40_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_10_gram44_run0 : Option (Grid 12) := box29713_10_gram44_run0Rows.map Grid.ofRows
private theorem box29713_10_gram44_run0_eq : (box29713_10_gram40_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_10_gram44_run0 := by decide +kernel

private theorem box29713_10_gram44_run : box29713_10_gram40_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_10_gram44_run0 :=
  box29713_10_gram44_run0_eq

def box29713_10_gram44 : Tree 12 := .close 1 0xa051
private theorem box29713_10_gram44_checked : box29713_10_gram44.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram44_run (by decide +kernel)

def box29713_10_gram40 : Tree 12 := .split 6 0x76b5b365a5b6b6a5a5b6b6a5 1 10 (148148024436606) box29713_10_gram41 box29713_10_gram44
private theorem box29713_10_gram40_checked : box29713_10_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram40_run box29713_10_gram40_left_eq box29713_10_gram40_right_eq box29713_10_gram41_checked box29713_10_gram44_checked

def box29713_10_gram30 : Tree 12 := .split 1 0xa9b1 5 10 (-72716786087152) box29713_10_gram31 box29713_10_gram40
theorem box29713_10_gram30_checked : box29713_10_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram30_run box29713_10_gram30_left_eq box29713_10_gram30_right_eq box29713_10_gram31_checked box29713_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
