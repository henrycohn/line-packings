module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_14_gram21_run0 : Option (Grid 12) := box26376_14_gram21_run0Rows.map Grid.ofRows
private theorem box26376_14_gram21_run0_eq : (box26376_14_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_14_gram21_run0 := by decide +kernel

private theorem box26376_14_gram21_run : box26376_14_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_14_gram21_run0 :=
  box26376_14_gram21_run0_eq

private def box26376_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram21_run0 0 0 1 11 (112713152112521) false).map Grid.toRows)
private def box26376_14_gram21_left : Option (Grid 12) := box26376_14_gram21_leftRows.map Grid.ofRows
private theorem box26376_14_gram21_left_eq : splitChild? row26376Orientation.signs box26376_14_gram21_run0 0 0 1 11 (112713152112521) false = box26376_14_gram21_left := by decide +kernel

private def box26376_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram21_run0 0 0 1 11 (112713152112521) true).map Grid.toRows)
private def box26376_14_gram21_right : Option (Grid 12) := box26376_14_gram21_rightRows.map Grid.ofRows
private theorem box26376_14_gram21_right_eq : splitChild? row26376Orientation.signs box26376_14_gram21_run0 0 0 1 11 (112713152112521) true = box26376_14_gram21_right := by decide +kernel

private def box26376_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram21_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5))).map Grid.toRows)
private def box26376_14_gram22_run0 : Option (Grid 12) := box26376_14_gram22_run0Rows.map Grid.ofRows
private theorem box26376_14_gram22_run0_eq : (box26376_14_gram21_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5)) = box26376_14_gram22_run0 := by decide +kernel

private theorem box26376_14_gram22_run : box26376_14_gram21_left.bind (run row26376Orientation.signs 3 0xa395a9b191b5) = box26376_14_gram22_run0 :=
  box26376_14_gram22_run0_eq

private def box26376_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram22_run0 0 0 3 11 (-85430344083714) false).map Grid.toRows)
private def box26376_14_gram22_left : Option (Grid 12) := box26376_14_gram22_leftRows.map Grid.ofRows
private theorem box26376_14_gram22_left_eq : splitChild? row26376Orientation.signs box26376_14_gram22_run0 0 0 3 11 (-85430344083714) false = box26376_14_gram22_left := by decide +kernel

private def box26376_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram22_run0 0 0 3 11 (-85430344083714) true).map Grid.toRows)
private def box26376_14_gram22_right : Option (Grid 12) := box26376_14_gram22_rightRows.map Grid.ofRows
private theorem box26376_14_gram22_right_eq : splitChild? row26376Orientation.signs box26376_14_gram22_run0 0 0 3 11 (-85430344083714) true = box26376_14_gram22_right := by decide +kernel

private def box26376_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram22_left.bind (run row26376Orientation.signs 14 0xba93ba83b3a9a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53))).map Grid.toRows)
private def box26376_14_gram23_run0 : Option (Grid 12) := box26376_14_gram23_run0Rows.map Grid.ofRows
private theorem box26376_14_gram23_run0_eq : (box26376_14_gram22_left.bind (run row26376Orientation.signs 14 0xba93ba83b3a9a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53)) = box26376_14_gram23_run0 := by decide +kernel

private theorem box26376_14_gram23_run : box26376_14_gram22_left.bind (run row26376Orientation.signs 14 0xba93ba83b3a9a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53) = box26376_14_gram23_run0 :=
  box26376_14_gram23_run0_eq

def box26376_14_gram23 : Tree 12 := .close 14 0xba93ba83b3a9a3b8b9a5a395a9b3ba83ba53a3b8a395a9b3ba83ba53
private theorem box26376_14_gram23_checked : box26376_14_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram23_run (by decide +kernel)

private def box26376_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram22_right.bind (run row26376Orientation.signs 15 0xa3b8b9a5a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3ba83a395a9b3))).map Grid.toRows)
private def box26376_14_gram24_run0 : Option (Grid 12) := box26376_14_gram24_run0Rows.map Grid.ofRows
private theorem box26376_14_gram24_run0_eq : (box26376_14_gram22_right.bind (run row26376Orientation.signs 15 0xa3b8b9a5a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3ba83a395a9b3)) = box26376_14_gram24_run0 := by decide +kernel

private theorem box26376_14_gram24_run : box26376_14_gram22_right.bind (run row26376Orientation.signs 15 0xa3b8b9a5a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3ba83a395a9b3) = box26376_14_gram24_run0 :=
  box26376_14_gram24_run0_eq

private def box26376_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram24_run0 0 0 1 11 (100410828492464) false).map Grid.toRows)
private def box26376_14_gram24_left : Option (Grid 12) := box26376_14_gram24_leftRows.map Grid.ofRows
private theorem box26376_14_gram24_left_eq : splitChild? row26376Orientation.signs box26376_14_gram24_run0 0 0 1 11 (100410828492464) false = box26376_14_gram24_left := by decide +kernel

private def box26376_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram24_run0 0 0 1 11 (100410828492464) true).map Grid.toRows)
private def box26376_14_gram24_right : Option (Grid 12) := box26376_14_gram24_rightRows.map Grid.ofRows
private theorem box26376_14_gram24_right_eq : splitChild? row26376Orientation.signs box26376_14_gram24_run0 0 0 1 11 (100410828492464) true = box26376_14_gram24_right := by decide +kernel

private def box26376_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram24_left.bind (run row26376Orientation.signs 10 0xb3a993a5ba83a95353b1a3b8b3a8ba53a39553b1))).map Grid.toRows)
private def box26376_14_gram25_run0 : Option (Grid 12) := box26376_14_gram25_run0Rows.map Grid.ofRows
private theorem box26376_14_gram25_run0_eq : (box26376_14_gram24_left.bind (run row26376Orientation.signs 10 0xb3a993a5ba83a95353b1a3b8b3a8ba53a39553b1)) = box26376_14_gram25_run0 := by decide +kernel

private theorem box26376_14_gram25_run : box26376_14_gram24_left.bind (run row26376Orientation.signs 10 0xb3a993a5ba83a95353b1a3b8b3a8ba53a39553b1) = box26376_14_gram25_run0 :=
  box26376_14_gram25_run0_eq

def box26376_14_gram25 : Tree 12 := .close 10 0xb3a993a5ba83a95353b1a3b8b3a8ba53a39553b1
private theorem box26376_14_gram25_checked : box26376_14_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram25_run (by decide +kernel)

private def box26376_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram24_right.bind (run row26376Orientation.signs 5 0xa495541054b150b1b031))).map Grid.toRows)
private def box26376_14_gram26_run0 : Option (Grid 12) := box26376_14_gram26_run0Rows.map Grid.ofRows
private theorem box26376_14_gram26_run0_eq : (box26376_14_gram24_right.bind (run row26376Orientation.signs 5 0xa495541054b150b1b031)) = box26376_14_gram26_run0 := by decide +kernel

private theorem box26376_14_gram26_run : box26376_14_gram24_right.bind (run row26376Orientation.signs 5 0xa495541054b150b1b031) = box26376_14_gram26_run0 :=
  box26376_14_gram26_run0_eq

private def box26376_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram26_run0 0 0 3 11 (-75988347112880) false).map Grid.toRows)
private def box26376_14_gram26_left : Option (Grid 12) := box26376_14_gram26_leftRows.map Grid.ofRows
private theorem box26376_14_gram26_left_eq : splitChild? row26376Orientation.signs box26376_14_gram26_run0 0 0 3 11 (-75988347112880) false = box26376_14_gram26_left := by decide +kernel

private def box26376_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram26_run0 0 0 3 11 (-75988347112880) true).map Grid.toRows)
private def box26376_14_gram26_right : Option (Grid 12) := box26376_14_gram26_rightRows.map Grid.ofRows
private theorem box26376_14_gram26_right_eq : splitChild? row26376Orientation.signs box26376_14_gram26_run0 0 0 3 11 (-75988347112880) true = box26376_14_gram26_right := by decide +kernel

private def box26376_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram26_left.bind (run row26376Orientation.signs 21 0xa194a4b391b3b9a3b4a3ba93ba839143a34193baa4b9a4b8a3b8a1b591b5b9a5a9b384b3ba83ba53b431))).map Grid.toRows)
private def box26376_14_gram27_run0 : Option (Grid 12) := box26376_14_gram27_run0Rows.map Grid.ofRows
private theorem box26376_14_gram27_run0_eq : (box26376_14_gram26_left.bind (run row26376Orientation.signs 21 0xa194a4b391b3b9a3b4a3ba93ba839143a34193baa4b9a4b8a3b8a1b591b5b9a5a9b384b3ba83ba53b431)) = box26376_14_gram27_run0 := by decide +kernel

private theorem box26376_14_gram27_run : box26376_14_gram26_left.bind (run row26376Orientation.signs 21 0xa194a4b391b3b9a3b4a3ba93ba839143a34193baa4b9a4b8a3b8a1b591b5b9a5a9b384b3ba83ba53b431) = box26376_14_gram27_run0 :=
  box26376_14_gram27_run0_eq

def box26376_14_gram27 : Tree 12 := .close 21 0xa194a4b391b3b9a3b4a3ba93ba839143a34193baa4b9a4b8a3b8a1b591b5b9a5a9b384b3ba83ba53b431
private theorem box26376_14_gram27_checked : box26376_14_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram27_run (by decide +kernel)

private def box26376_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram26_right.bind (run row26376Orientation.signs 8 0xb3a9a3b8b9a5ba83ba53a395a95353b1))).map Grid.toRows)
private def box26376_14_gram28_run0 : Option (Grid 12) := box26376_14_gram28_run0Rows.map Grid.ofRows
private theorem box26376_14_gram28_run0_eq : (box26376_14_gram26_right.bind (run row26376Orientation.signs 8 0xb3a9a3b8b9a5ba83ba53a395a95353b1)) = box26376_14_gram28_run0 := by decide +kernel

private theorem box26376_14_gram28_run : box26376_14_gram26_right.bind (run row26376Orientation.signs 8 0xb3a9a3b8b9a5ba83ba53a395a95353b1) = box26376_14_gram28_run0 :=
  box26376_14_gram28_run0_eq

def box26376_14_gram28 : Tree 12 := .close 8 0xb3a9a3b8b9a5ba83ba53a395a95353b1
private theorem box26376_14_gram28_checked : box26376_14_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram28_run (by decide +kernel)

def box26376_14_gram26 : Tree 12 := .split 5 0xa495541054b150b1b031 3 11 (-75988347112880) box26376_14_gram27 box26376_14_gram28
private theorem box26376_14_gram26_checked : box26376_14_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram26_run box26376_14_gram26_left_eq box26376_14_gram26_right_eq box26376_14_gram27_checked box26376_14_gram28_checked

def box26376_14_gram24 : Tree 12 := .split 15 0xa3b8b9a5a9b3ba83ba53a3b8a395a9b3ba83ba53a395a9b3ba83a395a9b3 1 11 (100410828492464) box26376_14_gram25 box26376_14_gram26
private theorem box26376_14_gram24_checked : box26376_14_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram24_run box26376_14_gram24_left_eq box26376_14_gram24_right_eq box26376_14_gram25_checked box26376_14_gram26_checked

def box26376_14_gram22 : Tree 12 := .split 3 0xa395a9b191b5 3 11 (-85430344083714) box26376_14_gram23 box26376_14_gram24
private theorem box26376_14_gram22_checked : box26376_14_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram22_run box26376_14_gram22_left_eq box26376_14_gram22_right_eq box26376_14_gram23_checked box26376_14_gram24_checked

private def box26376_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram21_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4ba83ba53b431a3b8b3a8b9a5a395ba83ba53a95353415410a395a9b3ba8350b153415041b0315410a395b165a9b365b150b154615061b031a3b861b5b16565b1ba81b041))).map Grid.toRows)
private def box26376_14_gram29_run0 : Option (Grid 12) := box26376_14_gram29_run0Rows.map Grid.ofRows
private theorem box26376_14_gram29_run0_eq : (box26376_14_gram21_right.bind (run row26376Orientation.signs 32 0xb3a9a3b8b3a893b4ba83ba53b431a3b8b3a8b9a5a395ba83ba53a95353415410a395a9b3ba8350b153415041b0315410a395b165a9b365b150b154615061b031a3b861b5b16565b1ba81b041)) = box26376_14_gram29_run0 := by decide +kernel

private def box26376_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram29_run0.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a893b4ba83ba53))).map Grid.toRows)
private def box26376_14_gram29_run32 : Option (Grid 12) := box26376_14_gram29_run32Rows.map Grid.ofRows
private theorem box26376_14_gram29_run32_eq : (box26376_14_gram29_run0.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a893b4ba83ba53)) = box26376_14_gram29_run32 := by decide +kernel

private theorem box26376_14_gram29_run : box26376_14_gram21_right.bind (run row26376Orientation.signs 38 0xb3a9a3b8b3a893b4ba83ba53b431a3b8b3a8b9a5a395ba83ba53a95353415410a395a9b3ba8350b153415041b0315410a395b165a9b365b150b154615061b031a3b861b5b16565b1ba81b041) = box26376_14_gram29_run32 :=
  run_from_eq row26376Orientation.signs 32 6 0xb3a9a3b8b3a893b4ba83ba53b431a3b8b3a8b9a5a395ba83ba53a95353415410a395a9b3ba8350b153415041b0315410a395b165a9b365b150b154615061b031a3b861b5b16565b1ba81b041 box26376_14_gram29_run0_eq (box26376_14_gram29_run32_eq)

def box26376_14_gram29 : Tree 12 := .close 38 0xb3a9a3b8b3a893b4ba83ba53b431a3b8b3a8b9a5a395ba83ba53a95353415410a395a9b3ba8350b153415041b0315410a395b165a9b365b150b154615061b031a3b861b5b16565b1ba81b041
private theorem box26376_14_gram29_checked : box26376_14_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram29_run (by decide +kernel)

def box26376_14_gram21 : Tree 12 := .split 1 0xa3b8 1 11 (112713152112521) box26376_14_gram22 box26376_14_gram29
theorem box26376_14_gram21_checked : box26376_14_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram21_run box26376_14_gram21_left_eq box26376_14_gram21_right_eq box26376_14_gram22_checked box26376_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
