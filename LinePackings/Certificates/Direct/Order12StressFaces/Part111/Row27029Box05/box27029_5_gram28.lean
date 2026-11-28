module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.Bounds

/-! # Gram checks for row 27029 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351))).map Grid.toRows)
private def box27029_5_gram28_run0 : Option (Grid 12) := box27029_5_gram28_run0Rows.map Grid.ofRows
private theorem box27029_5_gram28_run0_eq : (box27029_5_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351)) = box27029_5_gram28_run0 := by decide +kernel

private theorem box27029_5_gram28_run : box27029_5_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351) = box27029_5_gram28_run0 :=
  box27029_5_gram28_run0_eq

private def box27029_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram28_run0 0 0 3 11 (-78842199161060) false).map Grid.toRows)
private def box27029_5_gram28_left : Option (Grid 12) := box27029_5_gram28_leftRows.map Grid.ofRows
private theorem box27029_5_gram28_left_eq : splitChild? row27029Orientation.signs box27029_5_gram28_run0 0 0 3 11 (-78842199161060) false = box27029_5_gram28_left := by decide +kernel

private def box27029_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram28_run0 0 0 3 11 (-78842199161060) true).map Grid.toRows)
private def box27029_5_gram28_right : Option (Grid 12) := box27029_5_gram28_rightRows.map Grid.ofRows
private theorem box27029_5_gram28_right_eq : splitChild? row27029Orientation.signs box27029_5_gram28_run0 0 0 3 11 (-78842199161060) true = box27029_5_gram28_right := by decide +kernel

private def box27029_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram28_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5))).map Grid.toRows)
private def box27029_5_gram29_run0 : Option (Grid 12) := box27029_5_gram29_run0Rows.map Grid.ofRows
private theorem box27029_5_gram29_run0_eq : (box27029_5_gram28_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5)) = box27029_5_gram29_run0 := by decide +kernel

private theorem box27029_5_gram29_run : box27029_5_gram28_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5) = box27029_5_gram29_run0 :=
  box27029_5_gram29_run0_eq

private def box27029_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram29_run0 0 0 1 11 (148416045174668) false).map Grid.toRows)
private def box27029_5_gram29_left : Option (Grid 12) := box27029_5_gram29_leftRows.map Grid.ofRows
private theorem box27029_5_gram29_left_eq : splitChild? row27029Orientation.signs box27029_5_gram29_run0 0 0 1 11 (148416045174668) false = box27029_5_gram29_left := by decide +kernel

private def box27029_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram29_run0 0 0 1 11 (148416045174668) true).map Grid.toRows)
private def box27029_5_gram29_right : Option (Grid 12) := box27029_5_gram29_rightRows.map Grid.ofRows
private theorem box27029_5_gram29_right_eq : splitChild? row27029Orientation.signs box27029_5_gram29_run0 0 0 1 11 (148416045174668) true = box27029_5_gram29_right := by decide +kernel

private def box27029_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram29_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031))).map Grid.toRows)
private def box27029_5_gram30_run0 : Option (Grid 12) := box27029_5_gram30_run0Rows.map Grid.ofRows
private theorem box27029_5_gram30_run0_eq : (box27029_5_gram29_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031)) = box27029_5_gram30_run0 := by decide +kernel

private theorem box27029_5_gram30_run : box27029_5_gram29_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031) = box27029_5_gram30_run0 :=
  box27029_5_gram30_run0_eq

def box27029_5_gram30 : Tree 12 := .close 7 0xa341a431a143a341a4b0b431b031
private theorem box27029_5_gram30_checked : box27029_5_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram30_run (by decide +kernel)

private def box27029_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram29_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_5_gram31_run0 : Option (Grid 12) := box27029_5_gram31_run0Rows.map Grid.ofRows
private theorem box27029_5_gram31_run0_eq : (box27029_5_gram29_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_5_gram31_run0 := by decide +kernel

private theorem box27029_5_gram31_run : box27029_5_gram29_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_5_gram31_run0 :=
  box27029_5_gram31_run0_eq

def box27029_5_gram31 : Tree 12 := .close 1 0xb031
private theorem box27029_5_gram31_checked : box27029_5_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram31_run (by decide +kernel)

def box27029_5_gram29 : Tree 12 := .split 6 0xb051a051a153a053a3b8a3b5 1 11 (148416045174668) box27029_5_gram30 box27029_5_gram31
private theorem box27029_5_gram29_checked : box27029_5_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram29_run box27029_5_gram29_left_eq box27029_5_gram29_right_eq box27029_5_gram30_checked box27029_5_gram31_checked

private theorem box27029_5_gram32_run : box27029_5_gram28_right.bind (run row27029Orientation.signs 0 0x0) = box27029_5_gram28_right :=
  run_from_zero row27029Orientation.signs 0 box27029_5_gram28_right

private def box27029_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram28_right 0 0 1 11 (161175189276479) false).map Grid.toRows)
private def box27029_5_gram32_left : Option (Grid 12) := box27029_5_gram32_leftRows.map Grid.ofRows
private theorem box27029_5_gram32_left_eq : splitChild? row27029Orientation.signs box27029_5_gram28_right 0 0 1 11 (161175189276479) false = box27029_5_gram32_left := by decide +kernel

private def box27029_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram28_right 0 0 1 11 (161175189276479) true).map Grid.toRows)
private def box27029_5_gram32_right : Option (Grid 12) := box27029_5_gram32_rightRows.map Grid.ofRows
private theorem box27029_5_gram32_right_eq : splitChild? row27029Orientation.signs box27029_5_gram28_right 0 0 1 11 (161175189276479) true = box27029_5_gram32_right := by decide +kernel

private def box27029_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram32_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_5_gram33_run0 : Option (Grid 12) := box27029_5_gram33_run0Rows.map Grid.ofRows
private theorem box27029_5_gram33_run0_eq : (box27029_5_gram32_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_5_gram33_run0 := by decide +kernel

private theorem box27029_5_gram33_run : box27029_5_gram32_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_5_gram33_run0 :=
  box27029_5_gram33_run0_eq

private def box27029_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram33_run0 0 0 3 11 (-48912876699373) false).map Grid.toRows)
private def box27029_5_gram33_left : Option (Grid 12) := box27029_5_gram33_leftRows.map Grid.ofRows
private theorem box27029_5_gram33_left_eq : splitChild? row27029Orientation.signs box27029_5_gram33_run0 0 0 3 11 (-48912876699373) false = box27029_5_gram33_left := by decide +kernel

private def box27029_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram33_run0 0 0 3 11 (-48912876699373) true).map Grid.toRows)
private def box27029_5_gram33_right : Option (Grid 12) := box27029_5_gram33_rightRows.map Grid.ofRows
private theorem box27029_5_gram33_right_eq : splitChild? row27029Orientation.signs box27029_5_gram33_run0 0 0 3 11 (-48912876699373) true = box27029_5_gram33_right := by decide +kernel

private def box27029_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram33_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_5_gram34_run0 : Option (Grid 12) := box27029_5_gram34_run0Rows.map Grid.ofRows
private theorem box27029_5_gram34_run0_eq : (box27029_5_gram33_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_5_gram34_run0 := by decide +kernel

private theorem box27029_5_gram34_run : box27029_5_gram33_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_5_gram34_run0 :=
  box27029_5_gram34_run0_eq

private def box27029_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram34_run0 0 0 1 11 (138760534624664) false).map Grid.toRows)
private def box27029_5_gram34_left : Option (Grid 12) := box27029_5_gram34_leftRows.map Grid.ofRows
private theorem box27029_5_gram34_left_eq : splitChild? row27029Orientation.signs box27029_5_gram34_run0 0 0 1 11 (138760534624664) false = box27029_5_gram34_left := by decide +kernel

private def box27029_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram34_run0 0 0 1 11 (138760534624664) true).map Grid.toRows)
private def box27029_5_gram34_right : Option (Grid 12) := box27029_5_gram34_rightRows.map Grid.ofRows
private theorem box27029_5_gram34_right_eq : splitChild? row27029Orientation.signs box27029_5_gram34_run0 0 0 1 11 (138760534624664) true = box27029_5_gram34_right := by decide +kernel

private def box27029_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram34_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_5_gram35_run0 : Option (Grid 12) := box27029_5_gram35_run0Rows.map Grid.ofRows
private theorem box27029_5_gram35_run0_eq : (box27029_5_gram34_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_5_gram35_run0 := by decide +kernel

private theorem box27029_5_gram35_run : box27029_5_gram34_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_5_gram35_run0 :=
  box27029_5_gram35_run0_eq

private def box27029_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram35_run0 0 0 3 11 (-63877537930217) false).map Grid.toRows)
private def box27029_5_gram35_left : Option (Grid 12) := box27029_5_gram35_leftRows.map Grid.ofRows
private theorem box27029_5_gram35_left_eq : splitChild? row27029Orientation.signs box27029_5_gram35_run0 0 0 3 11 (-63877537930217) false = box27029_5_gram35_left := by decide +kernel

private def box27029_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram35_run0 0 0 3 11 (-63877537930217) true).map Grid.toRows)
private def box27029_5_gram35_right : Option (Grid 12) := box27029_5_gram35_rightRows.map Grid.ofRows
private theorem box27029_5_gram35_right_eq : splitChild? row27029Orientation.signs box27029_5_gram35_run0 0 0 3 11 (-63877537930217) true = box27029_5_gram35_right := by decide +kernel

private def box27029_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram35_left.bind (run row27029Orientation.signs 18 0x73b873b5b7a5ba43a3b8ba43a341a4b3b451a4b05410a05350b1b451a051a3b8b043b431))).map Grid.toRows)
private def box27029_5_gram36_run0 : Option (Grid 12) := box27029_5_gram36_run0Rows.map Grid.ofRows
private theorem box27029_5_gram36_run0_eq : (box27029_5_gram35_left.bind (run row27029Orientation.signs 18 0x73b873b5b7a5ba43a3b8ba43a341a4b3b451a4b05410a05350b1b451a051a3b8b043b431)) = box27029_5_gram36_run0 := by decide +kernel

private theorem box27029_5_gram36_run : box27029_5_gram35_left.bind (run row27029Orientation.signs 18 0x73b873b5b7a5ba43a3b8ba43a341a4b3b451a4b05410a05350b1b451a051a3b8b043b431) = box27029_5_gram36_run0 :=
  box27029_5_gram36_run0_eq

def box27029_5_gram36 : Tree 12 := .close 18 0x73b873b5b7a5ba43a3b8ba43a341a4b3b451a4b05410a05350b1b451a051a3b8b043b431
private theorem box27029_5_gram36_checked : box27029_5_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram36_run (by decide +kernel)

private def box27029_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram35_right.bind (run row27029Orientation.signs 8 0x4230325050b1b451b05350b1b043b431))).map Grid.toRows)
private def box27029_5_gram37_run0 : Option (Grid 12) := box27029_5_gram37_run0Rows.map Grid.ofRows
private theorem box27029_5_gram37_run0_eq : (box27029_5_gram35_right.bind (run row27029Orientation.signs 8 0x4230325050b1b451b05350b1b043b431)) = box27029_5_gram37_run0 := by decide +kernel

private theorem box27029_5_gram37_run : box27029_5_gram35_right.bind (run row27029Orientation.signs 8 0x4230325050b1b451b05350b1b043b431) = box27029_5_gram37_run0 :=
  box27029_5_gram37_run0_eq

private def box27029_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram37_run0 0 0 1 11 (127553207298756) false).map Grid.toRows)
private def box27029_5_gram37_left : Option (Grid 12) := box27029_5_gram37_leftRows.map Grid.ofRows
private theorem box27029_5_gram37_left_eq : splitChild? row27029Orientation.signs box27029_5_gram37_run0 0 0 1 11 (127553207298756) false = box27029_5_gram37_left := by decide +kernel

private def box27029_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram37_run0 0 0 1 11 (127553207298756) true).map Grid.toRows)
private def box27029_5_gram37_right : Option (Grid 12) := box27029_5_gram37_rightRows.map Grid.ofRows
private theorem box27029_5_gram37_right_eq : splitChild? row27029Orientation.signs box27029_5_gram37_run0 0 0 1 11 (127553207298756) true = box27029_5_gram37_right := by decide +kernel

private def box27029_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram37_left.bind (run row27029Orientation.signs 32 0x95329251932121b0b240524042a992b6b29693b4b9a495a491a4a4b354b3b4a3ba53a25392534250a3b8a3b495a4b253a341423121b03250a4b8a1b593b484b354b3b25354b153b150b1b431b031b410))).map Grid.toRows)
private def box27029_5_gram38_run0 : Option (Grid 12) := box27029_5_gram38_run0Rows.map Grid.ofRows
private theorem box27029_5_gram38_run0_eq : (box27029_5_gram37_left.bind (run row27029Orientation.signs 32 0x95329251932121b0b240524042a992b6b29693b4b9a495a491a4a4b354b3b4a3ba53a25392534250a3b8a3b495a4b253a341423121b03250a4b8a1b593b484b354b3b25354b153b150b1b431b031b410)) = box27029_5_gram38_run0 := by decide +kernel

private def box27029_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram38_run0.bind (run row27029Orientation.signs 8 0x95329251932121b0b240524042a992b6))).map Grid.toRows)
private def box27029_5_gram38_run32 : Option (Grid 12) := box27029_5_gram38_run32Rows.map Grid.ofRows
private theorem box27029_5_gram38_run32_eq : (box27029_5_gram38_run0.bind (run row27029Orientation.signs 8 0x95329251932121b0b240524042a992b6)) = box27029_5_gram38_run32 := by decide +kernel

private theorem box27029_5_gram38_run : box27029_5_gram37_left.bind (run row27029Orientation.signs 40 0x95329251932121b0b240524042a992b6b29693b4b9a495a491a4a4b354b3b4a3ba53a25392534250a3b8a3b495a4b253a341423121b03250a4b8a1b593b484b354b3b25354b153b150b1b431b031b410) = box27029_5_gram38_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0x95329251932121b0b240524042a992b6b29693b4b9a495a491a4a4b354b3b4a3ba53a25392534250a3b8a3b495a4b253a341423121b03250a4b8a1b593b484b354b3b25354b153b150b1b431b031b410 box27029_5_gram38_run0_eq (box27029_5_gram38_run32_eq)

def box27029_5_gram38 : Tree 12 := .close 40 0x95329251932121b0b240524042a992b6b29693b4b9a495a491a4a4b354b3b4a3ba53a25392534250a3b8a3b495a4b253a341423121b03250a4b8a1b593b484b354b3b25354b153b150b1b431b031b410
private theorem box27029_5_gram38_checked : box27029_5_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram38_run (by decide +kernel)

private def box27029_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram37_right.bind (run row27029Orientation.signs 25 0xba8484b3b4a3ba83ba43a3b8a372a3b4a253a341a4b884b3b4313250a17550b1b451b031541073b871b5b05350b1b781b031))).map Grid.toRows)
private def box27029_5_gram39_run0 : Option (Grid 12) := box27029_5_gram39_run0Rows.map Grid.ofRows
private theorem box27029_5_gram39_run0_eq : (box27029_5_gram37_right.bind (run row27029Orientation.signs 25 0xba8484b3b4a3ba83ba43a3b8a372a3b4a253a341a4b884b3b4313250a17550b1b451b031541073b871b5b05350b1b781b031)) = box27029_5_gram39_run0 := by decide +kernel

private theorem box27029_5_gram39_run : box27029_5_gram37_right.bind (run row27029Orientation.signs 25 0xba8484b3b4a3ba83ba43a3b8a372a3b4a253a341a4b884b3b4313250a17550b1b451b031541073b871b5b05350b1b781b031) = box27029_5_gram39_run0 :=
  box27029_5_gram39_run0_eq

def box27029_5_gram39 : Tree 12 := .close 25 0xba8484b3b4a3ba83ba43a3b8a372a3b4a253a341a4b884b3b4313250a17550b1b451b031541073b871b5b05350b1b781b031
private theorem box27029_5_gram39_checked : box27029_5_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram39_run (by decide +kernel)

def box27029_5_gram37 : Tree 12 := .split 8 0x4230325050b1b451b05350b1b043b431 1 11 (127553207298756) box27029_5_gram38 box27029_5_gram39
private theorem box27029_5_gram37_checked : box27029_5_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram37_run box27029_5_gram37_left_eq box27029_5_gram37_right_eq box27029_5_gram38_checked box27029_5_gram39_checked

def box27029_5_gram35 : Tree 12 := .split 1 0xa1b5 3 11 (-63877537930217) box27029_5_gram36 box27029_5_gram37
private theorem box27029_5_gram35_checked : box27029_5_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram35_run box27029_5_gram35_left_eq box27029_5_gram35_right_eq box27029_5_gram36_checked box27029_5_gram37_checked

private def box27029_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram34_right.bind (run row27029Orientation.signs 32 0xa043a072704174baa3b874a5ba75a3b4ba83b783a25373a5a3b4a4b3a3b8a0b4a372b451a341a253a4815471a34174313250a4b874b8a17584b3b451a051541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_5_gram40_run0 : Option (Grid 12) := box27029_5_gram40_run0Rows.map Grid.ofRows
private theorem box27029_5_gram40_run0_eq : (box27029_5_gram34_right.bind (run row27029Orientation.signs 32 0xa043a072704174baa3b874a5ba75a3b4ba83b783a25373a5a3b4a4b3a3b8a0b4a372b451a341a253a4815471a34174313250a4b874b8a17584b3b451a051541073b871b550b1b781b051b431b031)) = box27029_5_gram40_run0 := by decide +kernel

private def box27029_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram40_run0.bind (run row27029Orientation.signs 7 0xa043a072704174baa3b874a5ba75))).map Grid.toRows)
private def box27029_5_gram40_run32 : Option (Grid 12) := box27029_5_gram40_run32Rows.map Grid.ofRows
private theorem box27029_5_gram40_run32_eq : (box27029_5_gram40_run0.bind (run row27029Orientation.signs 7 0xa043a072704174baa3b874a5ba75)) = box27029_5_gram40_run32 := by decide +kernel

private theorem box27029_5_gram40_run : box27029_5_gram34_right.bind (run row27029Orientation.signs 39 0xa043a072704174baa3b874a5ba75a3b4ba83b783a25373a5a3b4a4b3a3b8a0b4a372b451a341a253a4815471a34174313250a4b874b8a17584b3b451a051541073b871b550b1b781b051b431b031) = box27029_5_gram40_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0xa043a072704174baa3b874a5ba75a3b4ba83b783a25373a5a3b4a4b3a3b8a0b4a372b451a341a253a4815471a34174313250a4b874b8a17584b3b451a051541073b871b550b1b781b051b431b031 box27029_5_gram40_run0_eq (box27029_5_gram40_run32_eq)

def box27029_5_gram40 : Tree 12 := .close 39 0xa043a072704174baa3b874a5ba75a3b4ba83b783a25373a5a3b4a4b3a3b8a0b4a372b451a341a253a4815471a34174313250a4b874b8a17584b3b451a051541073b871b550b1b781b051b431b031
private theorem box27029_5_gram40_checked : box27029_5_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram40_run (by decide +kernel)

def box27029_5_gram34 : Tree 12 := .split 1 0xa3b5 1 11 (138760534624664) box27029_5_gram35 box27029_5_gram40
private theorem box27029_5_gram34_checked : box27029_5_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram34_run box27029_5_gram34_left_eq box27029_5_gram34_right_eq box27029_5_gram35_checked box27029_5_gram40_checked

private theorem box27029_5_gram41_run : box27029_5_gram33_right.bind (run row27029Orientation.signs 0 0x0) = box27029_5_gram33_right :=
  run_from_zero row27029Orientation.signs 0 box27029_5_gram33_right

private def box27029_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram33_right 0 0 1 11 (138760534624664) false).map Grid.toRows)
private def box27029_5_gram41_left : Option (Grid 12) := box27029_5_gram41_leftRows.map Grid.ofRows
private theorem box27029_5_gram41_left_eq : splitChild? row27029Orientation.signs box27029_5_gram33_right 0 0 1 11 (138760534624664) false = box27029_5_gram41_left := by decide +kernel

private def box27029_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram33_right 0 0 1 11 (138760534624664) true).map Grid.toRows)
private def box27029_5_gram41_right : Option (Grid 12) := box27029_5_gram41_rightRows.map Grid.ofRows
private theorem box27029_5_gram41_right_eq : splitChild? row27029Orientation.signs box27029_5_gram33_right 0 0 1 11 (138760534624664) true = box27029_5_gram41_right := by decide +kernel

private def box27029_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram41_left.bind (run row27029Orientation.signs 4 0x32102150b430b031))).map Grid.toRows)
private def box27029_5_gram42_run0 : Option (Grid 12) := box27029_5_gram42_run0Rows.map Grid.ofRows
private theorem box27029_5_gram42_run0_eq : (box27029_5_gram41_left.bind (run row27029Orientation.signs 4 0x32102150b430b031)) = box27029_5_gram42_run0 := by decide +kernel

private theorem box27029_5_gram42_run : box27029_5_gram41_left.bind (run row27029Orientation.signs 4 0x32102150b430b031) = box27029_5_gram42_run0 :=
  box27029_5_gram42_run0_eq

private def box27029_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram42_run0 0 0 3 11 (-33948215468530) false).map Grid.toRows)
private def box27029_5_gram42_left : Option (Grid 12) := box27029_5_gram42_leftRows.map Grid.ofRows
private theorem box27029_5_gram42_left_eq : splitChild? row27029Orientation.signs box27029_5_gram42_run0 0 0 3 11 (-33948215468530) false = box27029_5_gram42_left := by decide +kernel

private def box27029_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram42_run0 0 0 3 11 (-33948215468530) true).map Grid.toRows)
private def box27029_5_gram42_right : Option (Grid 12) := box27029_5_gram42_rightRows.map Grid.ofRows
private theorem box27029_5_gram42_right_eq : splitChild? row27029Orientation.signs box27029_5_gram42_run0 0 0 3 11 (-33948215468530) true = box27029_5_gram42_right := by decide +kernel

private def box27029_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram42_left.bind (run row27029Orientation.signs 28 0x82712180827121808271218082712180827121808271218082712180827121808271218082712180428381438043a3b8a3b584b382b3b431))).map Grid.toRows)
private def box27029_5_gram43_run0 : Option (Grid 12) := box27029_5_gram43_run0Rows.map Grid.ofRows
private theorem box27029_5_gram43_run0_eq : (box27029_5_gram42_left.bind (run row27029Orientation.signs 28 0x82712180827121808271218082712180827121808271218082712180827121808271218082712180428381438043a3b8a3b584b382b3b431)) = box27029_5_gram43_run0 := by decide +kernel

private theorem box27029_5_gram43_run : box27029_5_gram42_left.bind (run row27029Orientation.signs 28 0x82712180827121808271218082712180827121808271218082712180827121808271218082712180428381438043a3b8a3b584b382b3b431) = box27029_5_gram43_run0 :=
  box27029_5_gram43_run0_eq

private def box27029_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram43_run0 0 0 1 11 (127553207298756) false).map Grid.toRows)
private def box27029_5_gram43_left : Option (Grid 12) := box27029_5_gram43_leftRows.map Grid.ofRows
private theorem box27029_5_gram43_left_eq : splitChild? row27029Orientation.signs box27029_5_gram43_run0 0 0 1 11 (127553207298756) false = box27029_5_gram43_left := by decide +kernel

private def box27029_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram43_run0 0 0 1 11 (127553207298756) true).map Grid.toRows)
private def box27029_5_gram43_right : Option (Grid 12) := box27029_5_gram43_rightRows.map Grid.ofRows
private theorem box27029_5_gram43_right_eq : splitChild? row27029Orientation.signs box27029_5_gram43_run0 0 0 1 11 (127553207298756) true = box27029_5_gram43_right := by decide +kernel

private def box27029_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram43_left.bind (run row27029Orientation.signs 32 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b842b6ba7532b4b253a17260b1b781a2514231b24021403210a1b842b6a3b463b481b3b2538143804342312180321064a9a4b884b380b353b18271b431b0312180))).map Grid.toRows)
private def box27029_5_gram44_run0 : Option (Grid 12) := box27029_5_gram44_run0Rows.map Grid.ofRows
private theorem box27029_5_gram44_run0_eq : (box27029_5_gram43_left.bind (run row27029Orientation.signs 32 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b842b6ba7532b4b253a17260b1b781a2514231b24021403210a1b842b6a3b463b481b3b2538143804342312180321064a9a4b884b380b353b18271b431b0312180)) = box27029_5_gram44_run0 := by decide +kernel

private def box27029_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram44_run0.bind (run row27029Orientation.signs 16 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b8))).map Grid.toRows)
private def box27029_5_gram44_run32 : Option (Grid 12) := box27029_5_gram44_run32Rows.map Grid.ofRows
private theorem box27029_5_gram44_run32_eq : (box27029_5_gram44_run0.bind (run row27029Orientation.signs 16 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b8)) = box27029_5_gram44_run32 := by decide +kernel

private theorem box27029_5_gram44_run : box27029_5_gram43_left.bind (run row27029Orientation.signs 48 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b842b6ba7532b4b253a17260b1b781a2514231b24021403210a1b842b6a3b463b481b3b2538143804342312180321064a9a4b884b380b353b18271b431b0312180) = box27029_5_gram44_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b842b6ba7532b4b253a17260b1b781a2514231b24021403210a1b842b6a3b463b481b3b2538143804342312180321064a9a4b884b380b353b18271b431b0312180 box27029_5_gram44_run0_eq (box27029_5_gram44_run32_eq)

def box27029_5_gram44 : Tree 12 := .close 48 0xa694a6b364b363b2a3828271b251a251b240824032402140423063203210a4b842b6ba7532b4b253a17260b1b781a2514231b24021403210a1b842b6a3b463b481b3b2538143804342312180321064a9a4b884b380b353b18271b431b0312180
private theorem box27029_5_gram44_checked : box27029_5_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram44_run (by decide +kernel)

private def box27029_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram43_right.bind (run row27029Orientation.signs 29 0x42b64231218064a9a6b3637276b18271734161b074a5a3b463b4b2538043325064a9a4b874b873b871b561b584b354b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_5_gram45_run0 : Option (Grid 12) := box27029_5_gram45_run0Rows.map Grid.ofRows
private theorem box27029_5_gram45_run0_eq : (box27029_5_gram43_right.bind (run row27029Orientation.signs 29 0x42b64231218064a9a6b3637276b18271734161b074a5a3b463b4b2538043325064a9a4b874b873b871b561b584b354b353b150b1b781b431b031)) = box27029_5_gram45_run0 := by decide +kernel

private theorem box27029_5_gram45_run : box27029_5_gram43_right.bind (run row27029Orientation.signs 29 0x42b64231218064a9a6b3637276b18271734161b074a5a3b463b4b2538043325064a9a4b874b873b871b561b584b354b353b150b1b781b431b031) = box27029_5_gram45_run0 :=
  box27029_5_gram45_run0_eq

def box27029_5_gram45 : Tree 12 := .close 29 0x42b64231218064a9a6b3637276b18271734161b074a5a3b463b4b2538043325064a9a4b874b873b871b561b584b354b353b150b1b781b431b031
private theorem box27029_5_gram45_checked : box27029_5_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram45_run (by decide +kernel)

def box27029_5_gram43 : Tree 12 := .split 28 0x82712180827121808271218082712180827121808271218082712180827121808271218082712180428381438043a3b8a3b584b382b3b431 1 11 (127553207298756) box27029_5_gram44 box27029_5_gram45
private theorem box27029_5_gram43_checked : box27029_5_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram43_run box27029_5_gram43_left_eq box27029_5_gram43_right_eq box27029_5_gram44_checked box27029_5_gram45_checked

private def box27029_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram42_right.bind (run row27029Orientation.signs 32 0xa082a081a251218082b3b253a172a2513210a172a251218082b3b253a17232102180a28782b3b253321061b0218082b3b253a0513280321042838043218063b884b382b380b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_5_gram46_run0 : Option (Grid 12) := box27029_5_gram46_run0Rows.map Grid.ofRows
private theorem box27029_5_gram46_run0_eq : (box27029_5_gram42_right.bind (run row27029Orientation.signs 32 0xa082a081a251218082b3b253a172a2513210a172a251218082b3b253a17232102180a28782b3b253321061b0218082b3b253a0513280321042838043218063b884b382b380b3b25353b150b1b431b031)) = box27029_5_gram46_run0 := by decide +kernel

private def box27029_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram46_run0.bind (run row27029Orientation.signs 8 0xa082a081a251218082b3b253a172a251))).map Grid.toRows)
private def box27029_5_gram46_run32 : Option (Grid 12) := box27029_5_gram46_run32Rows.map Grid.ofRows
private theorem box27029_5_gram46_run32_eq : (box27029_5_gram46_run0.bind (run row27029Orientation.signs 8 0xa082a081a251218082b3b253a172a251)) = box27029_5_gram46_run32 := by decide +kernel

private theorem box27029_5_gram46_run : box27029_5_gram42_right.bind (run row27029Orientation.signs 40 0xa082a081a251218082b3b253a172a2513210a172a251218082b3b253a17232102180a28782b3b253321061b0218082b3b253a0513280321042838043218063b884b382b380b3b25353b150b1b431b031) = box27029_5_gram46_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0xa082a081a251218082b3b253a172a2513210a172a251218082b3b253a17232102180a28782b3b253321061b0218082b3b253a0513280321042838043218063b884b382b380b3b25353b150b1b431b031 box27029_5_gram46_run0_eq (box27029_5_gram46_run32_eq)

private def box27029_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram46_run32 0 0 1 11 (127553207298756) false).map Grid.toRows)
private def box27029_5_gram46_left : Option (Grid 12) := box27029_5_gram46_leftRows.map Grid.ofRows
private theorem box27029_5_gram46_left_eq : splitChild? row27029Orientation.signs box27029_5_gram46_run32 0 0 1 11 (127553207298756) false = box27029_5_gram46_left := by decide +kernel

private def box27029_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram46_run32 0 0 1 11 (127553207298756) true).map Grid.toRows)
private def box27029_5_gram46_right : Option (Grid 12) := box27029_5_gram46_rightRows.map Grid.ofRows
private theorem box27029_5_gram46_right_eq : splitChild? row27029Orientation.signs box27029_5_gram46_run32 0 0 1 11 (127553207298756) true = box27029_5_gram46_right := by decide +kernel

private def box27029_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram46_left.bind (run row27029Orientation.signs 28 0x64a9a67565b364b36352762161b0a48032802180632063b465b382b380b3b2536372735276b165b173b153b1a0b160b1b431b031b72161b0))).map Grid.toRows)
private def box27029_5_gram47_run0 : Option (Grid 12) := box27029_5_gram47_run0Rows.map Grid.ofRows
private theorem box27029_5_gram47_run0_eq : (box27029_5_gram46_left.bind (run row27029Orientation.signs 28 0x64a9a67565b364b36352762161b0a48032802180632063b465b382b380b3b2536372735276b165b173b153b1a0b160b1b431b031b72161b0)) = box27029_5_gram47_run0 := by decide +kernel

private theorem box27029_5_gram47_run : box27029_5_gram46_left.bind (run row27029Orientation.signs 28 0x64a9a67565b364b36352762161b0a48032802180632063b465b382b380b3b2536372735276b165b173b153b1a0b160b1b431b031b72161b0) = box27029_5_gram47_run0 :=
  box27029_5_gram47_run0_eq

def box27029_5_gram47 : Tree 12 := .close 28 0x64a9a67565b364b36352762161b0a48032802180632063b465b382b380b3b2536372735276b165b173b153b1a0b160b1b431b031b72161b0
private theorem box27029_5_gram47_checked : box27029_5_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram47_run (by decide +kernel)

private def box27029_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram46_right.bind (run row27029Orientation.signs 32 0x42b6b25342312180321064a9a67565b3814380436372762161b02180a45073b571b561b563b4a0b484b354b382b3b25376b165b153b160b150b1b781b431b031a4803210))).map Grid.toRows)
private def box27029_5_gram48_run0 : Option (Grid 12) := box27029_5_gram48_run0Rows.map Grid.ofRows
private theorem box27029_5_gram48_run0_eq : (box27029_5_gram46_right.bind (run row27029Orientation.signs 32 0x42b6b25342312180321064a9a67565b3814380436372762161b02180a45073b571b561b563b4a0b484b354b382b3b25376b165b153b160b150b1b781b431b031a4803210)) = box27029_5_gram48_run0 := by decide +kernel

private def box27029_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram48_run0.bind (run row27029Orientation.signs 2 0x42b6b253))).map Grid.toRows)
private def box27029_5_gram48_run32 : Option (Grid 12) := box27029_5_gram48_run32Rows.map Grid.ofRows
private theorem box27029_5_gram48_run32_eq : (box27029_5_gram48_run0.bind (run row27029Orientation.signs 2 0x42b6b253)) = box27029_5_gram48_run32 := by decide +kernel

private theorem box27029_5_gram48_run : box27029_5_gram46_right.bind (run row27029Orientation.signs 34 0x42b6b25342312180321064a9a67565b3814380436372762161b02180a45073b571b561b563b4a0b484b354b382b3b25376b165b153b160b150b1b781b431b031a4803210) = box27029_5_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x42b6b25342312180321064a9a67565b3814380436372762161b02180a45073b571b561b563b4a0b484b354b382b3b25376b165b153b160b150b1b781b431b031a4803210 box27029_5_gram48_run0_eq (box27029_5_gram48_run32_eq)

def box27029_5_gram48 : Tree 12 := .close 34 0x42b6b25342312180321064a9a67565b3814380436372762161b02180a45073b571b561b563b4a0b484b354b382b3b25376b165b153b160b150b1b781b431b031a4803210
private theorem box27029_5_gram48_checked : box27029_5_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram48_run (by decide +kernel)

def box27029_5_gram46 : Tree 12 := .split 40 0xa082a081a251218082b3b253a172a2513210a172a251218082b3b253a17232102180a28782b3b253321061b0218082b3b253a0513280321042838043218063b884b382b380b3b25353b150b1b431b031 1 11 (127553207298756) box27029_5_gram47 box27029_5_gram48
private theorem box27029_5_gram46_checked : box27029_5_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram46_run box27029_5_gram46_left_eq box27029_5_gram46_right_eq box27029_5_gram47_checked box27029_5_gram48_checked

def box27029_5_gram42 : Tree 12 := .split 4 0x32102150b430b031 3 11 (-33948215468530) box27029_5_gram43 box27029_5_gram46
private theorem box27029_5_gram42_checked : box27029_5_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram42_run box27029_5_gram42_left_eq box27029_5_gram42_right_eq box27029_5_gram43_checked box27029_5_gram46_checked

private def box27029_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram41_right.bind (run row27029Orientation.signs 18 0x5410321063b8a1752175b05376b18671a051215073b571b561b550b1b781b451b051b031))).map Grid.toRows)
private def box27029_5_gram49_run0 : Option (Grid 12) := box27029_5_gram49_run0Rows.map Grid.ofRows
private theorem box27029_5_gram49_run0_eq : (box27029_5_gram41_right.bind (run row27029Orientation.signs 18 0x5410321063b8a1752175b05376b18671a051215073b571b561b550b1b781b451b051b031)) = box27029_5_gram49_run0 := by decide +kernel

private theorem box27029_5_gram49_run : box27029_5_gram41_right.bind (run row27029Orientation.signs 18 0x5410321063b8a1752175b05376b18671a051215073b571b561b550b1b781b451b051b031) = box27029_5_gram49_run0 :=
  box27029_5_gram49_run0_eq

private def box27029_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram49_run0 0 0 3 11 (-33948215468530) false).map Grid.toRows)
private def box27029_5_gram49_left : Option (Grid 12) := box27029_5_gram49_leftRows.map Grid.ofRows
private theorem box27029_5_gram49_left_eq : splitChild? row27029Orientation.signs box27029_5_gram49_run0 0 0 3 11 (-33948215468530) false = box27029_5_gram49_left := by decide +kernel

private def box27029_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram49_run0 0 0 3 11 (-33948215468530) true).map Grid.toRows)
private def box27029_5_gram49_right : Option (Grid 12) := box27029_5_gram49_rightRows.map Grid.ofRows
private theorem box27029_5_gram49_right_eq : splitChild? row27029Orientation.signs box27029_5_gram49_run0 0 0 3 11 (-33948215468530) true = box27029_5_gram49_right := by decide +kernel

private def box27029_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram49_left.bind (run row27029Orientation.signs 7 0xb451a28754b382b3b45173b8b431))).map Grid.toRows)
private def box27029_5_gram50_run0 : Option (Grid 12) := box27029_5_gram50_run0Rows.map Grid.ofRows
private theorem box27029_5_gram50_run0_eq : (box27029_5_gram49_left.bind (run row27029Orientation.signs 7 0xb451a28754b382b3b45173b8b431)) = box27029_5_gram50_run0 := by decide +kernel

private theorem box27029_5_gram50_run : box27029_5_gram49_left.bind (run row27029Orientation.signs 7 0xb451a28754b382b3b45173b8b431) = box27029_5_gram50_run0 :=
  box27029_5_gram50_run0_eq

private def box27029_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram50_run0 0 0 1 11 (149967861950571) false).map Grid.toRows)
private def box27029_5_gram50_left : Option (Grid 12) := box27029_5_gram50_leftRows.map Grid.ofRows
private theorem box27029_5_gram50_left_eq : splitChild? row27029Orientation.signs box27029_5_gram50_run0 0 0 1 11 (149967861950571) false = box27029_5_gram50_left := by decide +kernel

private def box27029_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram50_run0 0 0 1 11 (149967861950571) true).map Grid.toRows)
private def box27029_5_gram50_right : Option (Grid 12) := box27029_5_gram50_rightRows.map Grid.ofRows
private theorem box27029_5_gram50_right_eq : splitChild? row27029Orientation.signs box27029_5_gram50_run0 0 0 1 11 (149967861950571) true = box27029_5_gram50_right := by decide +kernel

private def box27029_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram50_left.bind (run row27029Orientation.signs 31 0x32b663b4b2a3ba53b271213064a9a3b832a8a3b4a6b3a4b3ba53a382a372a283a372a287a3b482b3b25363728271a3413250a4b8a1b584b350b1b431b031))).map Grid.toRows)
private def box27029_5_gram51_run0 : Option (Grid 12) := box27029_5_gram51_run0Rows.map Grid.ofRows
private theorem box27029_5_gram51_run0_eq : (box27029_5_gram50_left.bind (run row27029Orientation.signs 31 0x32b663b4b2a3ba53b271213064a9a3b832a8a3b4a6b3a4b3ba53a382a372a283a372a287a3b482b3b25363728271a3413250a4b8a1b584b350b1b431b031)) = box27029_5_gram51_run0 := by decide +kernel

private theorem box27029_5_gram51_run : box27029_5_gram50_left.bind (run row27029Orientation.signs 31 0x32b663b4b2a3ba53b271213064a9a3b832a8a3b4a6b3a4b3ba53a382a372a283a372a287a3b482b3b25363728271a3413250a4b8a1b584b350b1b431b031) = box27029_5_gram51_run0 :=
  box27029_5_gram51_run0_eq

def box27029_5_gram51 : Tree 12 := .close 31 0x32b663b4b2a3ba53b271213064a9a3b832a8a3b4a6b3a4b3ba53a382a372a283a372a287a3b482b3b25363728271a3413250a4b8a1b584b350b1b431b031
private theorem box27029_5_gram51_checked : box27029_5_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram51_run (by decide +kernel)

private def box27029_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram50_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba5363b2b271b451b251543163215321213064a932a8a3b4a4b3a382a37263728271a280a350a2872175a0b482b3b2538043a07276b1b4517031325073b871b561b584b354b380b350b1b781b051b431b031))).map Grid.toRows)
private def box27029_5_gram52_run0 : Option (Grid 12) := box27029_5_gram52_run0Rows.map Grid.ofRows
private theorem box27029_5_gram52_run0_eq : (box27029_5_gram50_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba5363b2b271b451b251543163215321213064a932a8a3b4a4b3a382a37263728271a280a350a2872175a0b482b3b2538043a07276b1b4517031325073b871b561b584b354b380b350b1b781b051b431b031)) = box27029_5_gram52_run0 := by decide +kernel

private def box27029_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram52_run0.bind (run row27029Orientation.signs 13 0xa694a6b3a4b364b3ba5363b2b271b451b2515431632153212130))).map Grid.toRows)
private def box27029_5_gram52_run32 : Option (Grid 12) := box27029_5_gram52_run32Rows.map Grid.ofRows
private theorem box27029_5_gram52_run32_eq : (box27029_5_gram52_run0.bind (run row27029Orientation.signs 13 0xa694a6b3a4b364b3ba5363b2b271b451b2515431632153212130)) = box27029_5_gram52_run32 := by decide +kernel

private theorem box27029_5_gram52_run : box27029_5_gram50_right.bind (run row27029Orientation.signs 45 0xa694a6b3a4b364b3ba5363b2b271b451b251543163215321213064a932a8a3b4a4b3a382a37263728271a280a350a2872175a0b482b3b2538043a07276b1b4517031325073b871b561b584b354b380b350b1b781b051b431b031) = box27029_5_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0xa694a6b3a4b364b3ba5363b2b271b451b251543163215321213064a932a8a3b4a4b3a382a37263728271a280a350a2872175a0b482b3b2538043a07276b1b4517031325073b871b561b584b354b380b350b1b781b051b431b031 box27029_5_gram52_run0_eq (box27029_5_gram52_run32_eq)

def box27029_5_gram52 : Tree 12 := .close 45 0xa694a6b3a4b364b3ba5363b2b271b451b251543163215321213064a932a8a3b4a4b3a382a37263728271a280a350a2872175a0b482b3b2538043a07276b1b4517031325073b871b561b584b354b380b350b1b781b051b431b031
private theorem box27029_5_gram52_checked : box27029_5_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram52_run (by decide +kernel)

def box27029_5_gram50 : Tree 12 := .split 7 0xb451a28754b382b3b45173b8b431 1 11 (149967861950571) box27029_5_gram51 box27029_5_gram52
private theorem box27029_5_gram50_checked : box27029_5_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram50_run box27029_5_gram50_left_eq box27029_5_gram50_right_eq box27029_5_gram51_checked box27029_5_gram52_checked

private def box27029_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram49_right.bind (run row27029Orientation.signs 32 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210a3b852a7ba7565b365b263727352a271b7212180321082b3b283b2538043a172a2812180321084b354b380b3b0438271b4312180b41063b882b380b3b253b031))).map Grid.toRows)
private def box27029_5_gram53_run0 : Option (Grid 12) := box27029_5_gram53_run0Rows.map Grid.ofRows
private theorem box27029_5_gram53_run0_eq : (box27029_5_gram49_right.bind (run row27029Orientation.signs 32 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210a3b852a7ba7565b365b263727352a271b7212180321082b3b283b2538043a172a2812180321084b354b380b3b0438271b4312180b41063b882b380b3b253b031)) = box27029_5_gram53_run0 := by decide +kernel

private def box27029_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram53_run0.bind (run row27029Orientation.signs 31 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210))).map Grid.toRows)
private def box27029_5_gram53_run32 : Option (Grid 12) := box27029_5_gram53_run32Rows.map Grid.ofRows
private theorem box27029_5_gram53_run32_eq : (box27029_5_gram53_run0.bind (run row27029Orientation.signs 31 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210)) = box27029_5_gram53_run32 := by decide +kernel

private theorem box27029_5_gram53_run : box27029_5_gram49_right.bind (run row27029Orientation.signs 63 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210a3b852a7ba7565b365b263727352a271b7212180321082b3b283b2538043a172a2812180321084b354b380b3b0438271b4312180b41063b882b380b3b253b031) = box27029_5_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 31 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210a3b852a7ba7565b365b263727352a271b7212180321082b3b283b2538043a172a2812180321084b354b380b3b0438271b4312180b41063b882b380b3b253b031 box27029_5_gram53_run0_eq (box27029_5_gram53_run32_eq)

def box27029_5_gram53 : Tree 12 := .close 63 0xa396a376a67593b463b4a694b964a4b364b3b46373526352a3b1762164a9ba75a675a3b465b363526152a451b721762176b365b3b253a172635261523210a3b852a7ba7565b365b263727352a271b7212180321082b3b283b2538043a172a2812180321084b354b380b3b0438271b4312180b41063b882b380b3b253b031
private theorem box27029_5_gram53_checked : box27029_5_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram53_run (by decide +kernel)

def box27029_5_gram49 : Tree 12 := .split 18 0x5410321063b8a1752175b05376b18671a051215073b571b561b550b1b781b451b051b031 3 11 (-33948215468530) box27029_5_gram50 box27029_5_gram53
private theorem box27029_5_gram49_checked : box27029_5_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram49_run box27029_5_gram49_left_eq box27029_5_gram49_right_eq box27029_5_gram50_checked box27029_5_gram53_checked

def box27029_5_gram41 : Tree 12 := .split 0 0x0 1 11 (138760534624664) box27029_5_gram42 box27029_5_gram49
private theorem box27029_5_gram41_checked : box27029_5_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram41_run box27029_5_gram41_left_eq box27029_5_gram41_right_eq box27029_5_gram42_checked box27029_5_gram49_checked

def box27029_5_gram33 : Tree 12 := .split 2 0xa1b5b051 3 11 (-48912876699373) box27029_5_gram34 box27029_5_gram41
private theorem box27029_5_gram33_checked : box27029_5_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram33_run box27029_5_gram33_left_eq box27029_5_gram33_right_eq box27029_5_gram34_checked box27029_5_gram41_checked

private def box27029_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram32_right.bind (run row27029Orientation.signs 5 0xb27550b1b781b051b031))).map Grid.toRows)
private def box27029_5_gram54_run0 : Option (Grid 12) := box27029_5_gram54_run0Rows.map Grid.ofRows
private theorem box27029_5_gram54_run0_eq : (box27029_5_gram32_right.bind (run row27029Orientation.signs 5 0xb27550b1b781b051b031)) = box27029_5_gram54_run0 := by decide +kernel

private theorem box27029_5_gram54_run : box27029_5_gram32_right.bind (run row27029Orientation.signs 5 0xb27550b1b781b051b031) = box27029_5_gram54_run0 :=
  box27029_5_gram54_run0_eq

private def box27029_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram54_run0 0 0 3 11 (-45796152432477) false).map Grid.toRows)
private def box27029_5_gram54_left : Option (Grid 12) := box27029_5_gram54_leftRows.map Grid.ofRows
private theorem box27029_5_gram54_left_eq : splitChild? row27029Orientation.signs box27029_5_gram54_run0 0 0 3 11 (-45796152432477) false = box27029_5_gram54_left := by decide +kernel

private def box27029_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram54_run0 0 0 3 11 (-45796152432477) true).map Grid.toRows)
private def box27029_5_gram54_right : Option (Grid 12) := box27029_5_gram54_rightRows.map Grid.ofRows
private theorem box27029_5_gram54_right_eq : splitChild? row27029Orientation.signs box27029_5_gram54_run0 0 0 3 11 (-45796152432477) true = box27029_5_gram54_right := by decide +kernel

private def box27029_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram54_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_5_gram55_run0 : Option (Grid 12) := box27029_5_gram55_run0Rows.map Grid.ofRows
private theorem box27029_5_gram55_run0_eq : (box27029_5_gram54_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_5_gram55_run0 := by decide +kernel

private theorem box27029_5_gram55_run : box27029_5_gram54_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_5_gram55_run0 :=
  box27029_5_gram55_run0_eq

def box27029_5_gram55 : Tree 12 := .close 1 0xb031
private theorem box27029_5_gram55_checked : box27029_5_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram55_run (by decide +kernel)

private def box27029_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram54_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431))).map Grid.toRows)
private def box27029_5_gram56_run0 : Option (Grid 12) := box27029_5_gram56_run0Rows.map Grid.ofRows
private theorem box27029_5_gram56_run0_eq : (box27029_5_gram54_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431)) = box27029_5_gram56_run0 := by decide +kernel

private theorem box27029_5_gram56_run : box27029_5_gram54_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431) = box27029_5_gram56_run0 :=
  box27029_5_gram56_run0_eq

private def box27029_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram56_run0 0 0 1 11 (183589843928294) false).map Grid.toRows)
private def box27029_5_gram56_left : Option (Grid 12) := box27029_5_gram56_leftRows.map Grid.ofRows
private theorem box27029_5_gram56_left_eq : splitChild? row27029Orientation.signs box27029_5_gram56_run0 0 0 1 11 (183589843928294) false = box27029_5_gram56_left := by decide +kernel

private def box27029_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram56_run0 0 0 1 11 (183589843928294) true).map Grid.toRows)
private def box27029_5_gram56_right : Option (Grid 12) := box27029_5_gram56_rightRows.map Grid.ofRows
private theorem box27029_5_gram56_right_eq : splitChild? row27029Orientation.signs box27029_5_gram56_run0 0 0 1 11 (183589843928294) true = box27029_5_gram56_right := by decide +kernel

private def box27029_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram56_left.bind (run row27029Orientation.signs 32 0x65b3635263b865b36352867161b565b3635265b3a0726352b451a280a0b465b354b365b26372a07273527032325063b8a28782b3b253804376b150b18671b451a051325071b561b584b354b380b3b04350b1b451b051b431))).map Grid.toRows)
private def box27029_5_gram57_run0 : Option (Grid 12) := box27029_5_gram57_run0Rows.map Grid.ofRows
private theorem box27029_5_gram57_run0_eq : (box27029_5_gram56_left.bind (run row27029Orientation.signs 32 0x65b3635263b865b36352867161b565b3635265b3a0726352b451a280a0b465b354b365b26372a07273527032325063b8a28782b3b253804376b150b18671b451a051325071b561b584b354b380b3b04350b1b451b051b431)) = box27029_5_gram57_run0 := by decide +kernel

private def box27029_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram57_run0.bind (run row27029Orientation.signs 12 0x65b3635263b865b36352867161b565b3635265b3a0726352))).map Grid.toRows)
private def box27029_5_gram57_run32 : Option (Grid 12) := box27029_5_gram57_run32Rows.map Grid.ofRows
private theorem box27029_5_gram57_run32_eq : (box27029_5_gram57_run0.bind (run row27029Orientation.signs 12 0x65b3635263b865b36352867161b565b3635265b3a0726352)) = box27029_5_gram57_run32 := by decide +kernel

private theorem box27029_5_gram57_run : box27029_5_gram56_left.bind (run row27029Orientation.signs 44 0x65b3635263b865b36352867161b565b3635265b3a0726352b451a280a0b465b354b365b26372a07273527032325063b8a28782b3b253804376b150b18671b451a051325071b561b584b354b380b3b04350b1b451b051b431) = box27029_5_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0x65b3635263b865b36352867161b565b3635265b3a0726352b451a280a0b465b354b365b26372a07273527032325063b8a28782b3b253804376b150b18671b451a051325071b561b584b354b380b3b04350b1b451b051b431 box27029_5_gram57_run0_eq (box27029_5_gram57_run32_eq)

private def box27029_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram57_run32 0 0 3 11 (-32389853335082) false).map Grid.toRows)
private def box27029_5_gram57_left : Option (Grid 12) := box27029_5_gram57_leftRows.map Grid.ofRows
private theorem box27029_5_gram57_left_eq : splitChild? row27029Orientation.signs box27029_5_gram57_run32 0 0 3 11 (-32389853335082) false = box27029_5_gram57_left := by decide +kernel

private def box27029_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram57_run32 0 0 3 11 (-32389853335082) true).map Grid.toRows)
private def box27029_5_gram57_right : Option (Grid 12) := box27029_5_gram57_rightRows.map Grid.ofRows
private theorem box27029_5_gram57_right_eq : splitChild? row27029Orientation.signs box27029_5_gram57_run32 0 0 3 11 (-32389853335082) true = box27029_5_gram57_right := by decide +kernel

private def box27029_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram57_left.bind (run row27029Orientation.signs 32 0x40a8a49680a4a694a6b3a4b380a2a382a372a07263526371703164b0a280a350325064b973b873b571b561b570b5ba75a0b465b384b382b380b3b783b0436352605250b1b431b031))).map Grid.toRows)
private def box27029_5_gram58_run0 : Option (Grid 12) := box27029_5_gram58_run0Rows.map Grid.ofRows
private theorem box27029_5_gram58_run0_eq : (box27029_5_gram57_left.bind (run row27029Orientation.signs 32 0x40a8a49680a4a694a6b3a4b380a2a382a372a07263526371703164b0a280a350325064b973b873b571b561b570b5ba75a0b465b384b382b380b3b783b0436352605250b1b431b031)) = box27029_5_gram58_run0 := by decide +kernel

private def box27029_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram58_run0.bind (run row27029Orientation.signs 4 0x40a8a49680a4a694))).map Grid.toRows)
private def box27029_5_gram58_run32 : Option (Grid 12) := box27029_5_gram58_run32Rows.map Grid.ofRows
private theorem box27029_5_gram58_run32_eq : (box27029_5_gram58_run0.bind (run row27029Orientation.signs 4 0x40a8a49680a4a694)) = box27029_5_gram58_run32 := by decide +kernel

private theorem box27029_5_gram58_run : box27029_5_gram57_left.bind (run row27029Orientation.signs 36 0x40a8a49680a4a694a6b3a4b380a2a382a372a07263526371703164b0a280a350325064b973b873b571b561b570b5ba75a0b465b384b382b380b3b783b0436352605250b1b431b031) = box27029_5_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0x40a8a49680a4a694a6b3a4b380a2a382a372a07263526371703164b0a280a350325064b973b873b571b561b570b5ba75a0b465b384b382b380b3b783b0436352605250b1b431b031 box27029_5_gram58_run0_eq (box27029_5_gram58_run32_eq)

def box27029_5_gram58 : Tree 12 := .close 36 0x40a8a49680a4a694a6b3a4b380a2a382a372a07263526371703164b0a280a350325064b973b873b571b561b570b5ba75a0b465b384b382b380b3b783b0436352605250b1b431b031
private theorem box27029_5_gram58_checked : box27029_5_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram58_run (by decide +kernel)

private def box27029_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram57_right.bind (run row27029Orientation.signs 27 0xb643635264b0b4a0b460325064a9ba75a67576b365b36053a082b7526352605250b1a4b0a28063b873b565b382b380b3b253b043b431))).map Grid.toRows)
private def box27029_5_gram59_run0 : Option (Grid 12) := box27029_5_gram59_run0Rows.map Grid.ofRows
private theorem box27029_5_gram59_run0_eq : (box27029_5_gram57_right.bind (run row27029Orientation.signs 27 0xb643635264b0b4a0b460325064a9ba75a67576b365b36053a082b7526352605250b1a4b0a28063b873b565b382b380b3b253b043b431)) = box27029_5_gram59_run0 := by decide +kernel

private theorem box27029_5_gram59_run : box27029_5_gram57_right.bind (run row27029Orientation.signs 27 0xb643635264b0b4a0b460325064a9ba75a67576b365b36053a082b7526352605250b1a4b0a28063b873b565b382b380b3b253b043b431) = box27029_5_gram59_run0 :=
  box27029_5_gram59_run0_eq

def box27029_5_gram59 : Tree 12 := .close 27 0xb643635264b0b4a0b460325064a9ba75a67576b365b36053a082b7526352605250b1a4b0a28063b873b565b382b380b3b253b043b431
private theorem box27029_5_gram59_checked : box27029_5_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram59_run (by decide +kernel)

def box27029_5_gram57 : Tree 12 := .split 44 0x65b3635263b865b36352867161b565b3635265b3a0726352b451a280a0b465b354b365b26372a07273527032325063b8a28782b3b253804376b150b18671b451a051325071b561b584b354b380b3b04350b1b451b051b431 3 11 (-32389853335082) box27029_5_gram58 box27029_5_gram59
private theorem box27029_5_gram57_checked : box27029_5_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram57_run box27029_5_gram57_left_eq box27029_5_gram57_right_eq box27029_5_gram58_checked box27029_5_gram59_checked

private def box27029_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram56_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_5_gram60_run0 : Option (Grid 12) := box27029_5_gram60_run0Rows.map Grid.ofRows
private theorem box27029_5_gram60_run0_eq : (box27029_5_gram56_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_5_gram60_run0 := by decide +kernel

private theorem box27029_5_gram60_run : box27029_5_gram56_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_5_gram60_run0 :=
  box27029_5_gram60_run0_eq

def box27029_5_gram60 : Tree 12 := .close 1 0xb031
private theorem box27029_5_gram60_checked : box27029_5_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram60_run (by decide +kernel)

def box27029_5_gram56 : Tree 12 := .split 5 0x54b0b43073b5b043b431 1 11 (183589843928294) box27029_5_gram57 box27029_5_gram60
private theorem box27029_5_gram56_checked : box27029_5_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram56_run box27029_5_gram56_left_eq box27029_5_gram56_right_eq box27029_5_gram57_checked box27029_5_gram60_checked

def box27029_5_gram54 : Tree 12 := .split 5 0xb27550b1b781b051b031 3 11 (-45796152432477) box27029_5_gram55 box27029_5_gram56
private theorem box27029_5_gram54_checked : box27029_5_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram54_run box27029_5_gram54_left_eq box27029_5_gram54_right_eq box27029_5_gram55_checked box27029_5_gram56_checked

def box27029_5_gram32 : Tree 12 := .split 0 0x0 1 11 (161175189276479) box27029_5_gram33 box27029_5_gram54
private theorem box27029_5_gram32_checked : box27029_5_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram32_run box27029_5_gram32_left_eq box27029_5_gram32_right_eq box27029_5_gram33_checked box27029_5_gram54_checked

def box27029_5_gram28 : Tree 12 := .split 4 0x867161b5b781b351 3 11 (-78842199161060) box27029_5_gram29 box27029_5_gram32
theorem box27029_5_gram28_checked : box27029_5_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram28_run box27029_5_gram28_left_eq box27029_5_gram28_right_eq box27029_5_gram29_checked box27029_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
