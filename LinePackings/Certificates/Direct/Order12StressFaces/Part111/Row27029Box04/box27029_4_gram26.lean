module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.Bounds

/-! # Gram checks for row 27029 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
private def box27029_4_gram26_run0 : Option (Grid 12) := box27029_4_gram26_run0Rows.map Grid.ofRows
private theorem box27029_4_gram26_run0_eq : (box27029_4_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_4_gram26_run0 := by decide +kernel

private theorem box27029_4_gram26_run : box27029_4_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_4_gram26_run0 :=
  box27029_4_gram26_run0_eq

private def box27029_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram26_run0 0 0 3 11 (-79278967819314) false).map Grid.toRows)
private def box27029_4_gram26_left : Option (Grid 12) := box27029_4_gram26_leftRows.map Grid.ofRows
private theorem box27029_4_gram26_left_eq : splitChild? row27029Orientation.signs box27029_4_gram26_run0 0 0 3 11 (-79278967819314) false = box27029_4_gram26_left := by decide +kernel

private def box27029_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram26_run0 0 0 3 11 (-79278967819314) true).map Grid.toRows)
private def box27029_4_gram26_right : Option (Grid 12) := box27029_4_gram26_rightRows.map Grid.ofRows
private theorem box27029_4_gram26_right_eq : splitChild? row27029Orientation.signs box27029_4_gram26_run0 0 0 3 11 (-79278967819314) true = box27029_4_gram26_right := by decide +kernel

private def box27029_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram26_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5))).map Grid.toRows)
private def box27029_4_gram27_run0 : Option (Grid 12) := box27029_4_gram27_run0Rows.map Grid.ofRows
private theorem box27029_4_gram27_run0_eq : (box27029_4_gram26_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5)) = box27029_4_gram27_run0 := by decide +kernel

private theorem box27029_4_gram27_run : box27029_4_gram26_left.bind (run row27029Orientation.signs 6 0xb051a051a153a053a3b8a3b5) = box27029_4_gram27_run0 :=
  box27029_4_gram27_run0_eq

private def box27029_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram27_run0 0 0 1 11 (147820542925852) false).map Grid.toRows)
private def box27029_4_gram27_left : Option (Grid 12) := box27029_4_gram27_leftRows.map Grid.ofRows
private theorem box27029_4_gram27_left_eq : splitChild? row27029Orientation.signs box27029_4_gram27_run0 0 0 1 11 (147820542925852) false = box27029_4_gram27_left := by decide +kernel

private def box27029_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram27_run0 0 0 1 11 (147820542925852) true).map Grid.toRows)
private def box27029_4_gram27_right : Option (Grid 12) := box27029_4_gram27_rightRows.map Grid.ofRows
private theorem box27029_4_gram27_right_eq : splitChild? row27029Orientation.signs box27029_4_gram27_run0 0 0 1 11 (147820542925852) true = box27029_4_gram27_right := by decide +kernel

private def box27029_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram27_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031))).map Grid.toRows)
private def box27029_4_gram28_run0 : Option (Grid 12) := box27029_4_gram28_run0Rows.map Grid.ofRows
private theorem box27029_4_gram28_run0_eq : (box27029_4_gram27_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031)) = box27029_4_gram28_run0 := by decide +kernel

private theorem box27029_4_gram28_run : box27029_4_gram27_left.bind (run row27029Orientation.signs 7 0xa341a431a143a341a4b0b431b031) = box27029_4_gram28_run0 :=
  box27029_4_gram28_run0_eq

def box27029_4_gram28 : Tree 12 := .close 7 0xa341a431a143a341a4b0b431b031
private theorem box27029_4_gram28_checked : box27029_4_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram28_run (by decide +kernel)

private def box27029_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram27_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_4_gram29_run0 : Option (Grid 12) := box27029_4_gram29_run0Rows.map Grid.ofRows
private theorem box27029_4_gram29_run0_eq : (box27029_4_gram27_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_4_gram29_run0 := by decide +kernel

private theorem box27029_4_gram29_run : box27029_4_gram27_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_4_gram29_run0 :=
  box27029_4_gram29_run0_eq

def box27029_4_gram29 : Tree 12 := .close 1 0xb031
private theorem box27029_4_gram29_checked : box27029_4_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram29_run (by decide +kernel)

def box27029_4_gram27 : Tree 12 := .split 6 0xb051a051a153a053a3b8a3b5 1 11 (147820542925852) box27029_4_gram28 box27029_4_gram29
private theorem box27029_4_gram27_checked : box27029_4_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram27_run box27029_4_gram27_left_eq box27029_4_gram27_right_eq box27029_4_gram28_checked box27029_4_gram29_checked

private theorem box27029_4_gram30_run : box27029_4_gram26_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram26_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram26_right

private def box27029_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram26_right 0 0 1 11 (160412359893806) false).map Grid.toRows)
private def box27029_4_gram30_left : Option (Grid 12) := box27029_4_gram30_leftRows.map Grid.ofRows
private theorem box27029_4_gram30_left_eq : splitChild? row27029Orientation.signs box27029_4_gram26_right 0 0 1 11 (160412359893806) false = box27029_4_gram30_left := by decide +kernel

private def box27029_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram26_right 0 0 1 11 (160412359893806) true).map Grid.toRows)
private def box27029_4_gram30_right : Option (Grid 12) := box27029_4_gram30_rightRows.map Grid.ofRows
private theorem box27029_4_gram30_right_eq : splitChild? row27029Orientation.signs box27029_4_gram26_right 0 0 1 11 (160412359893806) true = box27029_4_gram30_right := by decide +kernel

private def box27029_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram30_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_4_gram31_run0 : Option (Grid 12) := box27029_4_gram31_run0Rows.map Grid.ofRows
private theorem box27029_4_gram31_run0_eq : (box27029_4_gram30_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_4_gram31_run0 := by decide +kernel

private theorem box27029_4_gram31_run : box27029_4_gram30_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_4_gram31_run0 :=
  box27029_4_gram31_run0_eq

private def box27029_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram31_run0 0 0 3 11 (-48591953873612) false).map Grid.toRows)
private def box27029_4_gram31_left : Option (Grid 12) := box27029_4_gram31_leftRows.map Grid.ofRows
private theorem box27029_4_gram31_left_eq : splitChild? row27029Orientation.signs box27029_4_gram31_run0 0 0 3 11 (-48591953873612) false = box27029_4_gram31_left := by decide +kernel

private def box27029_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram31_run0 0 0 3 11 (-48591953873612) true).map Grid.toRows)
private def box27029_4_gram31_right : Option (Grid 12) := box27029_4_gram31_rightRows.map Grid.ofRows
private theorem box27029_4_gram31_right_eq : splitChild? row27029Orientation.signs box27029_4_gram31_run0 0 0 3 11 (-48591953873612) true = box27029_4_gram31_right := by decide +kernel

private def box27029_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram31_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_4_gram32_run0 : Option (Grid 12) := box27029_4_gram32_run0Rows.map Grid.ofRows
private theorem box27029_4_gram32_run0_eq : (box27029_4_gram31_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_4_gram32_run0 := by decide +kernel

private theorem box27029_4_gram32_run : box27029_4_gram31_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_4_gram32_run0 :=
  box27029_4_gram32_run0_eq

private def box27029_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram32_run0 0 0 1 11 (137801008504120) false).map Grid.toRows)
private def box27029_4_gram32_left : Option (Grid 12) := box27029_4_gram32_leftRows.map Grid.ofRows
private theorem box27029_4_gram32_left_eq : splitChild? row27029Orientation.signs box27029_4_gram32_run0 0 0 1 11 (137801008504120) false = box27029_4_gram32_left := by decide +kernel

private def box27029_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram32_run0 0 0 1 11 (137801008504120) true).map Grid.toRows)
private def box27029_4_gram32_right : Option (Grid 12) := box27029_4_gram32_rightRows.map Grid.ofRows
private theorem box27029_4_gram32_right_eq : splitChild? row27029Orientation.signs box27029_4_gram32_run0 0 0 1 11 (137801008504120) true = box27029_4_gram32_right := by decide +kernel

private def box27029_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram32_left.bind (run row27029Orientation.signs 3 0xa1b550b1b031))).map Grid.toRows)
private def box27029_4_gram33_run0 : Option (Grid 12) := box27029_4_gram33_run0Rows.map Grid.ofRows
private theorem box27029_4_gram33_run0_eq : (box27029_4_gram32_left.bind (run row27029Orientation.signs 3 0xa1b550b1b031)) = box27029_4_gram33_run0 := by decide +kernel

private theorem box27029_4_gram33_run : box27029_4_gram32_left.bind (run row27029Orientation.signs 3 0xa1b550b1b031) = box27029_4_gram33_run0 :=
  box27029_4_gram33_run0_eq

private def box27029_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram33_run0 0 0 3 11 (-63935460846463) false).map Grid.toRows)
private def box27029_4_gram33_left : Option (Grid 12) := box27029_4_gram33_leftRows.map Grid.ofRows
private theorem box27029_4_gram33_left_eq : splitChild? row27029Orientation.signs box27029_4_gram33_run0 0 0 3 11 (-63935460846463) false = box27029_4_gram33_left := by decide +kernel

private def box27029_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram33_run0 0 0 3 11 (-63935460846463) true).map Grid.toRows)
private def box27029_4_gram33_right : Option (Grid 12) := box27029_4_gram33_rightRows.map Grid.ofRows
private theorem box27029_4_gram33_right_eq : splitChild? row27029Orientation.signs box27029_4_gram33_run0 0 0 3 11 (-63935460846463) true = box27029_4_gram33_right := by decide +kernel

private def box27029_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram33_left.bind (run row27029Orientation.signs 21 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1b451a051a3b8b053b04350b1b431b031))).map Grid.toRows)
private def box27029_4_gram34_run0 : Option (Grid 12) := box27029_4_gram34_run0Rows.map Grid.ofRows
private theorem box27029_4_gram34_run0_eq : (box27029_4_gram33_left.bind (run row27029Orientation.signs 21 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1b451a051a3b8b053b04350b1b431b031)) = box27029_4_gram34_run0 := by decide +kernel

private theorem box27029_4_gram34_run : box27029_4_gram33_left.bind (run row27029Orientation.signs 21 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1b451a051a3b8b053b04350b1b431b031) = box27029_4_gram34_run0 :=
  box27029_4_gram34_run0_eq

def box27029_4_gram34 : Tree 12 := .close 21 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1b451a051a3b8b053b04350b1b431b031
private theorem box27029_4_gram34_checked : box27029_4_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram34_run (by decide +kernel)

private def box27029_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram33_right.bind (run row27029Orientation.signs 7 0x4230b451b0313250b05350b1b053))).map Grid.toRows)
private def box27029_4_gram35_run0 : Option (Grid 12) := box27029_4_gram35_run0Rows.map Grid.ofRows
private theorem box27029_4_gram35_run0_eq : (box27029_4_gram33_right.bind (run row27029Orientation.signs 7 0x4230b451b0313250b05350b1b053)) = box27029_4_gram35_run0 := by decide +kernel

private theorem box27029_4_gram35_run : box27029_4_gram33_right.bind (run row27029Orientation.signs 7 0x4230b451b0313250b05350b1b053) = box27029_4_gram35_run0 :=
  box27029_4_gram35_run0_eq

private def box27029_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram35_run0 0 0 1 11 (126495332809277) false).map Grid.toRows)
private def box27029_4_gram35_left : Option (Grid 12) := box27029_4_gram35_leftRows.map Grid.ofRows
private theorem box27029_4_gram35_left_eq : splitChild? row27029Orientation.signs box27029_4_gram35_run0 0 0 1 11 (126495332809277) false = box27029_4_gram35_left := by decide +kernel

private def box27029_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram35_run0 0 0 1 11 (126495332809277) true).map Grid.toRows)
private def box27029_4_gram35_right : Option (Grid 12) := box27029_4_gram35_rightRows.map Grid.ofRows
private theorem box27029_4_gram35_right_eq : splitChild? row27029Orientation.signs box27029_4_gram35_run0 0 0 1 11 (126495332809277) true = box27029_4_gram35_right := by decide +kernel

private def box27029_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram35_left.bind (run row27029Orientation.signs 31 0x42a992b6b9a49254a4b354b3b4a3ba53a25392534250a3b842b6a3b495a4b253a341423121b0325064a9a4b893b484b354b3b25353b150b1b431b031b410))).map Grid.toRows)
private def box27029_4_gram36_run0 : Option (Grid 12) := box27029_4_gram36_run0Rows.map Grid.ofRows
private theorem box27029_4_gram36_run0_eq : (box27029_4_gram35_left.bind (run row27029Orientation.signs 31 0x42a992b6b9a49254a4b354b3b4a3ba53a25392534250a3b842b6a3b495a4b253a341423121b0325064a9a4b893b484b354b3b25353b150b1b431b031b410)) = box27029_4_gram36_run0 := by decide +kernel

private theorem box27029_4_gram36_run : box27029_4_gram35_left.bind (run row27029Orientation.signs 31 0x42a992b6b9a49254a4b354b3b4a3ba53a25392534250a3b842b6a3b495a4b253a341423121b0325064a9a4b893b484b354b3b25353b150b1b431b031b410) = box27029_4_gram36_run0 :=
  box27029_4_gram36_run0_eq

def box27029_4_gram36 : Tree 12 := .close 31 0x42a992b6b9a49254a4b354b3b4a3ba53a25392534250a3b842b6a3b495a4b253a341423121b0325064a9a4b893b484b354b3b25353b150b1b431b031b410
private theorem box27029_4_gram36_checked : box27029_4_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram36_run (by decide +kernel)

private def box27029_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram35_right.bind (run row27029Orientation.signs 16 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031b410))).map Grid.toRows)
private def box27029_4_gram37_run0 : Option (Grid 12) := box27029_4_gram37_run0Rows.map Grid.ofRows
private theorem box27029_4_gram37_run0_eq : (box27029_4_gram35_right.bind (run row27029Orientation.signs 16 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031b410)) = box27029_4_gram37_run0 := by decide +kernel

private theorem box27029_4_gram37_run : box27029_4_gram35_right.bind (run row27029Orientation.signs 16 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031b410) = box27029_4_gram37_run0 :=
  box27029_4_gram37_run0_eq

def box27029_4_gram37 : Tree 12 := .close 16 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031b410
private theorem box27029_4_gram37_checked : box27029_4_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram37_run (by decide +kernel)

def box27029_4_gram35 : Tree 12 := .split 7 0x4230b451b0313250b05350b1b053 1 11 (126495332809277) box27029_4_gram36 box27029_4_gram37
private theorem box27029_4_gram35_checked : box27029_4_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram35_run box27029_4_gram35_left_eq box27029_4_gram35_right_eq box27029_4_gram36_checked box27029_4_gram37_checked

def box27029_4_gram33 : Tree 12 := .split 3 0xa1b550b1b031 3 11 (-63935460846463) box27029_4_gram34 box27029_4_gram35
private theorem box27029_4_gram33_checked : box27029_4_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram33_run box27029_4_gram33_left_eq box27029_4_gram33_right_eq box27029_4_gram34_checked box27029_4_gram35_checked

private def box27029_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram32_right.bind (run row27029Orientation.signs 32 0xa340a3b8ba83a043a072703173a5a3b4a4b3a253a341a4b3a153a3b8a372a253b451a341a481547174313250a4b874b8a175a0b484b3b451a051541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_4_gram38_run0 : Option (Grid 12) := box27029_4_gram38_run0Rows.map Grid.ofRows
private theorem box27029_4_gram38_run0_eq : (box27029_4_gram32_right.bind (run row27029Orientation.signs 32 0xa340a3b8ba83a043a072703173a5a3b4a4b3a253a341a4b3a153a3b8a372a253b451a341a481547174313250a4b874b8a175a0b484b3b451a051541073b871b550b1b781b051b431b031)) = box27029_4_gram38_run0 := by decide +kernel

private def box27029_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram38_run0.bind (run row27029Orientation.signs 5 0xa340a3b8ba83a043a072))).map Grid.toRows)
private def box27029_4_gram38_run32 : Option (Grid 12) := box27029_4_gram38_run32Rows.map Grid.ofRows
private theorem box27029_4_gram38_run32_eq : (box27029_4_gram38_run0.bind (run row27029Orientation.signs 5 0xa340a3b8ba83a043a072)) = box27029_4_gram38_run32 := by decide +kernel

private theorem box27029_4_gram38_run : box27029_4_gram32_right.bind (run row27029Orientation.signs 37 0xa340a3b8ba83a043a072703173a5a3b4a4b3a253a341a4b3a153a3b8a372a253b451a341a481547174313250a4b874b8a175a0b484b3b451a051541073b871b550b1b781b051b431b031) = box27029_4_gram38_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0xa340a3b8ba83a043a072703173a5a3b4a4b3a253a341a4b3a153a3b8a372a253b451a341a481547174313250a4b874b8a175a0b484b3b451a051541073b871b550b1b781b051b431b031 box27029_4_gram38_run0_eq (box27029_4_gram38_run32_eq)

def box27029_4_gram38 : Tree 12 := .close 37 0xa340a3b8ba83a043a072703173a5a3b4a4b3a253a341a4b3a153a3b8a372a253b451a341a481547174313250a4b874b8a175a0b484b3b451a051541073b871b550b1b781b051b431b031
private theorem box27029_4_gram38_checked : box27029_4_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram38_run (by decide +kernel)

def box27029_4_gram32 : Tree 12 := .split 1 0xa3b5 1 11 (137801008504120) box27029_4_gram33 box27029_4_gram38
private theorem box27029_4_gram32_checked : box27029_4_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram32_run box27029_4_gram32_left_eq box27029_4_gram32_right_eq box27029_4_gram33_checked box27029_4_gram38_checked

private theorem box27029_4_gram39_run : box27029_4_gram31_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram31_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram31_right

private def box27029_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram31_right 0 0 1 11 (137801008504120) false).map Grid.toRows)
private def box27029_4_gram39_left : Option (Grid 12) := box27029_4_gram39_leftRows.map Grid.ofRows
private theorem box27029_4_gram39_left_eq : splitChild? row27029Orientation.signs box27029_4_gram31_right 0 0 1 11 (137801008504120) false = box27029_4_gram39_left := by decide +kernel

private def box27029_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram31_right 0 0 1 11 (137801008504120) true).map Grid.toRows)
private def box27029_4_gram39_right : Option (Grid 12) := box27029_4_gram39_rightRows.map Grid.ofRows
private theorem box27029_4_gram39_right_eq : splitChild? row27029Orientation.signs box27029_4_gram31_right 0 0 1 11 (137801008504120) true = box27029_4_gram39_right := by decide +kernel

private def box27029_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram39_left.bind (run row27029Orientation.signs 2 0xb430b031))).map Grid.toRows)
private def box27029_4_gram40_run0 : Option (Grid 12) := box27029_4_gram40_run0Rows.map Grid.ofRows
private theorem box27029_4_gram40_run0_eq : (box27029_4_gram39_left.bind (run row27029Orientation.signs 2 0xb430b031)) = box27029_4_gram40_run0 := by decide +kernel

private theorem box27029_4_gram40_run : box27029_4_gram39_left.bind (run row27029Orientation.signs 2 0xb430b031) = box27029_4_gram40_run0 :=
  box27029_4_gram40_run0_eq

private def box27029_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram40_run0 0 0 3 11 (-33248446900761) false).map Grid.toRows)
private def box27029_4_gram40_left : Option (Grid 12) := box27029_4_gram40_leftRows.map Grid.ofRows
private theorem box27029_4_gram40_left_eq : splitChild? row27029Orientation.signs box27029_4_gram40_run0 0 0 3 11 (-33248446900761) false = box27029_4_gram40_left := by decide +kernel

private def box27029_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram40_run0 0 0 3 11 (-33248446900761) true).map Grid.toRows)
private def box27029_4_gram40_right : Option (Grid 12) := box27029_4_gram40_rightRows.map Grid.ofRows
private theorem box27029_4_gram40_right_eq : splitChild? row27029Orientation.signs box27029_4_gram40_run0 0 0 3 11 (-33248446900761) true = box27029_4_gram40_right := by decide +kernel

private def box27029_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram40_left.bind (run row27029Orientation.signs 20 0x8271218082712180827121808271218082712180827121808271218042838143804384b382b3b431))).map Grid.toRows)
private def box27029_4_gram41_run0 : Option (Grid 12) := box27029_4_gram41_run0Rows.map Grid.ofRows
private theorem box27029_4_gram41_run0_eq : (box27029_4_gram40_left.bind (run row27029Orientation.signs 20 0x8271218082712180827121808271218082712180827121808271218042838143804384b382b3b431)) = box27029_4_gram41_run0 := by decide +kernel

private theorem box27029_4_gram41_run : box27029_4_gram40_left.bind (run row27029Orientation.signs 20 0x8271218082712180827121808271218082712180827121808271218042838143804384b382b3b431) = box27029_4_gram41_run0 :=
  box27029_4_gram41_run0_eq

private def box27029_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram41_run0 0 0 1 11 (126495332809277) false).map Grid.toRows)
private def box27029_4_gram41_left : Option (Grid 12) := box27029_4_gram41_leftRows.map Grid.ofRows
private theorem box27029_4_gram41_left_eq : splitChild? row27029Orientation.signs box27029_4_gram41_run0 0 0 1 11 (126495332809277) false = box27029_4_gram41_left := by decide +kernel

private def box27029_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram41_run0 0 0 1 11 (126495332809277) true).map Grid.toRows)
private def box27029_4_gram41_right : Option (Grid 12) := box27029_4_gram41_rightRows.map Grid.ofRows
private theorem box27029_4_gram41_right_eq : splitChild? row27029Orientation.signs box27029_4_gram41_run0 0 0 1 11 (126495332809277) true = box27029_4_gram41_right := by decide +kernel

private def box27029_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram41_left.bind (run row27029Orientation.signs 32 0xba93b963ba5363b26352b2513241b24021403210a3b8a3b742b673b5ba75a3b463b4a39465b3b25365b163b1b781423161b02180321064a9a4b893b463b481b380b353b18271b431b0312180))).map Grid.toRows)
private def box27029_4_gram42_run0 : Option (Grid 12) := box27029_4_gram42_run0Rows.map Grid.ofRows
private theorem box27029_4_gram42_run0_eq : (box27029_4_gram41_left.bind (run row27029Orientation.signs 32 0xba93b963ba5363b26352b2513241b24021403210a3b8a3b742b673b5ba75a3b463b4a39465b3b25365b163b1b781423161b02180321064a9a4b893b463b481b380b353b18271b431b0312180)) = box27029_4_gram42_run0 := by decide +kernel

private def box27029_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram42_run0.bind (run row27029Orientation.signs 6 0xba93b963ba5363b26352b251))).map Grid.toRows)
private def box27029_4_gram42_run32 : Option (Grid 12) := box27029_4_gram42_run32Rows.map Grid.ofRows
private theorem box27029_4_gram42_run32_eq : (box27029_4_gram42_run0.bind (run row27029Orientation.signs 6 0xba93b963ba5363b26352b251)) = box27029_4_gram42_run32 := by decide +kernel

private theorem box27029_4_gram42_run : box27029_4_gram41_left.bind (run row27029Orientation.signs 38 0xba93b963ba5363b26352b2513241b24021403210a3b8a3b742b673b5ba75a3b463b4a39465b3b25365b163b1b781423161b02180321064a9a4b893b463b481b380b353b18271b431b0312180) = box27029_4_gram42_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0xba93b963ba5363b26352b2513241b24021403210a3b8a3b742b673b5ba75a3b463b4a39465b3b25365b163b1b781423161b02180321064a9a4b893b463b481b380b353b18271b431b0312180 box27029_4_gram42_run0_eq (box27029_4_gram42_run32_eq)

def box27029_4_gram42 : Tree 12 := .close 38 0xba93b963ba5363b26352b2513241b24021403210a3b8a3b742b673b5ba75a3b463b4a39465b3b25365b163b1b781423161b02180321064a9a4b893b463b481b380b353b18271b431b0312180
private theorem box27029_4_gram42_checked : box27029_4_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram42_run (by decide +kernel)

private def box27029_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram41_right.bind (run row27029Orientation.signs 32 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241423154216350214042b6a3b463b465b3b2538143637276b165b160b1a341423161b02180325064a9a4b873b873b571b561b563b484b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_4_gram43_run0 : Option (Grid 12) := box27029_4_gram43_run0Rows.map Grid.ofRows
private theorem box27029_4_gram43_run0_eq : (box27029_4_gram41_right.bind (run row27029Orientation.signs 32 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241423154216350214042b6a3b463b465b3b2538143637276b165b160b1a341423161b02180325064a9a4b873b873b571b561b563b484b353b150b1b781b431b031)) = box27029_4_gram43_run0 := by decide +kernel

private def box27029_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram43_run0.bind (run row27029Orientation.signs 13 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241))).map Grid.toRows)
private def box27029_4_gram43_run32 : Option (Grid 12) := box27029_4_gram43_run32Rows.map Grid.ofRows
private theorem box27029_4_gram43_run32_eq : (box27029_4_gram43_run0.bind (run row27029Orientation.signs 13 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241)) = box27029_4_gram43_run32 := by decide +kernel

private theorem box27029_4_gram43_run : box27029_4_gram41_right.bind (run row27029Orientation.signs 45 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241423154216350214042b6a3b463b465b3b2538143637276b165b160b1a341423161b02180325064a9a4b873b873b571b561b563b484b353b150b1b781b431b031) = box27029_4_gram43_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241423154216350214042b6a3b463b465b3b2538143637276b165b160b1a341423161b02180325064a9a4b873b873b571b561b563b484b353b150b1b781b431b031 box27029_4_gram43_run0_eq (box27029_4_gram43_run32_eq)

def box27029_4_gram43 : Tree 12 := .close 45 0x654264a942b6a694a6b365b364b3a3726352a2818271b2513241423154216350214042b6a3b463b465b3b2538143637276b165b160b1a341423161b02180325064a9a4b873b873b571b561b563b484b353b150b1b781b431b031
private theorem box27029_4_gram43_checked : box27029_4_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram43_run (by decide +kernel)

def box27029_4_gram41 : Tree 12 := .split 20 0x8271218082712180827121808271218082712180827121808271218042838143804384b382b3b431 1 11 (126495332809277) box27029_4_gram42 box27029_4_gram43
private theorem box27029_4_gram41_checked : box27029_4_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram41_run box27029_4_gram41_left_eq box27029_4_gram41_right_eq box27029_4_gram42_checked box27029_4_gram43_checked

private def box27029_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram40_right.bind (run row27029Orientation.signs 32 0xa082a081a25182b3b253a172a2512180321082b3b253a1722180321082b3b25321803210a28782b3b2533280218032104283804360b1a051218063b484b382b380b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_4_gram44_run0 : Option (Grid 12) := box27029_4_gram44_run0Rows.map Grid.ofRows
private theorem box27029_4_gram44_run0_eq : (box27029_4_gram40_right.bind (run row27029Orientation.signs 32 0xa082a081a25182b3b253a172a2512180321082b3b253a1722180321082b3b25321803210a28782b3b2533280218032104283804360b1a051218063b484b382b380b3b25353b150b1b431b031)) = box27029_4_gram44_run0 := by decide +kernel

private def box27029_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram44_run0.bind (run row27029Orientation.signs 6 0xa082a081a25182b3b253a172))).map Grid.toRows)
private def box27029_4_gram44_run32 : Option (Grid 12) := box27029_4_gram44_run32Rows.map Grid.ofRows
private theorem box27029_4_gram44_run32_eq : (box27029_4_gram44_run0.bind (run row27029Orientation.signs 6 0xa082a081a25182b3b253a172)) = box27029_4_gram44_run32 := by decide +kernel

private theorem box27029_4_gram44_run : box27029_4_gram40_right.bind (run row27029Orientation.signs 38 0xa082a081a25182b3b253a172a2512180321082b3b253a1722180321082b3b25321803210a28782b3b2533280218032104283804360b1a051218063b484b382b380b3b25353b150b1b431b031) = box27029_4_gram44_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0xa082a081a25182b3b253a172a2512180321082b3b253a1722180321082b3b25321803210a28782b3b2533280218032104283804360b1a051218063b484b382b380b3b25353b150b1b431b031 box27029_4_gram44_run0_eq (box27029_4_gram44_run32_eq)

private def box27029_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram44_run32 0 0 1 11 (126495332809277) false).map Grid.toRows)
private def box27029_4_gram44_left : Option (Grid 12) := box27029_4_gram44_leftRows.map Grid.ofRows
private theorem box27029_4_gram44_left_eq : splitChild? row27029Orientation.signs box27029_4_gram44_run32 0 0 1 11 (126495332809277) false = box27029_4_gram44_left := by decide +kernel

private def box27029_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram44_run32 0 0 1 11 (126495332809277) true).map Grid.toRows)
private def box27029_4_gram44_right : Option (Grid 12) := box27029_4_gram44_rightRows.map Grid.ofRows
private theorem box27029_4_gram44_right_eq : splitChild? row27029Orientation.signs box27029_4_gram44_run32 0 0 1 11 (126495332809277) true = box27029_4_gram44_right := by decide +kernel

private def box27029_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram44_left.bind (run row27029Orientation.signs 32 0x42a992b6a496a296a67592b4a69465b364b392b3b963b9436352b2614231762161b0a48032802180632093b463b465b382b380b3b25376b165b153b160b1b431b03161b063203210))).map Grid.toRows)
private def box27029_4_gram45_run0 : Option (Grid 12) := box27029_4_gram45_run0Rows.map Grid.ofRows
private theorem box27029_4_gram45_run0_eq : (box27029_4_gram44_left.bind (run row27029Orientation.signs 32 0x42a992b6a496a296a67592b4a69465b364b392b3b963b9436352b2614231762161b0a48032802180632093b463b465b382b380b3b25376b165b153b160b1b431b03161b063203210)) = box27029_4_gram45_run0 := by decide +kernel

private def box27029_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram45_run0.bind (run row27029Orientation.signs 4 0x42a992b6a496a296))).map Grid.toRows)
private def box27029_4_gram45_run32 : Option (Grid 12) := box27029_4_gram45_run32Rows.map Grid.ofRows
private theorem box27029_4_gram45_run32_eq : (box27029_4_gram45_run0.bind (run row27029Orientation.signs 4 0x42a992b6a496a296)) = box27029_4_gram45_run32 := by decide +kernel

private theorem box27029_4_gram45_run : box27029_4_gram44_left.bind (run row27029Orientation.signs 36 0x42a992b6a496a296a67592b4a69465b364b392b3b963b9436352b2614231762161b0a48032802180632093b463b465b382b380b3b25376b165b153b160b1b431b03161b063203210) = box27029_4_gram45_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0x42a992b6a496a296a67592b4a69465b364b392b3b963b9436352b2614231762161b0a48032802180632093b463b465b382b380b3b25376b165b153b160b1b431b03161b063203210 box27029_4_gram45_run0_eq (box27029_4_gram45_run32_eq)

def box27029_4_gram45 : Tree 12 := .close 36 0x42a992b6a496a296a67592b4a69465b364b392b3b963b9436352b2614231762161b0a48032802180632093b463b465b382b380b3b25376b165b153b160b1b431b03161b063203210
private theorem box27029_4_gram45_checked : box27029_4_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram45_run (by decide +kernel)

private def box27029_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram44_right.bind (run row27029Orientation.signs 31 0x506465b364b363526052321064a9a67565b36372762161b02180a450321073b571b561b563b4a0b454b382b3b25376b153b160b150b1b781b431b031a480))).map Grid.toRows)
private def box27029_4_gram46_run0 : Option (Grid 12) := box27029_4_gram46_run0Rows.map Grid.ofRows
private theorem box27029_4_gram46_run0_eq : (box27029_4_gram44_right.bind (run row27029Orientation.signs 31 0x506465b364b363526052321064a9a67565b36372762161b02180a450321073b571b561b563b4a0b454b382b3b25376b153b160b150b1b781b431b031a480)) = box27029_4_gram46_run0 := by decide +kernel

private theorem box27029_4_gram46_run : box27029_4_gram44_right.bind (run row27029Orientation.signs 31 0x506465b364b363526052321064a9a67565b36372762161b02180a450321073b571b561b563b4a0b454b382b3b25376b153b160b150b1b781b431b031a480) = box27029_4_gram46_run0 :=
  box27029_4_gram46_run0_eq

def box27029_4_gram46 : Tree 12 := .close 31 0x506465b364b363526052321064a9a67565b36372762161b02180a450321073b571b561b563b4a0b454b382b3b25376b153b160b150b1b781b431b031a480
private theorem box27029_4_gram46_checked : box27029_4_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram46_run (by decide +kernel)

def box27029_4_gram44 : Tree 12 := .split 38 0xa082a081a25182b3b253a172a2512180321082b3b253a1722180321082b3b25321803210a28782b3b2533280218032104283804360b1a051218063b484b382b380b3b25353b150b1b431b031 1 11 (126495332809277) box27029_4_gram45 box27029_4_gram46
private theorem box27029_4_gram44_checked : box27029_4_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram44_run box27029_4_gram44_left_eq box27029_4_gram44_right_eq box27029_4_gram45_checked box27029_4_gram46_checked

def box27029_4_gram40 : Tree 12 := .split 2 0xb430b031 3 11 (-33248446900761) box27029_4_gram41 box27029_4_gram44
private theorem box27029_4_gram40_checked : box27029_4_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram40_run box27029_4_gram40_left_eq box27029_4_gram40_right_eq box27029_4_gram41_checked box27029_4_gram44_checked

private def box27029_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram39_right.bind (run row27029Orientation.signs 17 0x325050b1b451a0515410a1752175b05350b1867171b561b5b05350b1b781b051b031))).map Grid.toRows)
private def box27029_4_gram47_run0 : Option (Grid 12) := box27029_4_gram47_run0Rows.map Grid.ofRows
private theorem box27029_4_gram47_run0_eq : (box27029_4_gram39_right.bind (run row27029Orientation.signs 17 0x325050b1b451a0515410a1752175b05350b1867171b561b5b05350b1b781b051b031)) = box27029_4_gram47_run0 := by decide +kernel

private theorem box27029_4_gram47_run : box27029_4_gram39_right.bind (run row27029Orientation.signs 17 0x325050b1b451a0515410a1752175b05350b1867171b561b5b05350b1b781b051b031) = box27029_4_gram47_run0 :=
  box27029_4_gram47_run0_eq

private def box27029_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram47_run0 0 0 3 11 (-33248446900761) false).map Grid.toRows)
private def box27029_4_gram47_left : Option (Grid 12) := box27029_4_gram47_leftRows.map Grid.ofRows
private theorem box27029_4_gram47_left_eq : splitChild? row27029Orientation.signs box27029_4_gram47_run0 0 0 3 11 (-33248446900761) false = box27029_4_gram47_left := by decide +kernel

private def box27029_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram47_run0 0 0 3 11 (-33248446900761) true).map Grid.toRows)
private def box27029_4_gram47_right : Option (Grid 12) := box27029_4_gram47_rightRows.map Grid.ofRows
private theorem box27029_4_gram47_right_eq : splitChild? row27029Orientation.signs box27029_4_gram47_run0 0 0 3 11 (-33248446900761) true = box27029_4_gram47_right := by decide +kernel

private def box27029_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram47_left.bind (run row27029Orientation.signs 8 0xa2878271b451215073b8a3b554b3b431))).map Grid.toRows)
private def box27029_4_gram48_run0 : Option (Grid 12) := box27029_4_gram48_run0Rows.map Grid.ofRows
private theorem box27029_4_gram48_run0_eq : (box27029_4_gram47_left.bind (run row27029Orientation.signs 8 0xa2878271b451215073b8a3b554b3b431)) = box27029_4_gram48_run0 := by decide +kernel

private theorem box27029_4_gram48_run : box27029_4_gram47_left.bind (run row27029Orientation.signs 8 0xa2878271b451215073b8a3b554b3b431) = box27029_4_gram48_run0 :=
  box27029_4_gram48_run0_eq

private def box27029_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram48_run0 0 0 1 11 (149106684198963) false).map Grid.toRows)
private def box27029_4_gram48_left : Option (Grid 12) := box27029_4_gram48_leftRows.map Grid.ofRows
private theorem box27029_4_gram48_left_eq : splitChild? row27029Orientation.signs box27029_4_gram48_run0 0 0 1 11 (149106684198963) false = box27029_4_gram48_left := by decide +kernel

private def box27029_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram48_run0 0 0 1 11 (149106684198963) true).map Grid.toRows)
private def box27029_4_gram48_right : Option (Grid 12) := box27029_4_gram48_rightRows.map Grid.ofRows
private theorem box27029_4_gram48_right_eq : splitChild? row27029Orientation.signs box27029_4_gram48_run0 0 0 1 11 (149106684198963) true = box27029_4_gram48_right := by decide +kernel

private def box27029_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram48_left.bind (run row27029Orientation.signs 28 0x32b663b4b2a3ba5364a9a3b8a6b3a4b3ba53a382a37263b8a283a3b482b3b283b2536372a3413250a4b873b584b376b153b150b1b431b031))).map Grid.toRows)
private def box27029_4_gram49_run0 : Option (Grid 12) := box27029_4_gram49_run0Rows.map Grid.ofRows
private theorem box27029_4_gram49_run0_eq : (box27029_4_gram48_left.bind (run row27029Orientation.signs 28 0x32b663b4b2a3ba5364a9a3b8a6b3a4b3ba53a382a37263b8a283a3b482b3b283b2536372a3413250a4b873b584b376b153b150b1b431b031)) = box27029_4_gram49_run0 := by decide +kernel

private theorem box27029_4_gram49_run : box27029_4_gram48_left.bind (run row27029Orientation.signs 28 0x32b663b4b2a3ba5364a9a3b8a6b3a4b3ba53a382a37263b8a283a3b482b3b283b2536372a3413250a4b873b584b376b153b150b1b431b031) = box27029_4_gram49_run0 :=
  box27029_4_gram49_run0_eq

def box27029_4_gram49 : Tree 12 := .close 28 0x32b663b4b2a3ba5364a9a3b8a6b3a4b3ba53a382a37263b8a283a3b482b3b283b2536372a3413250a4b873b584b376b153b150b1b431b031
private theorem box27029_4_gram49_checked : box27029_4_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram49_run (by decide +kernel)

private def box27029_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram48_right.bind (run row27029Orientation.signs 32 0xba53ba43a3525271b45154315321213032a871b5a3b4a4b3a382a372b7328271a341a280a4b8a2872175a0b482b380b3b2538043a072b4517031325073b873b571b584b354b350b1b781b051b431b031))).map Grid.toRows)
private def box27029_4_gram50_run0 : Option (Grid 12) := box27029_4_gram50_run0Rows.map Grid.ofRows
private theorem box27029_4_gram50_run0_eq : (box27029_4_gram48_right.bind (run row27029Orientation.signs 32 0xba53ba43a3525271b45154315321213032a871b5a3b4a4b3a382a372b7328271a341a280a4b8a2872175a0b482b380b3b2538043a072b4517031325073b873b571b584b354b350b1b781b051b431b031)) = box27029_4_gram50_run0 := by decide +kernel

private def box27029_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram50_run0.bind (run row27029Orientation.signs 8 0xba53ba43a3525271b451543153212130))).map Grid.toRows)
private def box27029_4_gram50_run32 : Option (Grid 12) := box27029_4_gram50_run32Rows.map Grid.ofRows
private theorem box27029_4_gram50_run32_eq : (box27029_4_gram50_run0.bind (run row27029Orientation.signs 8 0xba53ba43a3525271b451543153212130)) = box27029_4_gram50_run32 := by decide +kernel

private theorem box27029_4_gram50_run : box27029_4_gram48_right.bind (run row27029Orientation.signs 40 0xba53ba43a3525271b45154315321213032a871b5a3b4a4b3a382a372b7328271a341a280a4b8a2872175a0b482b380b3b2538043a072b4517031325073b873b571b584b354b350b1b781b051b431b031) = box27029_4_gram50_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0xba53ba43a3525271b45154315321213032a871b5a3b4a4b3a382a372b7328271a341a280a4b8a2872175a0b482b380b3b2538043a072b4517031325073b873b571b584b354b350b1b781b051b431b031 box27029_4_gram50_run0_eq (box27029_4_gram50_run32_eq)

def box27029_4_gram50 : Tree 12 := .close 40 0xba53ba43a3525271b45154315321213032a871b5a3b4a4b3a382a372b7328271a341a280a4b8a2872175a0b482b380b3b2538043a072b4517031325073b873b571b584b354b350b1b781b051b431b031
private theorem box27029_4_gram50_checked : box27029_4_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram50_run (by decide +kernel)

def box27029_4_gram48 : Tree 12 := .split 8 0xa2878271b451215073b8a3b554b3b431 1 11 (149106684198963) box27029_4_gram49 box27029_4_gram50
private theorem box27029_4_gram48_checked : box27029_4_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram48_run box27029_4_gram48_left_eq box27029_4_gram48_right_eq box27029_4_gram49_checked box27029_4_gram50_checked

private def box27029_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram47_right.bind (run row27029Orientation.signs 27 0xb25321803210a3b4a1728271a4512180a17282712180a28182712180804382712180a3b863b873b584b354b382b380b3b253b043b431))).map Grid.toRows)
private def box27029_4_gram51_run0 : Option (Grid 12) := box27029_4_gram51_run0Rows.map Grid.ofRows
private theorem box27029_4_gram51_run0_eq : (box27029_4_gram47_right.bind (run row27029Orientation.signs 27 0xb25321803210a3b4a1728271a4512180a17282712180a28182712180804382712180a3b863b873b584b354b382b380b3b253b043b431)) = box27029_4_gram51_run0 := by decide +kernel

private theorem box27029_4_gram51_run : box27029_4_gram47_right.bind (run row27029Orientation.signs 27 0xb25321803210a3b4a1728271a4512180a17282712180a28182712180804382712180a3b863b873b584b354b382b380b3b253b043b431) = box27029_4_gram51_run0 :=
  box27029_4_gram51_run0_eq

private def box27029_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram51_run0 0 0 1 11 (149106684198963) false).map Grid.toRows)
private def box27029_4_gram51_left : Option (Grid 12) := box27029_4_gram51_leftRows.map Grid.ofRows
private theorem box27029_4_gram51_left_eq : splitChild? row27029Orientation.signs box27029_4_gram51_run0 0 0 1 11 (149106684198963) false = box27029_4_gram51_left := by decide +kernel

private def box27029_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram51_run0 0 0 1 11 (149106684198963) true).map Grid.toRows)
private def box27029_4_gram51_right : Option (Grid 12) := box27029_4_gram51_rightRows.map Grid.ofRows
private theorem box27029_4_gram51_right_eq : splitChild? row27029Orientation.signs box27029_4_gram51_run0 0 0 1 11 (149106684198963) true = box27029_4_gram51_right := by decide +kernel

private def box27029_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram51_left.bind (run row27029Orientation.signs 32 0xa396a376a67593b463b4a694b96465b364b3735263525271a451762161b02180325064a9a6b365b3a4b354b382b380b3b2536372a172735276b1a3b173b153b160b150b1b431b031b7213210))).map Grid.toRows)
private def box27029_4_gram52_run0 : Option (Grid 12) := box27029_4_gram52_run0Rows.map Grid.ofRows
private theorem box27029_4_gram52_run0_eq : (box27029_4_gram51_left.bind (run row27029Orientation.signs 32 0xa396a376a67593b463b4a694b96465b364b3735263525271a451762161b02180325064a9a6b365b3a4b354b382b380b3b2536372a172735276b1a3b173b153b160b150b1b431b031b7213210)) = box27029_4_gram52_run0 := by decide +kernel

private def box27029_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram52_run0.bind (run row27029Orientation.signs 6 0xa396a376a67593b463b4a694))).map Grid.toRows)
private def box27029_4_gram52_run32 : Option (Grid 12) := box27029_4_gram52_run32Rows.map Grid.ofRows
private theorem box27029_4_gram52_run32_eq : (box27029_4_gram52_run0.bind (run row27029Orientation.signs 6 0xa396a376a67593b463b4a694)) = box27029_4_gram52_run32 := by decide +kernel

private theorem box27029_4_gram52_run : box27029_4_gram51_left.bind (run row27029Orientation.signs 38 0xa396a376a67593b463b4a694b96465b364b3735263525271a451762161b02180325064a9a6b365b3a4b354b382b380b3b2536372a172735276b1a3b173b153b160b150b1b431b031b7213210) = box27029_4_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0xa396a376a67593b463b4a694b96465b364b3735263525271a451762161b02180325064a9a6b365b3a4b354b382b380b3b2536372a172735276b1a3b173b153b160b150b1b431b031b7213210 box27029_4_gram52_run0_eq (box27029_4_gram52_run32_eq)

def box27029_4_gram52 : Tree 12 := .close 38 0xa396a376a67593b463b4a694b96465b364b3735263525271a451762161b02180325064a9a6b365b3a4b354b382b380b3b2536372a172735276b1a3b173b153b160b150b1b431b031b7213210
private theorem box27029_4_gram52_checked : box27029_4_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram52_run (by decide +kernel)

private def box27029_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram51_right.bind (run row27029Orientation.signs 24 0xa694a6b3a4b364b3ba53a3826352a2718271325064a971b5a3b4a6b365b3a4b3637276b165b1a3b150b1b781b431b031))).map Grid.toRows)
private def box27029_4_gram53_run0 : Option (Grid 12) := box27029_4_gram53_run0Rows.map Grid.ofRows
private theorem box27029_4_gram53_run0_eq : (box27029_4_gram51_right.bind (run row27029Orientation.signs 24 0xa694a6b3a4b364b3ba53a3826352a2718271325064a971b5a3b4a6b365b3a4b3637276b165b1a3b150b1b781b431b031)) = box27029_4_gram53_run0 := by decide +kernel

private theorem box27029_4_gram53_run : box27029_4_gram51_right.bind (run row27029Orientation.signs 24 0xa694a6b3a4b364b3ba53a3826352a2718271325064a971b5a3b4a6b365b3a4b3637276b165b1a3b150b1b781b431b031) = box27029_4_gram53_run0 :=
  box27029_4_gram53_run0_eq

def box27029_4_gram53 : Tree 12 := .close 24 0xa694a6b3a4b364b3ba53a3826352a2718271325064a971b5a3b4a6b365b3a4b3637276b165b1a3b150b1b781b431b031
private theorem box27029_4_gram53_checked : box27029_4_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram53_run (by decide +kernel)

def box27029_4_gram51 : Tree 12 := .split 27 0xb25321803210a3b4a1728271a4512180a17282712180a28182712180804382712180a3b863b873b584b354b382b380b3b253b043b431 1 11 (149106684198963) box27029_4_gram52 box27029_4_gram53
private theorem box27029_4_gram51_checked : box27029_4_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram51_run box27029_4_gram51_left_eq box27029_4_gram51_right_eq box27029_4_gram52_checked box27029_4_gram53_checked

def box27029_4_gram47 : Tree 12 := .split 17 0x325050b1b451a0515410a1752175b05350b1867171b561b5b05350b1b781b051b031 3 11 (-33248446900761) box27029_4_gram48 box27029_4_gram51
private theorem box27029_4_gram47_checked : box27029_4_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram47_run box27029_4_gram47_left_eq box27029_4_gram47_right_eq box27029_4_gram48_checked box27029_4_gram51_checked

def box27029_4_gram39 : Tree 12 := .split 0 0x0 1 11 (137801008504120) box27029_4_gram40 box27029_4_gram47
private theorem box27029_4_gram39_checked : box27029_4_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram39_run box27029_4_gram39_left_eq box27029_4_gram39_right_eq box27029_4_gram40_checked box27029_4_gram47_checked

def box27029_4_gram31 : Tree 12 := .split 2 0xa1b5b051 3 11 (-48591953873612) box27029_4_gram32 box27029_4_gram39
private theorem box27029_4_gram31_checked : box27029_4_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram31_run box27029_4_gram31_left_eq box27029_4_gram31_right_eq box27029_4_gram32_checked box27029_4_gram39_checked

private def box27029_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram30_right.bind (run row27029Orientation.signs 2 0xb275b781))).map Grid.toRows)
private def box27029_4_gram54_run0 : Option (Grid 12) := box27029_4_gram54_run0Rows.map Grid.ofRows
private theorem box27029_4_gram54_run0_eq : (box27029_4_gram30_right.bind (run row27029Orientation.signs 2 0xb275b781)) = box27029_4_gram54_run0 := by decide +kernel

private theorem box27029_4_gram54_run : box27029_4_gram30_right.bind (run row27029Orientation.signs 2 0xb275b781) = box27029_4_gram54_run0 :=
  box27029_4_gram54_run0_eq

private def box27029_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram54_run0 0 0 3 11 (-46012282756808) false).map Grid.toRows)
private def box27029_4_gram54_left : Option (Grid 12) := box27029_4_gram54_leftRows.map Grid.ofRows
private theorem box27029_4_gram54_left_eq : splitChild? row27029Orientation.signs box27029_4_gram54_run0 0 0 3 11 (-46012282756808) false = box27029_4_gram54_left := by decide +kernel

private def box27029_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram54_run0 0 0 3 11 (-46012282756808) true).map Grid.toRows)
private def box27029_4_gram54_right : Option (Grid 12) := box27029_4_gram54_rightRows.map Grid.ofRows
private theorem box27029_4_gram54_right_eq : splitChild? row27029Orientation.signs box27029_4_gram54_run0 0 0 3 11 (-46012282756808) true = box27029_4_gram54_right := by decide +kernel

private def box27029_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram54_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_4_gram55_run0 : Option (Grid 12) := box27029_4_gram55_run0Rows.map Grid.ofRows
private theorem box27029_4_gram55_run0_eq : (box27029_4_gram54_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_4_gram55_run0 := by decide +kernel

private theorem box27029_4_gram55_run : box27029_4_gram54_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_4_gram55_run0 :=
  box27029_4_gram55_run0_eq

def box27029_4_gram55 : Tree 12 := .close 1 0xb031
private theorem box27029_4_gram55_checked : box27029_4_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram55_run (by decide +kernel)

private theorem box27029_4_gram56_run : box27029_4_gram54_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram54_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram54_right

private def box27029_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram54_right 0 0 1 11 (183023711283491) false).map Grid.toRows)
private def box27029_4_gram56_left : Option (Grid 12) := box27029_4_gram56_leftRows.map Grid.ofRows
private theorem box27029_4_gram56_left_eq : splitChild? row27029Orientation.signs box27029_4_gram54_right 0 0 1 11 (183023711283491) false = box27029_4_gram56_left := by decide +kernel

private def box27029_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram54_right 0 0 1 11 (183023711283491) true).map Grid.toRows)
private def box27029_4_gram56_right : Option (Grid 12) := box27029_4_gram56_rightRows.map Grid.ofRows
private theorem box27029_4_gram56_right_eq : splitChild? row27029Orientation.signs box27029_4_gram54_right 0 0 1 11 (183023711283491) true = box27029_4_gram56_right := by decide +kernel

private def box27029_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram56_left.bind (run row27029Orientation.signs 32 0xa072a280a0b46372a072703263b873b565b2b451a0513250a287a17582b3b2538043735276b150b1867182713250541071b561b584b380b3b04350b1b051b431b031))).map Grid.toRows)
private def box27029_4_gram57_run0 : Option (Grid 12) := box27029_4_gram57_run0Rows.map Grid.ofRows
private theorem box27029_4_gram57_run0_eq : (box27029_4_gram56_left.bind (run row27029Orientation.signs 32 0xa072a280a0b46372a072703263b873b565b2b451a0513250a287a17582b3b2538043735276b150b1867182713250541071b561b584b380b3b04350b1b051b431b031)) = box27029_4_gram57_run0 := by decide +kernel

private def box27029_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram57_run0.bind (run row27029Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27029_4_gram57_run32 : Option (Grid 12) := box27029_4_gram57_run32Rows.map Grid.ofRows
private theorem box27029_4_gram57_run32_eq : (box27029_4_gram57_run0.bind (run row27029Orientation.signs 1 0xa072)) = box27029_4_gram57_run32 := by decide +kernel

private theorem box27029_4_gram57_run : box27029_4_gram56_left.bind (run row27029Orientation.signs 33 0xa072a280a0b46372a072703263b873b565b2b451a0513250a287a17582b3b2538043735276b150b1867182713250541071b561b584b380b3b04350b1b051b431b031) = box27029_4_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0xa072a280a0b46372a072703263b873b565b2b451a0513250a287a17582b3b2538043735276b150b1867182713250541071b561b584b380b3b04350b1b051b431b031 box27029_4_gram57_run0_eq (box27029_4_gram57_run32_eq)

private def box27029_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram57_run32 0 0 3 11 (-31958611342359) false).map Grid.toRows)
private def box27029_4_gram57_left : Option (Grid 12) := box27029_4_gram57_leftRows.map Grid.ofRows
private theorem box27029_4_gram57_left_eq : splitChild? row27029Orientation.signs box27029_4_gram57_run32 0 0 3 11 (-31958611342359) false = box27029_4_gram57_left := by decide +kernel

private def box27029_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram57_run32 0 0 3 11 (-31958611342359) true).map Grid.toRows)
private def box27029_4_gram57_right : Option (Grid 12) := box27029_4_gram57_rightRows.map Grid.ofRows
private theorem box27029_4_gram57_right_eq : splitChild? row27029Orientation.signs box27029_4_gram57_run32 0 0 3 11 (-31958611342359) true = box27029_4_gram57_right := by decide +kernel

private def box27029_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram57_left.bind (run row27029Orientation.signs 15 0xba40ba75b783a0727031a28073b873b571b570b5a0b480b3b783b043b431))).map Grid.toRows)
private def box27029_4_gram58_run0 : Option (Grid 12) := box27029_4_gram58_run0Rows.map Grid.ofRows
private theorem box27029_4_gram58_run0_eq : (box27029_4_gram57_left.bind (run row27029Orientation.signs 15 0xba40ba75b783a0727031a28073b873b571b570b5a0b480b3b783b043b431)) = box27029_4_gram58_run0 := by decide +kernel

private theorem box27029_4_gram58_run : box27029_4_gram57_left.bind (run row27029Orientation.signs 15 0xba40ba75b783a0727031a28073b873b571b570b5a0b480b3b783b043b431) = box27029_4_gram58_run0 :=
  box27029_4_gram58_run0_eq

def box27029_4_gram58 : Tree 12 := .close 15 0xba40ba75b783a0727031a28073b873b571b570b5a0b480b3b783b043b431
private theorem box27029_4_gram58_checked : box27029_4_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram58_run (by decide +kernel)

private def box27029_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram57_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280325064a9a6b863b8ba75a3b4a0b486b365b3a182a082b752635250b18671b451a480a2802180a3b863b861b565b384b354b382b381b380b3b253b053b043b431))).map Grid.toRows)
private def box27029_4_gram59_run0 : Option (Grid 12) := box27029_4_gram59_run0Rows.map Grid.ofRows
private theorem box27029_4_gram59_run0_eq : (box27029_4_gram57_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280325064a9a6b863b8ba75a3b4a0b486b365b3a182a082b752635250b18671b451a480a2802180a3b863b861b565b384b354b382b381b380b3b253b053b043b431)) = box27029_4_gram59_run0 := by decide +kernel

private def box27029_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram59_run0.bind (run row27029Orientation.signs 10 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280))).map Grid.toRows)
private def box27029_4_gram59_run32 : Option (Grid 12) := box27029_4_gram59_run32Rows.map Grid.ofRows
private theorem box27029_4_gram59_run32_eq : (box27029_4_gram59_run0.bind (run row27029Orientation.signs 10 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280)) = box27029_4_gram59_run32 := by decide +kernel

private theorem box27029_4_gram59_run : box27029_4_gram57_right.bind (run row27029Orientation.signs 42 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280325064a9a6b863b8ba75a3b4a0b486b365b3a182a082b752635250b18671b451a480a2802180a3b863b861b565b384b354b382b381b380b3b253b053b043b431) = box27029_4_gram59_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280325064a9a6b863b8ba75a3b4a0b486b365b3a182a082b752635250b18671b451a480a2802180a3b863b861b565b384b354b382b381b380b3b253b053b043b431 box27029_4_gram59_run0_eq (box27029_4_gram59_run32_eq)

def box27029_4_gram59 : Tree 12 := .close 42 0xa694a6b3a4b364b3ba53a3826352a3b1b4a0a280325064a9a6b863b8ba75a3b4a0b486b365b3a182a082b752635250b18671b451a480a2802180a3b863b861b565b384b354b382b381b380b3b253b053b043b431
private theorem box27029_4_gram59_checked : box27029_4_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram59_run (by decide +kernel)

def box27029_4_gram57 : Tree 12 := .split 33 0xa072a280a0b46372a072703263b873b565b2b451a0513250a287a17582b3b2538043735276b150b1867182713250541071b561b584b380b3b04350b1b051b431b031 3 11 (-31958611342359) box27029_4_gram58 box27029_4_gram59
private theorem box27029_4_gram57_checked : box27029_4_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram57_run box27029_4_gram57_left_eq box27029_4_gram57_right_eq box27029_4_gram58_checked box27029_4_gram59_checked

private def box27029_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram56_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_4_gram60_run0 : Option (Grid 12) := box27029_4_gram60_run0Rows.map Grid.ofRows
private theorem box27029_4_gram60_run0_eq : (box27029_4_gram56_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_4_gram60_run0 := by decide +kernel

private theorem box27029_4_gram60_run : box27029_4_gram56_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_4_gram60_run0 :=
  box27029_4_gram60_run0_eq

def box27029_4_gram60 : Tree 12 := .close 1 0xb031
private theorem box27029_4_gram60_checked : box27029_4_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram60_run (by decide +kernel)

def box27029_4_gram56 : Tree 12 := .split 0 0x0 1 11 (183023711283491) box27029_4_gram57 box27029_4_gram60
private theorem box27029_4_gram56_checked : box27029_4_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram56_run box27029_4_gram56_left_eq box27029_4_gram56_right_eq box27029_4_gram57_checked box27029_4_gram60_checked

def box27029_4_gram54 : Tree 12 := .split 2 0xb275b781 3 11 (-46012282756808) box27029_4_gram55 box27029_4_gram56
private theorem box27029_4_gram54_checked : box27029_4_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram54_run box27029_4_gram54_left_eq box27029_4_gram54_right_eq box27029_4_gram55_checked box27029_4_gram56_checked

def box27029_4_gram30 : Tree 12 := .split 0 0x0 1 11 (160412359893806) box27029_4_gram31 box27029_4_gram54
private theorem box27029_4_gram30_checked : box27029_4_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram30_run box27029_4_gram30_left_eq box27029_4_gram30_right_eq box27029_4_gram31_checked box27029_4_gram54_checked

def box27029_4_gram26 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-79278967819314) box27029_4_gram27 box27029_4_gram30
theorem box27029_4_gram26_checked : box27029_4_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram26_run box27029_4_gram26_left_eq box27029_4_gram26_right_eq box27029_4_gram27_checked box27029_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
