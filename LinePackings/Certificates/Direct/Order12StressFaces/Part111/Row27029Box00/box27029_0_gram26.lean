module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds

/-! # Gram checks for row 27029 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram4_right.bind (run row27029Orientation.signs 2 0x61b5b781))).map Grid.toRows)
private def box27029_0_gram26_run0 : Option (Grid 12) := box27029_0_gram26_run0Rows.map Grid.ofRows
private theorem box27029_0_gram26_run0_eq : (box27029_0_gram4_right.bind (run row27029Orientation.signs 2 0x61b5b781)) = box27029_0_gram26_run0 := by decide +kernel

private theorem box27029_0_gram26_run : box27029_0_gram4_right.bind (run row27029Orientation.signs 2 0x61b5b781) = box27029_0_gram26_run0 :=
  box27029_0_gram26_run0_eq

private def box27029_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram26_run0 0 0 3 11 (-57704889021029) false).map Grid.toRows)
private def box27029_0_gram26_left : Option (Grid 12) := box27029_0_gram26_leftRows.map Grid.ofRows
private theorem box27029_0_gram26_left_eq : splitChild? row27029Orientation.signs box27029_0_gram26_run0 0 0 3 11 (-57704889021029) false = box27029_0_gram26_left := by decide +kernel

private def box27029_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram26_run0 0 0 3 11 (-57704889021029) true).map Grid.toRows)
private def box27029_0_gram26_right : Option (Grid 12) := box27029_0_gram26_rightRows.map Grid.ofRows
private theorem box27029_0_gram26_right_eq : splitChild? row27029Orientation.signs box27029_0_gram26_run0 0 0 3 11 (-57704889021029) true = box27029_0_gram26_right := by decide +kernel

private def box27029_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram26_left.bind (run row27029Orientation.signs 4 0xa153a053a3b8a3b5))).map Grid.toRows)
private def box27029_0_gram27_run0 : Option (Grid 12) := box27029_0_gram27_run0Rows.map Grid.ofRows
private theorem box27029_0_gram27_run0_eq : (box27029_0_gram26_left.bind (run row27029Orientation.signs 4 0xa153a053a3b8a3b5)) = box27029_0_gram27_run0 := by decide +kernel

private theorem box27029_0_gram27_run : box27029_0_gram26_left.bind (run row27029Orientation.signs 4 0xa153a053a3b8a3b5) = box27029_0_gram27_run0 :=
  box27029_0_gram27_run0_eq

private def box27029_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram27_run0 0 0 1 11 (157986435777330) false).map Grid.toRows)
private def box27029_0_gram27_left : Option (Grid 12) := box27029_0_gram27_leftRows.map Grid.ofRows
private theorem box27029_0_gram27_left_eq : splitChild? row27029Orientation.signs box27029_0_gram27_run0 0 0 1 11 (157986435777330) false = box27029_0_gram27_left := by decide +kernel

private def box27029_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram27_run0 0 0 1 11 (157986435777330) true).map Grid.toRows)
private def box27029_0_gram27_right : Option (Grid 12) := box27029_0_gram27_rightRows.map Grid.ofRows
private theorem box27029_0_gram27_right_eq : splitChild? row27029Orientation.signs box27029_0_gram27_run0 0 0 1 11 (157986435777330) true = box27029_0_gram27_right := by decide +kernel

private def box27029_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram27_left.bind (run row27029Orientation.signs 2 0xa051b051))).map Grid.toRows)
private def box27029_0_gram28_run0 : Option (Grid 12) := box27029_0_gram28_run0Rows.map Grid.ofRows
private theorem box27029_0_gram28_run0_eq : (box27029_0_gram27_left.bind (run row27029Orientation.signs 2 0xa051b051)) = box27029_0_gram28_run0 := by decide +kernel

private theorem box27029_0_gram28_run : box27029_0_gram27_left.bind (run row27029Orientation.signs 2 0xa051b051) = box27029_0_gram28_run0 :=
  box27029_0_gram28_run0_eq

private def box27029_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram28_run0 0 0 3 11 (-79752394494588) false).map Grid.toRows)
private def box27029_0_gram28_left : Option (Grid 12) := box27029_0_gram28_leftRows.map Grid.ofRows
private theorem box27029_0_gram28_left_eq : splitChild? row27029Orientation.signs box27029_0_gram28_run0 0 0 3 11 (-79752394494588) false = box27029_0_gram28_left := by decide +kernel

private def box27029_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram28_run0 0 0 3 11 (-79752394494588) true).map Grid.toRows)
private def box27029_0_gram28_right : Option (Grid 12) := box27029_0_gram28_rightRows.map Grid.ofRows
private theorem box27029_0_gram28_right_eq : splitChild? row27029Orientation.signs box27029_0_gram28_run0 0 0 3 11 (-79752394494588) true = box27029_0_gram28_right := by decide +kernel

private def box27029_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram28_left.bind (run row27029Orientation.signs 10 0xa143a341a140a4b8a3b8a0b484b3b483b043b431))).map Grid.toRows)
private def box27029_0_gram29_run0 : Option (Grid 12) := box27029_0_gram29_run0Rows.map Grid.ofRows
private theorem box27029_0_gram29_run0_eq : (box27029_0_gram28_left.bind (run row27029Orientation.signs 10 0xa143a341a140a4b8a3b8a0b484b3b483b043b431)) = box27029_0_gram29_run0 := by decide +kernel

private theorem box27029_0_gram29_run : box27029_0_gram28_left.bind (run row27029Orientation.signs 10 0xa143a341a140a4b8a3b8a0b484b3b483b043b431) = box27029_0_gram29_run0 :=
  box27029_0_gram29_run0_eq

def box27029_0_gram29 : Tree 12 := .close 10 0xa143a341a140a4b8a3b8a0b484b3b483b043b431
private theorem box27029_0_gram29_checked : box27029_0_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram29_run (by decide +kernel)

private def box27029_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram28_right.bind (run row27029Orientation.signs 5 0xa05150b1a3b8b043b431))).map Grid.toRows)
private def box27029_0_gram30_run0 : Option (Grid 12) := box27029_0_gram30_run0Rows.map Grid.ofRows
private theorem box27029_0_gram30_run0_eq : (box27029_0_gram28_right.bind (run row27029Orientation.signs 5 0xa05150b1a3b8b043b431)) = box27029_0_gram30_run0 := by decide +kernel

private theorem box27029_0_gram30_run : box27029_0_gram28_right.bind (run row27029Orientation.signs 5 0xa05150b1a3b8b043b431) = box27029_0_gram30_run0 :=
  box27029_0_gram30_run0_eq

private def box27029_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram30_run0 0 0 1 11 (138017677464828) false).map Grid.toRows)
private def box27029_0_gram30_left : Option (Grid 12) := box27029_0_gram30_leftRows.map Grid.ofRows
private theorem box27029_0_gram30_left_eq : splitChild? row27029Orientation.signs box27029_0_gram30_run0 0 0 1 11 (138017677464828) false = box27029_0_gram30_left := by decide +kernel

private def box27029_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram30_run0 0 0 1 11 (138017677464828) true).map Grid.toRows)
private def box27029_0_gram30_right : Option (Grid 12) := box27029_0_gram30_rightRows.map Grid.ofRows
private theorem box27029_0_gram30_right_eq : splitChild? row27029Orientation.signs box27029_0_gram30_run0 0 0 1 11 (138017677464828) true = box27029_0_gram30_right := by decide +kernel

private def box27029_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram30_left.bind (run row27029Orientation.signs 9 0xa48184b3b451a4b0541050b1b451b431b031))).map Grid.toRows)
private def box27029_0_gram31_run0 : Option (Grid 12) := box27029_0_gram31_run0Rows.map Grid.ofRows
private theorem box27029_0_gram31_run0_eq : (box27029_0_gram30_left.bind (run row27029Orientation.signs 9 0xa48184b3b451a4b0541050b1b451b431b031)) = box27029_0_gram31_run0 := by decide +kernel

private theorem box27029_0_gram31_run : box27029_0_gram30_left.bind (run row27029Orientation.signs 9 0xa48184b3b451a4b0541050b1b451b431b031) = box27029_0_gram31_run0 :=
  box27029_0_gram31_run0_eq

private def box27029_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram31_run0 0 0 3 11 (-68728641757809) false).map Grid.toRows)
private def box27029_0_gram31_left : Option (Grid 12) := box27029_0_gram31_leftRows.map Grid.ofRows
private theorem box27029_0_gram31_left_eq : splitChild? row27029Orientation.signs box27029_0_gram31_run0 0 0 3 11 (-68728641757809) false = box27029_0_gram31_left := by decide +kernel

private def box27029_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram31_run0 0 0 3 11 (-68728641757809) true).map Grid.toRows)
private def box27029_0_gram31_right : Option (Grid 12) := box27029_0_gram31_rightRows.map Grid.ofRows
private theorem box27029_0_gram31_right_eq : splitChild? row27029Orientation.signs box27029_0_gram31_run0 0 0 3 11 (-68728641757809) true = box27029_0_gram31_right := by decide +kernel

private def box27029_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram31_left.bind (run row27029Orientation.signs 6 0xba43a341a4b8a3b884b3b431))).map Grid.toRows)
private def box27029_0_gram32_run0 : Option (Grid 12) := box27029_0_gram32_run0Rows.map Grid.ofRows
private theorem box27029_0_gram32_run0_eq : (box27029_0_gram31_left.bind (run row27029Orientation.signs 6 0xba43a341a4b8a3b884b3b431)) = box27029_0_gram32_run0 := by decide +kernel

private theorem box27029_0_gram32_run : box27029_0_gram31_left.bind (run row27029Orientation.signs 6 0xba43a341a4b8a3b884b3b431) = box27029_0_gram32_run0 :=
  box27029_0_gram32_run0_eq

def box27029_0_gram32 : Tree 12 := .close 6 0xba43a341a4b8a3b884b3b431
private theorem box27029_0_gram32_checked : box27029_0_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram32_run (by decide +kernel)

private def box27029_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram31_right.bind (run row27029Orientation.signs 9 0xb3a5a3b4a4b3ba43a341b4a0a0b4a4b3b431))).map Grid.toRows)
private def box27029_0_gram33_run0 : Option (Grid 12) := box27029_0_gram33_run0Rows.map Grid.ofRows
private theorem box27029_0_gram33_run0_eq : (box27029_0_gram31_right.bind (run row27029Orientation.signs 9 0xb3a5a3b4a4b3ba43a341b4a0a0b4a4b3b431)) = box27029_0_gram33_run0 := by decide +kernel

private theorem box27029_0_gram33_run : box27029_0_gram31_right.bind (run row27029Orientation.signs 9 0xb3a5a3b4a4b3ba43a341b4a0a0b4a4b3b431) = box27029_0_gram33_run0 :=
  box27029_0_gram33_run0_eq

def box27029_0_gram33 : Tree 12 := .close 9 0xb3a5a3b4a4b3ba43a341b4a0a0b4a4b3b431
private theorem box27029_0_gram33_checked : box27029_0_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram33_run (by decide +kernel)

def box27029_0_gram31 : Tree 12 := .split 9 0xa48184b3b451a4b0541050b1b451b431b031 3 11 (-68728641757809) box27029_0_gram32 box27029_0_gram33
private theorem box27029_0_gram31_checked : box27029_0_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram31_run box27029_0_gram31_left_eq box27029_0_gram31_right_eq box27029_0_gram32_checked box27029_0_gram33_checked

private def box27029_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram30_right.bind (run row27029Orientation.signs 7 0xba43a4b0b4a0b430b051b431b031))).map Grid.toRows)
private def box27029_0_gram34_run0 : Option (Grid 12) := box27029_0_gram34_run0Rows.map Grid.ofRows
private theorem box27029_0_gram34_run0_eq : (box27029_0_gram30_right.bind (run row27029Orientation.signs 7 0xba43a4b0b4a0b430b051b431b031)) = box27029_0_gram34_run0 := by decide +kernel

private theorem box27029_0_gram34_run : box27029_0_gram30_right.bind (run row27029Orientation.signs 7 0xba43a4b0b4a0b430b051b431b031) = box27029_0_gram34_run0 :=
  box27029_0_gram34_run0_eq

def box27029_0_gram34 : Tree 12 := .close 7 0xba43a4b0b4a0b430b051b431b031
private theorem box27029_0_gram34_checked : box27029_0_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram34_run (by decide +kernel)

def box27029_0_gram30 : Tree 12 := .split 5 0xa05150b1a3b8b043b431 1 11 (138017677464828) box27029_0_gram31 box27029_0_gram34
private theorem box27029_0_gram30_checked : box27029_0_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram30_run box27029_0_gram30_left_eq box27029_0_gram30_right_eq box27029_0_gram31_checked box27029_0_gram34_checked

def box27029_0_gram28 : Tree 12 := .split 2 0xa051b051 3 11 (-79752394494588) box27029_0_gram29 box27029_0_gram30
private theorem box27029_0_gram28_checked : box27029_0_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram28_run box27029_0_gram28_left_eq box27029_0_gram28_right_eq box27029_0_gram29_checked box27029_0_gram30_checked

private def box27029_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram27_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_0_gram35_run0 : Option (Grid 12) := box27029_0_gram35_run0Rows.map Grid.ofRows
private theorem box27029_0_gram35_run0_eq : (box27029_0_gram27_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_0_gram35_run0 := by decide +kernel

private theorem box27029_0_gram35_run : box27029_0_gram27_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_0_gram35_run0 :=
  box27029_0_gram35_run0_eq

def box27029_0_gram35 : Tree 12 := .close 1 0xb031
private theorem box27029_0_gram35_checked : box27029_0_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram35_run (by decide +kernel)

def box27029_0_gram27 : Tree 12 := .split 4 0xa153a053a3b8a3b5 1 11 (157986435777330) box27029_0_gram28 box27029_0_gram35
private theorem box27029_0_gram27_checked : box27029_0_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram27_run box27029_0_gram27_left_eq box27029_0_gram27_right_eq box27029_0_gram28_checked box27029_0_gram35_checked

private theorem box27029_0_gram36_run : box27029_0_gram26_right.bind (run row27029Orientation.signs 0 0x0) = box27029_0_gram26_right :=
  run_from_zero row27029Orientation.signs 0 box27029_0_gram26_right

private def box27029_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram26_right 0 0 1 11 (161103119098886) false).map Grid.toRows)
private def box27029_0_gram36_left : Option (Grid 12) := box27029_0_gram36_leftRows.map Grid.ofRows
private theorem box27029_0_gram36_left_eq : splitChild? row27029Orientation.signs box27029_0_gram26_right 0 0 1 11 (161103119098886) false = box27029_0_gram36_left := by decide +kernel

private def box27029_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram26_right 0 0 1 11 (161103119098886) true).map Grid.toRows)
private def box27029_0_gram36_right : Option (Grid 12) := box27029_0_gram36_rightRows.map Grid.ofRows
private theorem box27029_0_gram36_right_eq : splitChild? row27029Orientation.signs box27029_0_gram26_right 0 0 1 11 (161103119098886) true = box27029_0_gram36_right := by decide +kernel

private def box27029_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram36_left.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_0_gram37_run0 : Option (Grid 12) := box27029_0_gram37_run0Rows.map Grid.ofRows
private theorem box27029_0_gram37_run0_eq : (box27029_0_gram36_left.bind (run row27029Orientation.signs 1 0xb051)) = box27029_0_gram37_run0 := by decide +kernel

private theorem box27029_0_gram37_run : box27029_0_gram36_left.bind (run row27029Orientation.signs 1 0xb051) = box27029_0_gram37_run0 :=
  box27029_0_gram37_run0_eq

private def box27029_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram37_run0 0 0 3 11 (-35657383547470) false).map Grid.toRows)
private def box27029_0_gram37_left : Option (Grid 12) := box27029_0_gram37_leftRows.map Grid.ofRows
private theorem box27029_0_gram37_left_eq : splitChild? row27029Orientation.signs box27029_0_gram37_run0 0 0 3 11 (-35657383547470) false = box27029_0_gram37_left := by decide +kernel

private def box27029_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram37_run0 0 0 3 11 (-35657383547470) true).map Grid.toRows)
private def box27029_0_gram37_right : Option (Grid 12) := box27029_0_gram37_rightRows.map Grid.ofRows
private theorem box27029_0_gram37_right_eq : splitChild? row27029Orientation.signs box27029_0_gram37_run0 0 0 3 11 (-35657383547470) true = box27029_0_gram37_right := by decide +kernel

private def box27029_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram37_left.bind (run row27029Orientation.signs 2 0xb05373b8))).map Grid.toRows)
private def box27029_0_gram38_run0 : Option (Grid 12) := box27029_0_gram38_run0Rows.map Grid.ofRows
private theorem box27029_0_gram38_run0_eq : (box27029_0_gram37_left.bind (run row27029Orientation.signs 2 0xb05373b8)) = box27029_0_gram38_run0 := by decide +kernel

private theorem box27029_0_gram38_run : box27029_0_gram37_left.bind (run row27029Orientation.signs 2 0xb05373b8) = box27029_0_gram38_run0 :=
  box27029_0_gram38_run0_eq

private def box27029_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram38_run0 0 0 1 11 (139576019125606) false).map Grid.toRows)
private def box27029_0_gram38_left : Option (Grid 12) := box27029_0_gram38_leftRows.map Grid.ofRows
private theorem box27029_0_gram38_left_eq : splitChild? row27029Orientation.signs box27029_0_gram38_run0 0 0 1 11 (139576019125606) false = box27029_0_gram38_left := by decide +kernel

private def box27029_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram38_run0 0 0 1 11 (139576019125606) true).map Grid.toRows)
private def box27029_0_gram38_right : Option (Grid 12) := box27029_0_gram38_rightRows.map Grid.ofRows
private theorem box27029_0_gram38_right_eq : splitChild? row27029Orientation.signs box27029_0_gram38_run0 0 0 1 11 (139576019125606) true = box27029_0_gram38_right := by decide +kernel

private def box27029_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram38_left.bind (run row27029Orientation.signs 16 0x423142838043a4b884b382b3b253a051b43132502150b410a1b550b1b451b031))).map Grid.toRows)
private def box27029_0_gram39_run0 : Option (Grid 12) := box27029_0_gram39_run0Rows.map Grid.ofRows
private theorem box27029_0_gram39_run0_eq : (box27029_0_gram38_left.bind (run row27029Orientation.signs 16 0x423142838043a4b884b382b3b253a051b43132502150b410a1b550b1b451b031)) = box27029_0_gram39_run0 := by decide +kernel

private theorem box27029_0_gram39_run : box27029_0_gram38_left.bind (run row27029Orientation.signs 16 0x423142838043a4b884b382b3b253a051b43132502150b410a1b550b1b451b031) = box27029_0_gram39_run0 :=
  box27029_0_gram39_run0_eq

private def box27029_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram39_run0 0 0 3 11 (-46681136284250) false).map Grid.toRows)
private def box27029_0_gram39_left : Option (Grid 12) := box27029_0_gram39_leftRows.map Grid.ofRows
private theorem box27029_0_gram39_left_eq : splitChild? row27029Orientation.signs box27029_0_gram39_run0 0 0 3 11 (-46681136284250) false = box27029_0_gram39_left := by decide +kernel

private def box27029_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram39_run0 0 0 3 11 (-46681136284250) true).map Grid.toRows)
private def box27029_0_gram39_right : Option (Grid 12) := box27029_0_gram39_rightRows.map Grid.ofRows
private theorem box27029_0_gram39_right_eq : splitChild? row27029Orientation.signs box27029_0_gram39_run0 0 0 3 11 (-46681136284250) true = box27029_0_gram39_right := by decide +kernel

private def box27029_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram39_left.bind (run row27029Orientation.signs 12 0x4250325050b1a34142b064a9a4b8a3b5a0b484b3b431b031))).map Grid.toRows)
private def box27029_0_gram40_run0 : Option (Grid 12) := box27029_0_gram40_run0Rows.map Grid.ofRows
private theorem box27029_0_gram40_run0_eq : (box27029_0_gram39_left.bind (run row27029Orientation.signs 12 0x4250325050b1a34142b064a9a4b8a3b5a0b484b3b431b031)) = box27029_0_gram40_run0 := by decide +kernel

private theorem box27029_0_gram40_run : box27029_0_gram39_left.bind (run row27029Orientation.signs 12 0x4250325050b1a34142b064a9a4b8a3b5a0b484b3b431b031) = box27029_0_gram40_run0 :=
  box27029_0_gram40_run0_eq

private def box27029_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram40_run0 0 0 1 11 (128812469138966) false).map Grid.toRows)
private def box27029_0_gram40_left : Option (Grid 12) := box27029_0_gram40_leftRows.map Grid.ofRows
private theorem box27029_0_gram40_left_eq : splitChild? row27029Orientation.signs box27029_0_gram40_run0 0 0 1 11 (128812469138966) false = box27029_0_gram40_left := by decide +kernel

private def box27029_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram40_run0 0 0 1 11 (128812469138966) true).map Grid.toRows)
private def box27029_0_gram40_right : Option (Grid 12) := box27029_0_gram40_rightRows.map Grid.ofRows
private theorem box27029_0_gram40_right_eq : splitChild? row27029Orientation.signs box27029_0_gram40_run0 0 0 1 11 (128812469138966) true = box27029_0_gram40_right := by decide +kernel

private def box27029_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram40_left.bind (run row27029Orientation.signs 8 0x542042b654b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_0_gram41_run0 : Option (Grid 12) := box27029_0_gram41_run0Rows.map Grid.ofRows
private theorem box27029_0_gram41_run0_eq : (box27029_0_gram40_left.bind (run row27029Orientation.signs 8 0x542042b654b3b25353b150b1b431b031)) = box27029_0_gram41_run0 := by decide +kernel

private theorem box27029_0_gram41_run : box27029_0_gram40_left.bind (run row27029Orientation.signs 8 0x542042b654b3b25353b150b1b431b031) = box27029_0_gram41_run0 :=
  box27029_0_gram41_run0_eq

def box27029_0_gram41 : Tree 12 := .close 8 0x542042b654b3b25353b150b1b431b031
private theorem box27029_0_gram41_checked : box27029_0_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram41_run (by decide +kernel)

private def box27029_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram40_right.bind (run row27029Orientation.signs 15 0xa043a07270323250a4b8a3b873a5a3b4a08484b3a25353b150b1b431b031))).map Grid.toRows)
private def box27029_0_gram42_run0 : Option (Grid 12) := box27029_0_gram42_run0Rows.map Grid.ofRows
private theorem box27029_0_gram42_run0_eq : (box27029_0_gram40_right.bind (run row27029Orientation.signs 15 0xa043a07270323250a4b8a3b873a5a3b4a08484b3a25353b150b1b431b031)) = box27029_0_gram42_run0 := by decide +kernel

private theorem box27029_0_gram42_run : box27029_0_gram40_right.bind (run row27029Orientation.signs 15 0xa043a07270323250a4b8a3b873a5a3b4a08484b3a25353b150b1b431b031) = box27029_0_gram42_run0 :=
  box27029_0_gram42_run0_eq

def box27029_0_gram42 : Tree 12 := .close 15 0xa043a07270323250a4b8a3b873a5a3b4a08484b3a25353b150b1b431b031
private theorem box27029_0_gram42_checked : box27029_0_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram42_run (by decide +kernel)

def box27029_0_gram40 : Tree 12 := .split 12 0x4250325050b1a34142b064a9a4b8a3b5a0b484b3b431b031 1 11 (128812469138966) box27029_0_gram41 box27029_0_gram42
private theorem box27029_0_gram40_checked : box27029_0_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram40_run box27029_0_gram40_left_eq box27029_0_gram40_right_eq box27029_0_gram41_checked box27029_0_gram42_checked

private def box27029_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram39_right.bind (run row27029Orientation.signs 32 0x9521214092b642b695a491a4a4b354b3b9a3ba53b251423154214280218082403210a3b8a3b7b78182712180a1b842b673a5a3b481b3814380438271a341218064a9a4b893b484b382b380b3b25353b1b431b031))).map Grid.toRows)
private def box27029_0_gram43_run0 : Option (Grid 12) := box27029_0_gram43_run0Rows.map Grid.ofRows
private theorem box27029_0_gram43_run0_eq : (box27029_0_gram39_right.bind (run row27029Orientation.signs 32 0x9521214092b642b695a491a4a4b354b3b9a3ba53b251423154214280218082403210a3b8a3b7b78182712180a1b842b673a5a3b481b3814380438271a341218064a9a4b893b484b382b380b3b25353b1b431b031)) = box27029_0_gram43_run0 := by decide +kernel

private def box27029_0_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram43_run0.bind (run row27029Orientation.signs 10 0x9521214092b642b695a491a4a4b354b3b9a3ba53))).map Grid.toRows)
private def box27029_0_gram43_run32 : Option (Grid 12) := box27029_0_gram43_run32Rows.map Grid.ofRows
private theorem box27029_0_gram43_run32_eq : (box27029_0_gram43_run0.bind (run row27029Orientation.signs 10 0x9521214092b642b695a491a4a4b354b3b9a3ba53)) = box27029_0_gram43_run32 := by decide +kernel

private theorem box27029_0_gram43_run : box27029_0_gram39_right.bind (run row27029Orientation.signs 42 0x9521214092b642b695a491a4a4b354b3b9a3ba53b251423154214280218082403210a3b8a3b7b78182712180a1b842b673a5a3b481b3814380438271a341218064a9a4b893b484b382b380b3b25353b1b431b031) = box27029_0_gram43_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x9521214092b642b695a491a4a4b354b3b9a3ba53b251423154214280218082403210a3b8a3b7b78182712180a1b842b673a5a3b481b3814380438271a341218064a9a4b893b484b382b380b3b25353b1b431b031 box27029_0_gram43_run0_eq (box27029_0_gram43_run32_eq)

def box27029_0_gram43 : Tree 12 := .close 42 0x9521214092b642b695a491a4a4b354b3b9a3ba53b251423154214280218082403210a3b8a3b7b78182712180a1b842b673a5a3b481b3814380438271a341218064a9a4b893b484b382b380b3b25353b1b431b031
private theorem box27029_0_gram43_checked : box27029_0_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram43_run (by decide +kernel)

def box27029_0_gram39 : Tree 12 := .split 16 0x423142838043a4b884b382b3b253a051b43132502150b410a1b550b1b451b031 3 11 (-46681136284250) box27029_0_gram40 box27029_0_gram43
private theorem box27029_0_gram39_checked : box27029_0_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram39_run box27029_0_gram39_left_eq box27029_0_gram39_right_eq box27029_0_gram40_checked box27029_0_gram43_checked

private def box27029_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram38_right.bind (run row27029Orientation.signs 18 0x84bab45154b3b45132504230a4b884b354b3b451a051541073b850b1b781b051b431b031))).map Grid.toRows)
private def box27029_0_gram44_run0 : Option (Grid 12) := box27029_0_gram44_run0Rows.map Grid.ofRows
private theorem box27029_0_gram44_run0_eq : (box27029_0_gram38_right.bind (run row27029Orientation.signs 18 0x84bab45154b3b45132504230a4b884b354b3b451a051541073b850b1b781b051b431b031)) = box27029_0_gram44_run0 := by decide +kernel

private theorem box27029_0_gram44_run : box27029_0_gram38_right.bind (run row27029Orientation.signs 18 0x84bab45154b3b45132504230a4b884b354b3b451a051541073b850b1b781b051b431b031) = box27029_0_gram44_run0 :=
  box27029_0_gram44_run0_eq

private def box27029_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram44_run0 0 0 3 11 (-46681136284250) false).map Grid.toRows)
private def box27029_0_gram44_left : Option (Grid 12) := box27029_0_gram44_leftRows.map Grid.ofRows
private theorem box27029_0_gram44_left_eq : splitChild? row27029Orientation.signs box27029_0_gram44_run0 0 0 3 11 (-46681136284250) false = box27029_0_gram44_left := by decide +kernel

private def box27029_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram44_run0 0 0 3 11 (-46681136284250) true).map Grid.toRows)
private def box27029_0_gram44_right : Option (Grid 12) := box27029_0_gram44_rightRows.map Grid.ofRows
private theorem box27029_0_gram44_right_eq : splitChild? row27029Orientation.signs box27029_0_gram44_run0 0 0 3 11 (-46681136284250) true = box27029_0_gram44_right := by decide +kernel

private def box27029_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram44_left.bind (run row27029Orientation.signs 14 0x43baa4b8a3b8a3b484b3b45154b0a350a4b8b4a8a0b484b3b431b031))).map Grid.toRows)
private def box27029_0_gram45_run0 : Option (Grid 12) := box27029_0_gram45_run0Rows.map Grid.ofRows
private theorem box27029_0_gram45_run0_eq : (box27029_0_gram44_left.bind (run row27029Orientation.signs 14 0x43baa4b8a3b8a3b484b3b45154b0a350a4b8b4a8a0b484b3b431b031)) = box27029_0_gram45_run0 := by decide +kernel

private theorem box27029_0_gram45_run : box27029_0_gram44_left.bind (run row27029Orientation.signs 14 0x43baa4b8a3b8a3b484b3b45154b0a350a4b8b4a8a0b484b3b431b031) = box27029_0_gram45_run0 :=
  box27029_0_gram45_run0_eq

def box27029_0_gram45 : Tree 12 := .close 14 0x43baa4b8a3b8a3b484b3b45154b0a350a4b8b4a8a0b484b3b431b031
private theorem box27029_0_gram45_checked : box27029_0_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram45_run (by decide +kernel)

private def box27029_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram44_right.bind (run row27029Orientation.signs 24 0xb0438043a1822130a4b8a175217571b584b382b3b752b2537031325071b550b1b451a287a0b454b382b3b253b043b431))).map Grid.toRows)
private def box27029_0_gram46_run0 : Option (Grid 12) := box27029_0_gram46_run0Rows.map Grid.ofRows
private theorem box27029_0_gram46_run0_eq : (box27029_0_gram44_right.bind (run row27029Orientation.signs 24 0xb0438043a1822130a4b8a175217571b584b382b3b752b2537031325071b550b1b451a287a0b454b382b3b253b043b431)) = box27029_0_gram46_run0 := by decide +kernel

private theorem box27029_0_gram46_run : box27029_0_gram44_right.bind (run row27029Orientation.signs 24 0xb0438043a1822130a4b8a175217571b584b382b3b752b2537031325071b550b1b451a287a0b454b382b3b253b043b431) = box27029_0_gram46_run0 :=
  box27029_0_gram46_run0_eq

private def box27029_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram46_run0 0 0 1 11 (150339569112246) false).map Grid.toRows)
private def box27029_0_gram46_left : Option (Grid 12) := box27029_0_gram46_leftRows.map Grid.ofRows
private theorem box27029_0_gram46_left_eq : splitChild? row27029Orientation.signs box27029_0_gram46_run0 0 0 1 11 (150339569112246) false = box27029_0_gram46_left := by decide +kernel

private def box27029_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram46_run0 0 0 1 11 (150339569112246) true).map Grid.toRows)
private def box27029_0_gram46_right : Option (Grid 12) := box27029_0_gram46_rightRows.map Grid.ofRows
private theorem box27029_0_gram46_right_eq : splitChild? row27029Orientation.signs box27029_0_gram46_run0 0 0 1 11 (150339569112246) true = box27029_0_gram46_right := by decide +kernel

private def box27029_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram46_left.bind (run row27029Orientation.signs 24 0x42b6b496b9a4a4b3b2a3ba83a382a372b2718271423164b0a2802180325064a9a4b8a3b480b3a07250b1a341b431b031))).map Grid.toRows)
private def box27029_0_gram47_run0 : Option (Grid 12) := box27029_0_gram47_run0Rows.map Grid.ofRows
private theorem box27029_0_gram47_run0_eq : (box27029_0_gram46_left.bind (run row27029Orientation.signs 24 0x42b6b496b9a4a4b3b2a3ba83a382a372b2718271423164b0a2802180325064a9a4b8a3b480b3a07250b1a341b431b031)) = box27029_0_gram47_run0 := by decide +kernel

private theorem box27029_0_gram47_run : box27029_0_gram46_left.bind (run row27029Orientation.signs 24 0x42b6b496b9a4a4b3b2a3ba83a382a372b2718271423164b0a2802180325064a9a4b8a3b480b3a07250b1a341b431b031) = box27029_0_gram47_run0 :=
  box27029_0_gram47_run0_eq

def box27029_0_gram47 : Tree 12 := .close 24 0x42b6b496b9a4a4b3b2a3ba83a382a372b2718271423164b0a2802180325064a9a4b8a3b480b3a07250b1a341b431b031
private theorem box27029_0_gram47_checked : box27029_0_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram47_run (by decide +kernel)

private def box27029_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram46_right.bind (run row27029Orientation.signs 14 0x82a3a382a372a2803250a3b4a0b480b3a07250b1b451a341b431b031))).map Grid.toRows)
private def box27029_0_gram48_run0 : Option (Grid 12) := box27029_0_gram48_run0Rows.map Grid.ofRows
private theorem box27029_0_gram48_run0_eq : (box27029_0_gram46_right.bind (run row27029Orientation.signs 14 0x82a3a382a372a2803250a3b4a0b480b3a07250b1b451a341b431b031)) = box27029_0_gram48_run0 := by decide +kernel

private theorem box27029_0_gram48_run : box27029_0_gram46_right.bind (run row27029Orientation.signs 14 0x82a3a382a372a2803250a3b4a0b480b3a07250b1b451a341b431b031) = box27029_0_gram48_run0 :=
  box27029_0_gram48_run0_eq

def box27029_0_gram48 : Tree 12 := .close 14 0x82a3a382a372a2803250a3b4a0b480b3a07250b1b451a341b431b031
private theorem box27029_0_gram48_checked : box27029_0_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram48_run (by decide +kernel)

def box27029_0_gram46 : Tree 12 := .split 24 0xb0438043a1822130a4b8a175217571b584b382b3b752b2537031325071b550b1b451a287a0b454b382b3b253b043b431 1 11 (150339569112246) box27029_0_gram47 box27029_0_gram48
private theorem box27029_0_gram46_checked : box27029_0_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram46_run box27029_0_gram46_left_eq box27029_0_gram46_right_eq box27029_0_gram47_checked box27029_0_gram48_checked

def box27029_0_gram44 : Tree 12 := .split 18 0x84bab45154b3b45132504230a4b884b354b3b451a051541073b850b1b781b051b431b031 3 11 (-46681136284250) box27029_0_gram45 box27029_0_gram46
private theorem box27029_0_gram44_checked : box27029_0_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram44_run box27029_0_gram44_left_eq box27029_0_gram44_right_eq box27029_0_gram45_checked box27029_0_gram46_checked

def box27029_0_gram38 : Tree 12 := .split 2 0xb05373b8 1 11 (139576019125606) box27029_0_gram39 box27029_0_gram44
private theorem box27029_0_gram38_checked : box27029_0_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram38_run box27029_0_gram38_left_eq box27029_0_gram38_right_eq box27029_0_gram39_checked box27029_0_gram44_checked

private theorem box27029_0_gram49_run : box27029_0_gram37_right.bind (run row27029Orientation.signs 0 0x0) = box27029_0_gram37_right :=
  run_from_zero row27029Orientation.signs 0 box27029_0_gram37_right

private def box27029_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram37_right 0 0 1 11 (139576019125606) false).map Grid.toRows)
private def box27029_0_gram49_left : Option (Grid 12) := box27029_0_gram49_leftRows.map Grid.ofRows
private theorem box27029_0_gram49_left_eq : splitChild? row27029Orientation.signs box27029_0_gram37_right 0 0 1 11 (139576019125606) false = box27029_0_gram49_left := by decide +kernel

private def box27029_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram37_right 0 0 1 11 (139576019125606) true).map Grid.toRows)
private def box27029_0_gram49_right : Option (Grid 12) := box27029_0_gram49_rightRows.map Grid.ofRows
private theorem box27029_0_gram49_right_eq : splitChild? row27029Orientation.signs box27029_0_gram37_right 0 0 1 11 (139576019125606) true = box27029_0_gram49_right := by decide +kernel

private def box27029_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram49_left.bind (run row27029Orientation.signs 29 0xa172a07265b1a281827161b0218060b1a081708182712180804363b484b342838271a051b43121808430a1b582b380b3b25353b150b1b451b031))).map Grid.toRows)
private def box27029_0_gram50_run0 : Option (Grid 12) := box27029_0_gram50_run0Rows.map Grid.ofRows
private theorem box27029_0_gram50_run0_eq : (box27029_0_gram49_left.bind (run row27029Orientation.signs 29 0xa172a07265b1a281827161b0218060b1a081708182712180804363b484b342838271a051b43121808430a1b582b380b3b25353b150b1b451b031)) = box27029_0_gram50_run0 := by decide +kernel

private theorem box27029_0_gram50_run : box27029_0_gram49_left.bind (run row27029Orientation.signs 29 0xa172a07265b1a281827161b0218060b1a081708182712180804363b484b342838271a051b43121808430a1b582b380b3b25353b150b1b451b031) = box27029_0_gram50_run0 :=
  box27029_0_gram50_run0_eq

private def box27029_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram50_run0 0 0 3 11 (-24633630810690) false).map Grid.toRows)
private def box27029_0_gram50_left : Option (Grid 12) := box27029_0_gram50_leftRows.map Grid.ofRows
private theorem box27029_0_gram50_left_eq : splitChild? row27029Orientation.signs box27029_0_gram50_run0 0 0 3 11 (-24633630810690) false = box27029_0_gram50_left := by decide +kernel

private def box27029_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram50_run0 0 0 3 11 (-24633630810690) true).map Grid.toRows)
private def box27029_0_gram50_right : Option (Grid 12) := box27029_0_gram50_rightRows.map Grid.ofRows
private theorem box27029_0_gram50_right_eq : splitChild? row27029Orientation.signs box27029_0_gram50_run0 0 0 3 11 (-24633630810690) true = box27029_0_gram50_right := by decide +kernel

private def box27029_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram50_left.bind (run row27029Orientation.signs 21 0x3240321042b63241214064a942b6b253a480321064a9a4b884b3a08253b18271a251b431423121803210))).map Grid.toRows)
private def box27029_0_gram51_run0 : Option (Grid 12) := box27029_0_gram51_run0Rows.map Grid.ofRows
private theorem box27029_0_gram51_run0_eq : (box27029_0_gram50_left.bind (run row27029Orientation.signs 21 0x3240321042b63241214064a942b6b253a480321064a9a4b884b3a08253b18271a251b431423121803210)) = box27029_0_gram51_run0 := by decide +kernel

private theorem box27029_0_gram51_run : box27029_0_gram50_left.bind (run row27029Orientation.signs 21 0x3240321042b63241214064a942b6b253a480321064a9a4b884b3a08253b18271a251b431423121803210) = box27029_0_gram51_run0 :=
  box27029_0_gram51_run0_eq

def box27029_0_gram51 : Tree 12 := .close 21 0x3240321042b63241214064a942b6b253a480321064a9a4b884b3a08253b18271a251b431423121803210
private theorem box27029_0_gram51_checked : box27029_0_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram51_run (by decide +kernel)

private def box27029_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram50_right.bind (run row27029Orientation.signs 27 0x3240321032b8429692b464b392b3b283b963b2536352423121806320321032b842b693b463b465b382b3b25353b1b431218063203210))).map Grid.toRows)
private def box27029_0_gram52_run0 : Option (Grid 12) := box27029_0_gram52_run0Rows.map Grid.ofRows
private theorem box27029_0_gram52_run0_eq : (box27029_0_gram50_right.bind (run row27029Orientation.signs 27 0x3240321032b8429692b464b392b3b283b963b2536352423121806320321032b842b693b463b465b382b3b25353b1b431218063203210)) = box27029_0_gram52_run0 := by decide +kernel

private theorem box27029_0_gram52_run : box27029_0_gram50_right.bind (run row27029Orientation.signs 27 0x3240321032b8429692b464b392b3b283b963b2536352423121806320321032b842b693b463b465b382b3b25353b1b431218063203210) = box27029_0_gram52_run0 :=
  box27029_0_gram52_run0_eq

def box27029_0_gram52 : Tree 12 := .close 27 0x3240321032b8429692b464b392b3b283b963b2536352423121806320321032b842b693b463b465b382b3b25353b1b431218063203210
private theorem box27029_0_gram52_checked : box27029_0_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram52_run (by decide +kernel)

def box27029_0_gram50 : Tree 12 := .split 29 0xa172a07265b1a281827161b0218060b1a081708182712180804363b484b342838271a051b43121808430a1b582b380b3b25353b150b1b451b031 3 11 (-24633630810690) box27029_0_gram51 box27029_0_gram52
private theorem box27029_0_gram50_checked : box27029_0_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram50_run box27029_0_gram50_left_eq box27029_0_gram50_right_eq box27029_0_gram51_checked box27029_0_gram52_checked

private def box27029_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram49_right.bind (run row27029Orientation.signs 31 0x8271a0512180804384b3b253a18270818271b431218032504230a175217582b380b3b25350b18671b451b0313250541073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_0_gram53_run0 : Option (Grid 12) := box27029_0_gram53_run0Rows.map Grid.ofRows
private theorem box27029_0_gram53_run0_eq : (box27029_0_gram49_right.bind (run row27029Orientation.signs 31 0x8271a0512180804384b3b253a18270818271b431218032504230a175217582b380b3b25350b18671b451b0313250541073b571b561b550b1b781b051b031)) = box27029_0_gram53_run0 := by decide +kernel

private theorem box27029_0_gram53_run : box27029_0_gram49_right.bind (run row27029Orientation.signs 31 0x8271a0512180804384b3b253a18270818271b431218032504230a175217582b380b3b25350b18671b451b0313250541073b571b561b550b1b781b051b031) = box27029_0_gram53_run0 :=
  box27029_0_gram53_run0_eq

private def box27029_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram53_run0 0 0 3 11 (-24633630810690) false).map Grid.toRows)
private def box27029_0_gram53_left : Option (Grid 12) := box27029_0_gram53_leftRows.map Grid.ofRows
private theorem box27029_0_gram53_left_eq : splitChild? row27029Orientation.signs box27029_0_gram53_run0 0 0 3 11 (-24633630810690) false = box27029_0_gram53_left := by decide +kernel

private def box27029_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram53_run0 0 0 3 11 (-24633630810690) true).map Grid.toRows)
private def box27029_0_gram53_right : Option (Grid 12) := box27029_0_gram53_rightRows.map Grid.ofRows
private theorem box27029_0_gram53_right_eq : splitChild? row27029Orientation.signs box27029_0_gram53_run0 0 0 3 11 (-24633630810690) true = box27029_0_gram53_right := by decide +kernel

private def box27029_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram53_left.bind (run row27029Orientation.signs 32 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172a28186718271a341b721a4802180325071b582b3b25381438043a172a07250b1a2817081b7212180325073b8a0b484b354b380b3b04350b18271b431b0312180))).map Grid.toRows)
private def box27029_0_gram54_run0 : Option (Grid 12) := box27029_0_gram54_run0Rows.map Grid.ofRows
private theorem box27029_0_gram54_run0_eq : (box27029_0_gram53_left.bind (run row27029Orientation.signs 32 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172a28186718271a341b721a4802180325071b582b3b25381438043a172a07250b1a2817081b7212180325073b8a0b484b354b380b3b04350b18271b431b0312180)) = box27029_0_gram54_run0 := by decide +kernel

private def box27029_0_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram54_run0.bind (run row27029Orientation.signs 32 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172))).map Grid.toRows)
private def box27029_0_gram54_run32 : Option (Grid 12) := box27029_0_gram54_run32Rows.map Grid.ofRows
private theorem box27029_0_gram54_run32_eq : (box27029_0_gram54_run0.bind (run row27029Orientation.signs 32 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172)) = box27029_0_gram54_run32 := by decide +kernel

private def box27029_0_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram54_run32.bind (run row27029Orientation.signs 4 0x5240423054205410))).map Grid.toRows)
private def box27029_0_gram54_run64 : Option (Grid 12) := box27029_0_gram54_run64Rows.map Grid.ofRows
private theorem box27029_0_gram54_run64_eq : (box27029_0_gram54_run32.bind (run row27029Orientation.signs 4 0x5240423054205410)) = box27029_0_gram54_run64 := by decide +kernel

private theorem box27029_0_gram54_run : box27029_0_gram53_left.bind (run row27029Orientation.signs 68 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172a28186718271a341b721a4802180325071b582b3b25381438043a172a07250b1a2817081b7212180325073b8a0b484b354b380b3b04350b18271b431b0312180) = box27029_0_gram54_run64 :=
  run_from_eq row27029Orientation.signs 32 36 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172a28186718271a341b721a4802180325071b582b3b25381438043a172a07250b1a2817081b7212180325073b8a0b484b354b380b3b04350b18271b431b0312180 box27029_0_gram54_run0_eq (run_from_eq row27029Orientation.signs 32 4 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172 box27029_0_gram54_run32_eq (box27029_0_gram54_run64_eq))

def box27029_0_gram54 : Tree 12 := .close 68 0x5240423054205410321032a852a742b6a3b450a3ba53a253a382a0828271b25142312180a34064a952a72175a6b3a28381438043637276b1a3b184a0a48063b871b5a3b4a082a172a28186718271a341b721a4802180325071b582b3b25381438043a172a07250b1a2817081b7212180325073b8a0b484b354b380b3b04350b18271b431b0312180
private theorem box27029_0_gram54_checked : box27029_0_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram54_run (by decide +kernel)

private def box27029_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram53_right.bind (run row27029Orientation.signs 32 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152a3b1a271827153212180321032b8a3b465b381438043a172a2818271b251a48021806320a3b863b832b8a0b484b382b380b3b253a07253b160b1a281b431b031))).map Grid.toRows)
private def box27029_0_gram55_run0 : Option (Grid 12) := box27029_0_gram55_run0Rows.map Grid.ofRows
private theorem box27029_0_gram55_run0_eq : (box27029_0_gram53_right.bind (run row27029Orientation.signs 32 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152a3b1a271827153212180321032b8a3b465b381438043a172a2818271b251a48021806320a3b863b832b8a0b484b382b380b3b253a07253b160b1a281b431b031)) = box27029_0_gram55_run0 := by decide +kernel

private def box27029_0_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram55_run0.bind (run row27029Orientation.signs 14 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152))).map Grid.toRows)
private def box27029_0_gram55_run32 : Option (Grid 12) := box27029_0_gram55_run32Rows.map Grid.ofRows
private theorem box27029_0_gram55_run32_eq : (box27029_0_gram55_run0.bind (run row27029Orientation.signs 14 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152)) = box27029_0_gram55_run32 := by decide +kernel

private theorem box27029_0_gram55_run : box27029_0_gram53_right.bind (run row27029Orientation.signs 46 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152a3b1a271827153212180321032b8a3b465b381438043a172a2818271b251a48021806320a3b863b832b8a0b484b382b380b3b253a07253b160b1a281b431b031) = box27029_0_gram55_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152a3b1a271827153212180321032b8a3b465b381438043a172a2818271b251a48021806320a3b863b832b8a0b484b382b380b3b253a07253b160b1a281b431b031 box27029_0_gram55_run0_eq (box27029_0_gram55_run32_eq)

def box27029_0_gram55 : Tree 12 := .close 46 0x217676a561a5a694a6b376b365b3a4b364b3ba53a382a17263526152a3b1a271827153212180321032b8a3b465b381438043a172a2818271b251a48021806320a3b863b832b8a0b484b382b380b3b253a07253b160b1a281b431b031
private theorem box27029_0_gram55_checked : box27029_0_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram55_run (by decide +kernel)

def box27029_0_gram53 : Tree 12 := .split 31 0x8271a0512180804384b3b253a18270818271b431218032504230a175217582b380b3b25350b18671b451b0313250541073b571b561b550b1b781b051b031 3 11 (-24633630810690) box27029_0_gram54 box27029_0_gram55
private theorem box27029_0_gram53_checked : box27029_0_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram53_run box27029_0_gram53_left_eq box27029_0_gram53_right_eq box27029_0_gram54_checked box27029_0_gram55_checked

def box27029_0_gram49 : Tree 12 := .split 0 0x0 1 11 (139576019125606) box27029_0_gram50 box27029_0_gram53
private theorem box27029_0_gram49_checked : box27029_0_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram49_run box27029_0_gram49_left_eq box27029_0_gram49_right_eq box27029_0_gram50_checked box27029_0_gram53_checked

def box27029_0_gram37 : Tree 12 := .split 1 0xb051 3 11 (-35657383547470) box27029_0_gram38 box27029_0_gram49
private theorem box27029_0_gram37_checked : box27029_0_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_0_gram37_run box27029_0_gram37_left_eq box27029_0_gram37_right_eq box27029_0_gram38_checked box27029_0_gram49_checked

private def box27029_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram36_right.bind (run row27029Orientation.signs 6 0xa051b275b043b781b051b431))).map Grid.toRows)
private def box27029_0_gram56_run0 : Option (Grid 12) := box27029_0_gram56_run0Rows.map Grid.ofRows
private theorem box27029_0_gram56_run0_eq : (box27029_0_gram36_right.bind (run row27029Orientation.signs 6 0xa051b275b043b781b051b431)) = box27029_0_gram56_run0 := by decide +kernel

private theorem box27029_0_gram56_run : box27029_0_gram36_right.bind (run row27029Orientation.signs 6 0xa051b275b043b781b051b431) = box27029_0_gram56_run0 :=
  box27029_0_gram56_run0_eq

private def box27029_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram56_run0 0 0 3 11 (-35657383547470) false).map Grid.toRows)
private def box27029_0_gram56_left : Option (Grid 12) := box27029_0_gram56_leftRows.map Grid.ofRows
private theorem box27029_0_gram56_left_eq : splitChild? row27029Orientation.signs box27029_0_gram56_run0 0 0 3 11 (-35657383547470) false = box27029_0_gram56_left := by decide +kernel

private def box27029_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram56_run0 0 0 3 11 (-35657383547470) true).map Grid.toRows)
private def box27029_0_gram56_right : Option (Grid 12) := box27029_0_gram56_rightRows.map Grid.ofRows
private theorem box27029_0_gram56_right_eq : splitChild? row27029Orientation.signs box27029_0_gram56_run0 0 0 3 11 (-35657383547470) true = box27029_0_gram56_right := by decide +kernel

private def box27029_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram56_left.bind (run row27029Orientation.signs 31 0x32a832a7a3b4a4b382b3b253a253a3503250b43073b8a3b7ba75a0b4b753b043b05153415041b43154b0b43073b8a3b573b5b143b04350b1b431b031b430))).map Grid.toRows)
private def box27029_0_gram57_run0 : Option (Grid 12) := box27029_0_gram57_run0Rows.map Grid.ofRows
private theorem box27029_0_gram57_run0_eq : (box27029_0_gram56_left.bind (run row27029Orientation.signs 31 0x32a832a7a3b4a4b382b3b253a253a3503250b43073b8a3b7ba75a0b4b753b043b05153415041b43154b0b43073b8a3b573b5b143b04350b1b431b031b430)) = box27029_0_gram57_run0 := by decide +kernel

private theorem box27029_0_gram57_run : box27029_0_gram56_left.bind (run row27029Orientation.signs 31 0x32a832a7a3b4a4b382b3b253a253a3503250b43073b8a3b7ba75a0b4b753b043b05153415041b43154b0b43073b8a3b573b5b143b04350b1b431b031b430) = box27029_0_gram57_run0 :=
  box27029_0_gram57_run0_eq

def box27029_0_gram57 : Tree 12 := .close 31 0x32a832a7a3b4a4b382b3b253a253a3503250b43073b8a3b7ba75a0b4b753b043b05153415041b43154b0b43073b8a3b573b5b143b04350b1b431b031b430
private theorem box27029_0_gram57_checked : box27029_0_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram57_run (by decide +kernel)

private def box27029_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram56_right.bind (run row27029Orientation.signs 3 0x541050b173b5))).map Grid.toRows)
private def box27029_0_gram58_run0 : Option (Grid 12) := box27029_0_gram58_run0Rows.map Grid.ofRows
private theorem box27029_0_gram58_run0_eq : (box27029_0_gram56_right.bind (run row27029Orientation.signs 3 0x541050b173b5)) = box27029_0_gram58_run0 := by decide +kernel

private theorem box27029_0_gram58_run : box27029_0_gram56_right.bind (run row27029Orientation.signs 3 0x541050b173b5) = box27029_0_gram58_run0 :=
  box27029_0_gram58_run0_eq

private def box27029_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram58_run0 0 0 1 11 (182630219072166) false).map Grid.toRows)
private def box27029_0_gram58_left : Option (Grid 12) := box27029_0_gram58_leftRows.map Grid.ofRows
private theorem box27029_0_gram58_left_eq : splitChild? row27029Orientation.signs box27029_0_gram58_run0 0 0 1 11 (182630219072166) false = box27029_0_gram58_left := by decide +kernel

private def box27029_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram58_run0 0 0 1 11 (182630219072166) true).map Grid.toRows)
private def box27029_0_gram58_right : Option (Grid 12) := box27029_0_gram58_rightRows.map Grid.ofRows
private theorem box27029_0_gram58_right_eq : splitChild? row27029Orientation.signs box27029_0_gram58_run0 0 0 1 11 (182630219072166) true = box27029_0_gram58_right := by decide +kernel

private def box27029_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram58_left.bind (run row27029Orientation.signs 32 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b363528671a4b071b561b5ba7565b365b2a0826372a072b752735263b8a28782b3b253703276b18671b451a051325071b561b554b380b3b04350b1b451b051b431b031))).map Grid.toRows)
private def box27029_0_gram59_run0 : Option (Grid 12) := box27029_0_gram59_run0Rows.map Grid.ofRows
private theorem box27029_0_gram59_run0_eq : (box27029_0_gram58_left.bind (run row27029Orientation.signs 32 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b363528671a4b071b561b5ba7565b365b2a0826372a072b752735263b8a28782b3b253703276b18671b451a051325071b561b554b380b3b04350b1b451b051b431b031)) = box27029_0_gram59_run0 := by decide +kernel

private def box27029_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram59_run0.bind (run row27029Orientation.signs 14 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b36352))).map Grid.toRows)
private def box27029_0_gram59_run32 : Option (Grid 12) := box27029_0_gram59_run32Rows.map Grid.ofRows
private theorem box27029_0_gram59_run32_eq : (box27029_0_gram59_run0.bind (run row27029Orientation.signs 14 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b36352)) = box27029_0_gram59_run32 := by decide +kernel

private theorem box27029_0_gram59_run : box27029_0_gram58_left.bind (run row27029Orientation.signs 46 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b363528671a4b071b561b5ba7565b365b2a0826372a072b752735263b8a28782b3b253703276b18671b451a051325071b561b554b380b3b04350b1b451b051b431b031) = box27029_0_gram59_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b363528671a4b071b561b5ba7565b365b2a0826372a072b752735263b8a28782b3b253703276b18671b451a051325071b561b554b380b3b04350b1b451b051b431b031 box27029_0_gram59_run0_eq (box27029_0_gram59_run32_eq)

def box27029_0_gram59 : Tree 12 := .close 46 0x60b4b064605465b363526052b4a064a9a6b863b8a0b486b365b363528671a4b071b561b5ba7565b365b2a0826372a072b752735263b8a28782b3b253703276b18671b451a051325071b561b554b380b3b04350b1b451b051b431b031
private theorem box27029_0_gram59_checked : box27029_0_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box27029_0_gram59_run (by decide +kernel)

private def box27029_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_gram58_right.bind (run row27029Orientation.signs 1 0xb531))).map Grid.toRows)
private def box27029_0_gram60_run0 : Option (Grid 12) := box27029_0_gram60_run0Rows.map Grid.ofRows
private theorem box27029_0_gram60_run0_eq : (box27029_0_gram58_right.bind (run row27029Orientation.signs 1 0xb531)) = box27029_0_gram60_run0 := by decide +kernel

private theorem box27029_0_gram60_run : box27029_0_gram58_right.bind (run row27029Orientation.signs 1 0xb531) = box27029_0_gram60_run0 :=
  box27029_0_gram60_run0_eq

def box27029_0_gram60 : Tree 12 := .close 1 0xb531
private theorem box27029_0_gram60_checked : box27029_0_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box27029_0_gram60_run (by decide +kernel)

def box27029_0_gram58 : Tree 12 := .split 3 0x541050b173b5 1 11 (182630219072166) box27029_0_gram59 box27029_0_gram60
private theorem box27029_0_gram58_checked : box27029_0_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram56_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram58_run box27029_0_gram58_left_eq box27029_0_gram58_right_eq box27029_0_gram59_checked box27029_0_gram60_checked

def box27029_0_gram56 : Tree 12 := .split 6 0xa051b275b043b781b051b431 3 11 (-35657383547470) box27029_0_gram57 box27029_0_gram58
private theorem box27029_0_gram56_checked : box27029_0_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram56_run box27029_0_gram56_left_eq box27029_0_gram56_right_eq box27029_0_gram57_checked box27029_0_gram58_checked

def box27029_0_gram36 : Tree 12 := .split 0 0x0 1 11 (161103119098886) box27029_0_gram37 box27029_0_gram56
private theorem box27029_0_gram36_checked : box27029_0_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram36_run box27029_0_gram36_left_eq box27029_0_gram36_right_eq box27029_0_gram37_checked box27029_0_gram56_checked

def box27029_0_gram26 : Tree 12 := .split 2 0x61b5b781 3 11 (-57704889021029) box27029_0_gram27 box27029_0_gram36
theorem box27029_0_gram26_checked : box27029_0_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram26_run box27029_0_gram26_left_eq box27029_0_gram26_right_eq box27029_0_gram27_checked box27029_0_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
