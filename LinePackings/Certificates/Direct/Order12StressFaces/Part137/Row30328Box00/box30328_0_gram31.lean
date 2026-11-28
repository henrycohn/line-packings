module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_0_gram31_run0 : Option (Grid 12) := box30328_0_gram31_run0Rows.map Grid.ofRows
private theorem box30328_0_gram31_run0_eq : (box30328_0_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_0_gram31_run0 := by decide +kernel

private theorem box30328_0_gram31_run : box30328_0_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_0_gram31_run0 :=
  box30328_0_gram31_run0_eq

private def box30328_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram31_run0 0 0 5 7 (-111228342855733) false).map Grid.toRows)
private def box30328_0_gram31_left : Option (Grid 12) := box30328_0_gram31_leftRows.map Grid.ofRows
private theorem box30328_0_gram31_left_eq : splitChild? row30328Orientation.signs box30328_0_gram31_run0 0 0 5 7 (-111228342855733) false = box30328_0_gram31_left := by decide +kernel

private def box30328_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram31_run0 0 0 5 7 (-111228342855733) true).map Grid.toRows)
private def box30328_0_gram31_right : Option (Grid 12) := box30328_0_gram31_rightRows.map Grid.ofRows
private theorem box30328_0_gram31_right_eq : splitChild? row30328Orientation.signs box30328_0_gram31_run0 0 0 5 7 (-111228342855733) true = box30328_0_gram31_right := by decide +kernel

private def box30328_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram31_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_0_gram32_run0 : Option (Grid 12) := box30328_0_gram32_run0Rows.map Grid.ofRows
private theorem box30328_0_gram32_run0_eq : (box30328_0_gram31_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_0_gram32_run0 := by decide +kernel

private theorem box30328_0_gram32_run : box30328_0_gram31_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_0_gram32_run0 :=
  box30328_0_gram32_run0_eq

private def box30328_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram32_run0 0 0 0 5 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram32_left : Option (Grid 12) := box30328_0_gram32_leftRows.map Grid.ofRows
private theorem box30328_0_gram32_left_eq : splitChild? row30328Orientation.signs box30328_0_gram32_run0 0 0 0 5 (61200558828427) false = box30328_0_gram32_left := by decide +kernel

private def box30328_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram32_run0 0 0 0 5 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram32_right : Option (Grid 12) := box30328_0_gram32_rightRows.map Grid.ofRows
private theorem box30328_0_gram32_right_eq : splitChild? row30328Orientation.signs box30328_0_gram32_run0 0 0 0 5 (61200558828427) true = box30328_0_gram32_right := by decide +kernel

private def box30328_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram32_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_0_gram33_run0 : Option (Grid 12) := box30328_0_gram33_run0Rows.map Grid.ofRows
private theorem box30328_0_gram33_run0_eq : (box30328_0_gram32_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_0_gram33_run0 := by decide +kernel

private theorem box30328_0_gram33_run : box30328_0_gram32_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_0_gram33_run0 :=
  box30328_0_gram33_run0_eq

private def box30328_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram33_run0 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram33_left : Option (Grid 12) := box30328_0_gram33_leftRows.map Grid.ofRows
private theorem box30328_0_gram33_left_eq : splitChild? row30328Orientation.signs box30328_0_gram33_run0 0 0 0 7 (156381920337462) false = box30328_0_gram33_left := by decide +kernel

private def box30328_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram33_run0 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram33_right : Option (Grid 12) := box30328_0_gram33_rightRows.map Grid.ofRows
private theorem box30328_0_gram33_right_eq : splitChild? row30328Orientation.signs box30328_0_gram33_run0 0 0 0 7 (156381920337462) true = box30328_0_gram33_right := by decide +kernel

private def box30328_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram33_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150502121508073a052))).map Grid.toRows)
private def box30328_0_gram34_run0 : Option (Grid 12) := box30328_0_gram34_run0Rows.map Grid.ofRows
private theorem box30328_0_gram34_run0_eq : (box30328_0_gram33_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150502121508073a052)) = box30328_0_gram34_run0 := by decide +kernel

private theorem box30328_0_gram34_run : box30328_0_gram33_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150502121508073a052) = box30328_0_gram34_run0 :=
  box30328_0_gram34_run0_eq

private def box30328_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram34_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram34_left : Option (Grid 12) := box30328_0_gram34_leftRows.map Grid.ofRows
private theorem box30328_0_gram34_left_eq : splitChild? row30328Orientation.signs box30328_0_gram34_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram34_left := by decide +kernel

private def box30328_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram34_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram34_right : Option (Grid 12) := box30328_0_gram34_rightRows.map Grid.ofRows
private theorem box30328_0_gram34_right_eq : splitChild? row30328Orientation.signs box30328_0_gram34_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram34_right := by decide +kernel

private def box30328_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram34_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_0_gram35_run0 : Option (Grid 12) := box30328_0_gram35_run0Rows.map Grid.ofRows
private theorem box30328_0_gram35_run0_eq : (box30328_0_gram34_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_0_gram35_run0 := by decide +kernel

private theorem box30328_0_gram35_run : box30328_0_gram34_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_0_gram35_run0 :=
  box30328_0_gram35_run0_eq

private def box30328_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram35_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram35_left : Option (Grid 12) := box30328_0_gram35_leftRows.map Grid.ofRows
private theorem box30328_0_gram35_left_eq : splitChild? row30328Orientation.signs box30328_0_gram35_run0 0 0 0 7 (132586579960203) false = box30328_0_gram35_left := by decide +kernel

private def box30328_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram35_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram35_right : Option (Grid 12) := box30328_0_gram35_rightRows.map Grid.ofRows
private theorem box30328_0_gram35_right_eq : splitChild? row30328Orientation.signs box30328_0_gram35_run0 0 0 0 7 (132586579960203) true = box30328_0_gram35_right := by decide +kernel

private def box30328_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram35_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_0_gram36_run0 : Option (Grid 12) := box30328_0_gram36_run0Rows.map Grid.ofRows
private theorem box30328_0_gram36_run0_eq : (box30328_0_gram35_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a07232707250)) = box30328_0_gram36_run0 := by decide +kernel

private theorem box30328_0_gram36_run : box30328_0_gram35_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a07232707250) = box30328_0_gram36_run0 :=
  box30328_0_gram36_run0_eq

def box30328_0_gram36 : Tree 12 := .close 15 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a07232707250
private theorem box30328_0_gram36_checked : box30328_0_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram36_run (by decide +kernel)

private def box30328_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram35_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_0_gram37_run0 : Option (Grid 12) := box30328_0_gram37_run0Rows.map Grid.ofRows
private theorem box30328_0_gram37_run0_eq : (box30328_0_gram35_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230)) = box30328_0_gram37_run0 := by decide +kernel

private theorem box30328_0_gram37_run : box30328_0_gram35_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230) = box30328_0_gram37_run0 :=
  box30328_0_gram37_run0_eq

def box30328_0_gram37 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230
private theorem box30328_0_gram37_checked : box30328_0_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram37_run (by decide +kernel)

def box30328_0_gram35 : Tree 12 := .split 1 0xba75 0 7 (132586579960203) box30328_0_gram36 box30328_0_gram37
private theorem box30328_0_gram35_checked : box30328_0_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram35_run box30328_0_gram35_left_eq box30328_0_gram35_right_eq box30328_0_gram36_checked box30328_0_gram37_checked

private def box30328_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram34_right.bind (run row30328Orientation.signs 2 0xa8b5ba75))).map Grid.toRows)
private def box30328_0_gram38_run0 : Option (Grid 12) := box30328_0_gram38_run0Rows.map Grid.ofRows
private theorem box30328_0_gram38_run0_eq : (box30328_0_gram34_right.bind (run row30328Orientation.signs 2 0xa8b5ba75)) = box30328_0_gram38_run0 := by decide +kernel

private theorem box30328_0_gram38_run : box30328_0_gram34_right.bind (run row30328Orientation.signs 2 0xa8b5ba75) = box30328_0_gram38_run0 :=
  box30328_0_gram38_run0_eq

private def box30328_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram38_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram38_left : Option (Grid 12) := box30328_0_gram38_leftRows.map Grid.ofRows
private theorem box30328_0_gram38_left_eq : splitChild? row30328Orientation.signs box30328_0_gram38_run0 0 0 0 7 (132586579960203) false = box30328_0_gram38_left := by decide +kernel

private def box30328_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram38_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram38_right : Option (Grid 12) := box30328_0_gram38_rightRows.map Grid.ofRows
private theorem box30328_0_gram38_right_eq : splitChild? row30328Orientation.signs box30328_0_gram38_run0 0 0 0 7 (132586579960203) true = box30328_0_gram38_right := by decide +kernel

private def box30328_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram38_left.bind (run row30328Orientation.signs 6 0x50b7b0a7a085a87580738750))).map Grid.toRows)
private def box30328_0_gram39_run0 : Option (Grid 12) := box30328_0_gram39_run0Rows.map Grid.ofRows
private theorem box30328_0_gram39_run0_eq : (box30328_0_gram38_left.bind (run row30328Orientation.signs 6 0x50b7b0a7a085a87580738750)) = box30328_0_gram39_run0 := by decide +kernel

private theorem box30328_0_gram39_run : box30328_0_gram38_left.bind (run row30328Orientation.signs 6 0x50b7b0a7a085a87580738750) = box30328_0_gram39_run0 :=
  box30328_0_gram39_run0_eq

def box30328_0_gram39 : Tree 12 := .close 6 0x50b7b0a7a085a87580738750
private theorem box30328_0_gram39_checked : box30328_0_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram39_run (by decide +kernel)

private def box30328_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram38_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230))).map Grid.toRows)
private def box30328_0_gram40_run0 : Option (Grid 12) := box30328_0_gram40_run0Rows.map Grid.ofRows
private theorem box30328_0_gram40_run0_eq : (box30328_0_gram38_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230)) = box30328_0_gram40_run0 := by decide +kernel

private theorem box30328_0_gram40_run : box30328_0_gram38_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230) = box30328_0_gram40_run0 :=
  box30328_0_gram40_run0_eq

def box30328_0_gram40 : Tree 12 := .close 7 0x70a5a075a072a052a27072507230
private theorem box30328_0_gram40_checked : box30328_0_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram40_run (by decide +kernel)

def box30328_0_gram38 : Tree 12 := .split 2 0xa8b5ba75 0 7 (132586579960203) box30328_0_gram39 box30328_0_gram40
private theorem box30328_0_gram38_checked : box30328_0_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram38_run box30328_0_gram38_left_eq box30328_0_gram38_right_eq box30328_0_gram39_checked box30328_0_gram40_checked

def box30328_0_gram34 : Tree 12 := .split 10 0x502121505021215050212150502121508073a052 5 7 (-157600471973857) box30328_0_gram35 box30328_0_gram38
private theorem box30328_0_gram34_checked : box30328_0_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram34_run box30328_0_gram34_left_eq box30328_0_gram34_right_eq box30328_0_gram35_checked box30328_0_gram38_checked

private def box30328_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram33_right.bind (run row30328Orientation.signs 7 0x5021215050212150502121507230))).map Grid.toRows)
private def box30328_0_gram41_run0 : Option (Grid 12) := box30328_0_gram41_run0Rows.map Grid.ofRows
private theorem box30328_0_gram41_run0_eq : (box30328_0_gram33_right.bind (run row30328Orientation.signs 7 0x5021215050212150502121507230)) = box30328_0_gram41_run0 := by decide +kernel

private theorem box30328_0_gram41_run : box30328_0_gram33_right.bind (run row30328Orientation.signs 7 0x5021215050212150502121507230) = box30328_0_gram41_run0 :=
  box30328_0_gram41_run0_eq

private def box30328_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram41_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram41_left : Option (Grid 12) := box30328_0_gram41_leftRows.map Grid.ofRows
private theorem box30328_0_gram41_left_eq : splitChild? row30328Orientation.signs box30328_0_gram41_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram41_left := by decide +kernel

private def box30328_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram41_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram41_right : Option (Grid 12) := box30328_0_gram41_rightRows.map Grid.ofRows
private theorem box30328_0_gram41_right_eq : splitChild? row30328Orientation.signs box30328_0_gram41_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram41_right := by decide +kernel

private def box30328_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram41_left.bind (run row30328Orientation.signs 6 0x723032a772a5a37232707250))).map Grid.toRows)
private def box30328_0_gram42_run0 : Option (Grid 12) := box30328_0_gram42_run0Rows.map Grid.ofRows
private theorem box30328_0_gram42_run0_eq : (box30328_0_gram41_left.bind (run row30328Orientation.signs 6 0x723032a772a5a37232707250)) = box30328_0_gram42_run0 := by decide +kernel

private theorem box30328_0_gram42_run : box30328_0_gram41_left.bind (run row30328Orientation.signs 6 0x723032a772a5a37232707250) = box30328_0_gram42_run0 :=
  box30328_0_gram42_run0_eq

def box30328_0_gram42 : Tree 12 := .close 6 0x723032a772a5a37232707250
private theorem box30328_0_gram42_checked : box30328_0_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram42_run (by decide +kernel)

private theorem box30328_0_gram43_run : box30328_0_gram41_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram41_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram41_right

private def box30328_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram41_right 0 0 0 7 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram43_left : Option (Grid 12) := box30328_0_gram43_leftRows.map Grid.ofRows
private theorem box30328_0_gram43_left_eq : splitChild? row30328Orientation.signs box30328_0_gram41_right 0 0 0 7 (180177260714721) false = box30328_0_gram43_left := by decide +kernel

private def box30328_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram41_right 0 0 0 7 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram43_right : Option (Grid 12) := box30328_0_gram43_rightRows.map Grid.ofRows
private theorem box30328_0_gram43_right_eq : splitChild? row30328Orientation.signs box30328_0_gram41_right 0 0 0 7 (180177260714721) true = box30328_0_gram43_right := by decide +kernel

private def box30328_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram43_left.bind (run row30328Orientation.signs 8 0x73507530532053a732a7a37232707250))).map Grid.toRows)
private def box30328_0_gram44_run0 : Option (Grid 12) := box30328_0_gram44_run0Rows.map Grid.ofRows
private theorem box30328_0_gram44_run0_eq : (box30328_0_gram43_left.bind (run row30328Orientation.signs 8 0x73507530532053a732a7a37232707250)) = box30328_0_gram44_run0 := by decide +kernel

private theorem box30328_0_gram44_run : box30328_0_gram43_left.bind (run row30328Orientation.signs 8 0x73507530532053a732a7a37232707250) = box30328_0_gram44_run0 :=
  box30328_0_gram44_run0_eq

def box30328_0_gram44 : Tree 12 := .close 8 0x73507530532053a732a7a37232707250
private theorem box30328_0_gram44_checked : box30328_0_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram44_run (by decide +kernel)

private def box30328_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram43_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_0_gram45_run0 : Option (Grid 12) := box30328_0_gram45_run0Rows.map Grid.ofRows
private theorem box30328_0_gram45_run0_eq : (box30328_0_gram43_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_0_gram45_run0 := by decide +kernel

private theorem box30328_0_gram45_run : box30328_0_gram43_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_0_gram45_run0 :=
  box30328_0_gram45_run0_eq

def box30328_0_gram45 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_0_gram45_checked : box30328_0_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram45_run (by decide +kernel)

def box30328_0_gram43 : Tree 12 := .split 0 0x0 0 7 (180177260714721) box30328_0_gram44 box30328_0_gram45
private theorem box30328_0_gram43_checked : box30328_0_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram43_run box30328_0_gram43_left_eq box30328_0_gram43_right_eq box30328_0_gram44_checked box30328_0_gram45_checked

def box30328_0_gram41 : Tree 12 := .split 7 0x5021215050212150502121507230 5 7 (-157600471973857) box30328_0_gram42 box30328_0_gram43
private theorem box30328_0_gram41_checked : box30328_0_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram41_run box30328_0_gram41_left_eq box30328_0_gram41_right_eq box30328_0_gram42_checked box30328_0_gram43_checked

def box30328_0_gram33 : Tree 12 := .split 1 0xb051 0 7 (156381920337462) box30328_0_gram34 box30328_0_gram41
private theorem box30328_0_gram33_checked : box30328_0_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram33_run box30328_0_gram33_left_eq box30328_0_gram33_right_eq box30328_0_gram34_checked box30328_0_gram41_checked

private theorem box30328_0_gram46_run : box30328_0_gram32_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram32_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram32_right

private def box30328_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram32_right 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram46_left : Option (Grid 12) := box30328_0_gram46_leftRows.map Grid.ofRows
private theorem box30328_0_gram46_left_eq : splitChild? row30328Orientation.signs box30328_0_gram32_right 0 0 0 7 (156381920337462) false = box30328_0_gram46_left := by decide +kernel

private def box30328_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram32_right 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram46_right : Option (Grid 12) := box30328_0_gram46_rightRows.map Grid.ofRows
private theorem box30328_0_gram46_right_eq : splitChild? row30328Orientation.signs box30328_0_gram32_right 0 0 0 7 (156381920337462) true = box30328_0_gram46_right := by decide +kernel

private def box30328_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram46_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_0_gram47_run0 : Option (Grid 12) := box30328_0_gram47_run0Rows.map Grid.ofRows
private theorem box30328_0_gram47_run0_eq : (box30328_0_gram46_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_0_gram47_run0 := by decide +kernel

private theorem box30328_0_gram47_run : box30328_0_gram46_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_0_gram47_run0 :=
  box30328_0_gram47_run0_eq

private def box30328_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram47_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram47_left : Option (Grid 12) := box30328_0_gram47_leftRows.map Grid.ofRows
private theorem box30328_0_gram47_left_eq : splitChild? row30328Orientation.signs box30328_0_gram47_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram47_left := by decide +kernel

private def box30328_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram47_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram47_right : Option (Grid 12) := box30328_0_gram47_rightRows.map Grid.ofRows
private theorem box30328_0_gram47_right_eq : splitChild? row30328Orientation.signs box30328_0_gram47_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram47_right := by decide +kernel

private def box30328_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_0_gram48_run0 : Option (Grid 12) := box30328_0_gram48_run0Rows.map Grid.ofRows
private theorem box30328_0_gram48_run0_eq : (box30328_0_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_0_gram48_run0 := by decide +kernel

private theorem box30328_0_gram48_run : box30328_0_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_0_gram48_run0 :=
  box30328_0_gram48_run0_eq

private def box30328_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram48_run0 0 0 0 5 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram48_left : Option (Grid 12) := box30328_0_gram48_leftRows.map Grid.ofRows
private theorem box30328_0_gram48_left_eq : splitChild? row30328Orientation.signs box30328_0_gram48_run0 0 0 0 5 (84995899205686) false = box30328_0_gram48_left := by decide +kernel

private def box30328_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram48_run0 0 0 0 5 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram48_right : Option (Grid 12) := box30328_0_gram48_rightRows.map Grid.ofRows
private theorem box30328_0_gram48_right_eq : splitChild? row30328Orientation.signs box30328_0_gram48_run0 0 0 0 5 (84995899205686) true = box30328_0_gram48_right := by decide +kernel

private def box30328_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_0_gram49_run0 : Option (Grid 12) := box30328_0_gram49_run0Rows.map Grid.ofRows
private theorem box30328_0_gram49_run0_eq : (box30328_0_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_0_gram49_run0 := by decide +kernel

private theorem box30328_0_gram49_run : box30328_0_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_0_gram49_run0 :=
  box30328_0_gram49_run0_eq

private def box30328_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram49_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram49_left : Option (Grid 12) := box30328_0_gram49_leftRows.map Grid.ofRows
private theorem box30328_0_gram49_left_eq : splitChild? row30328Orientation.signs box30328_0_gram49_run0 0 0 0 7 (132586579960203) false = box30328_0_gram49_left := by decide +kernel

private def box30328_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram49_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram49_right : Option (Grid 12) := box30328_0_gram49_rightRows.map Grid.ofRows
private theorem box30328_0_gram49_right_eq : splitChild? row30328Orientation.signs box30328_0_gram49_run0 0 0 0 7 (132586579960203) true = box30328_0_gram49_right := by decide +kernel

private def box30328_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram49_left.bind (run row30328Orientation.signs 32 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210b073a372a0726072b052a05172a0a120b210b376b073a072a05172a063703270a12063b8b376a0726072a05172a063708650a120a072607272a06372a0723270))).map Grid.toRows)
private def box30328_0_gram50_run0 : Option (Grid 12) := box30328_0_gram50_run0Rows.map Grid.ofRows
private theorem box30328_0_gram50_run0_eq : (box30328_0_gram49_left.bind (run row30328Orientation.signs 32 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210b073a372a0726072b052a05172a0a120b210b376b073a072a05172a063703270a12063b8b376a0726072a05172a063708650a120a072607272a06372a0723270)) = box30328_0_gram50_run0 := by decide +kernel

private def box30328_0_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram50_run0.bind (run row30328Orientation.signs 32 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210))).map Grid.toRows)
private def box30328_0_gram50_run32 : Option (Grid 12) := box30328_0_gram50_run32Rows.map Grid.ofRows
private theorem box30328_0_gram50_run32_eq : (box30328_0_gram50_run0.bind (run row30328Orientation.signs 32 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210)) = box30328_0_gram50_run32 := by decide +kernel

private def box30328_0_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram50_run32.bind (run row30328Orientation.signs 24 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50))).map Grid.toRows)
private def box30328_0_gram50_run64 : Option (Grid 12) := box30328_0_gram50_run64Rows.map Grid.ofRows
private theorem box30328_0_gram50_run64_eq : (box30328_0_gram50_run32.bind (run row30328Orientation.signs 24 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50)) = box30328_0_gram50_run64 := by decide +kernel

private theorem box30328_0_gram50_run : box30328_0_gram49_left.bind (run row30328Orientation.signs 88 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210b073a372a0726072b052a05172a0a120b210b376b073a072a05172a063703270a12063b8b376a0726072a05172a063708650a120a072607272a06372a0723270) = box30328_0_gram50_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210b073a372a0726072b052a05172a0a120b210b376b073a072a05172a063703270a12063b8b376a0726072a05172a063708650a120a072607272a06372a0723270 box30328_0_gram50_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210 box30328_0_gram50_run32_eq (box30328_0_gram50_run64_eq))

def box30328_0_gram50 : Tree 12 := .close 88 0x65836372763265b072605320321063b860b853b731b780b671a5b0738653805363726072605265b0a1b0b3a072a0ba50713053203120321063b853b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a032a08650a120b210b073a372a0726072b052a05172a0a120b210b376b073a072a05172a063703270a12063b8b376a0726072a05172a063708650a120a072607272a06372a0723270
private theorem box30328_0_gram50_checked : box30328_0_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram50_run (by decide +kernel)

private def box30328_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram49_right.bind (run row30328Orientation.signs 32 0x7063607263707260762063b860736072b3a072a0865063b8b073a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_0_gram51_run0 : Option (Grid 12) := box30328_0_gram51_run0Rows.map Grid.ofRows
private theorem box30328_0_gram51_run0_eq : (box30328_0_gram49_right.bind (run row30328Orientation.signs 32 0x7063607263707260762063b860736072b3a072a0865063b8b073a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_0_gram51_run0 := by decide +kernel

private def box30328_0_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram51_run0.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_0_gram51_run32 : Option (Grid 12) := box30328_0_gram51_run32Rows.map Grid.ofRows
private theorem box30328_0_gram51_run32_eq : (box30328_0_gram51_run0.bind (run row30328Orientation.signs 1 0x7063)) = box30328_0_gram51_run32 := by decide +kernel

private theorem box30328_0_gram51_run : box30328_0_gram49_right.bind (run row30328Orientation.signs 33 0x7063607263707260762063b860736072b3a072a0865063b8b073a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_0_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7063607263707260762063b860736072b3a072a0865063b8b073a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_0_gram51_run0_eq (box30328_0_gram51_run32_eq)

def box30328_0_gram51 : Tree 12 := .close 33 0x7063607263707260762063b860736072b3a072a0865063b8b073a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_0_gram51_checked : box30328_0_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram51_run (by decide +kernel)

def box30328_0_gram49 : Tree 12 := .split 2 0xb0522150 0 7 (132586579960203) box30328_0_gram50 box30328_0_gram51
private theorem box30328_0_gram49_checked : box30328_0_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram49_run box30328_0_gram49_left_eq box30328_0_gram49_right_eq box30328_0_gram50_checked box30328_0_gram51_checked

private def box30328_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram48_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_0_gram52_run0 : Option (Grid 12) := box30328_0_gram52_run0Rows.map Grid.ofRows
private theorem box30328_0_gram52_run0_eq : (box30328_0_gram48_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_0_gram52_run0 := by decide +kernel

private theorem box30328_0_gram52_run : box30328_0_gram48_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_0_gram52_run0 :=
  box30328_0_gram52_run0_eq

private def box30328_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram52_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram52_left : Option (Grid 12) := box30328_0_gram52_leftRows.map Grid.ofRows
private theorem box30328_0_gram52_left_eq : splitChild? row30328Orientation.signs box30328_0_gram52_run0 0 0 0 7 (132586579960203) false = box30328_0_gram52_left := by decide +kernel

private def box30328_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram52_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram52_right : Option (Grid 12) := box30328_0_gram52_rightRows.map Grid.ofRows
private theorem box30328_0_gram52_right_eq : splitChild? row30328Orientation.signs box30328_0_gram52_run0 0 0 0 7 (132586579960203) true = box30328_0_gram52_right := by decide +kernel

private def box30328_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram52_left.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a0a120b376a072a05172a063703270a120a0726072a05172a0a1206372a07232707120))).map Grid.toRows)
private def box30328_0_gram53_run0 : Option (Grid 12) := box30328_0_gram53_run0Rows.map Grid.ofRows
private theorem box30328_0_gram53_run0_eq : (box30328_0_gram52_left.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a0a120b376a072a05172a063703270a120a0726072a05172a0a1206372a07232707120)) = box30328_0_gram53_run0 := by decide +kernel

private def box30328_0_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram53_run0.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572))).map Grid.toRows)
private def box30328_0_gram53_run32 : Option (Grid 12) := box30328_0_gram53_run32Rows.map Grid.ofRows
private theorem box30328_0_gram53_run32_eq : (box30328_0_gram53_run0.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572)) = box30328_0_gram53_run32 := by decide +kernel

private def box30328_0_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram53_run32.bind (run row30328Orientation.signs 7 0x2065658360738563637260527632))).map Grid.toRows)
private def box30328_0_gram53_run64 : Option (Grid 12) := box30328_0_gram53_run64Rows.map Grid.ofRows
private theorem box30328_0_gram53_run64_eq : (box30328_0_gram53_run32.bind (run row30328Orientation.signs 7 0x2065658360738563637260527632)) = box30328_0_gram53_run64 := by decide +kernel

private theorem box30328_0_gram53_run : box30328_0_gram52_left.bind (run row30328Orientation.signs 71 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a0a120b376a072a05172a063703270a120a0726072a05172a0a1206372a07232707120) = box30328_0_gram53_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a0a120b376a072a05172a063703270a120a0726072a05172a0a1206372a07232707120 box30328_0_gram53_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572 box30328_0_gram53_run32_eq (box30328_0_gram53_run64_eq))

def box30328_0_gram53 : Tree 12 := .close 71 0x206565836073856363726052763265325320321063b853b772b531a565838653a372637265b072a05320a120b310b210321063b853b731b771a5b073a0726072a051b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a0a120b376a072a05172a063703270a120a0726072a05172a0a1206372a07232707120
private theorem box30328_0_gram53_checked : box30328_0_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram53_run (by decide +kernel)

private def box30328_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram52_right.bind (run row30328Orientation.signs 32 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b671a5b0736073b052b3a08650a120b21063b8b0736572a372a0726072b052b3a072a086507120b210b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_0_gram54_run0 : Option (Grid 12) := box30328_0_gram54_run0Rows.map Grid.ofRows
private theorem box30328_0_gram54_run0_eq : (box30328_0_gram52_right.bind (run row30328Orientation.signs 32 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b671a5b0736073b052b3a08650a120b21063b8b0736572a372a0726072b052b3a072a086507120b210b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_0_gram54_run0 := by decide +kernel

private def box30328_0_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram54_run0.bind (run row30328Orientation.signs 22 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b6))).map Grid.toRows)
private def box30328_0_gram54_run32 : Option (Grid 12) := box30328_0_gram54_run32Rows.map Grid.ofRows
private theorem box30328_0_gram54_run32_eq : (box30328_0_gram54_run0.bind (run row30328Orientation.signs 22 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b6)) = box30328_0_gram54_run32 := by decide +kernel

private theorem box30328_0_gram54_run : box30328_0_gram52_right.bind (run row30328Orientation.signs 54 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b671a5b0736073b052b3a08650a120b21063b8b0736572a372a0726072b052b3a072a086507120b210b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_0_gram54_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b671a5b0736073b052b3a08650a120b21063b8b0736572a372a0726072b052b3a072a086507120b210b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_0_gram54_run0_eq (box30328_0_gram54_run32_eq)

def box30328_0_gram54 : Tree 12 := .close 54 0xb08680656583b073807360737063865363726072763287b0b3a07260762065205320321063b853b731b780b671a5b0736073b052b3a08650a120b21063b8b0736572a372a0726072b052b3a072a086507120b210b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_0_gram54_checked : box30328_0_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram54_run (by decide +kernel)

def box30328_0_gram52 : Tree 12 := .split 2 0xb0522150 0 7 (132586579960203) box30328_0_gram53 box30328_0_gram54
private theorem box30328_0_gram52_checked : box30328_0_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram52_run box30328_0_gram52_left_eq box30328_0_gram52_right_eq box30328_0_gram53_checked box30328_0_gram54_checked

def box30328_0_gram48 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (84995899205686) box30328_0_gram49 box30328_0_gram52
private theorem box30328_0_gram48_checked : box30328_0_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram48_run box30328_0_gram48_left_eq box30328_0_gram48_right_eq box30328_0_gram49_checked box30328_0_gram52_checked

private def box30328_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_0_gram55_run0 : Option (Grid 12) := box30328_0_gram55_run0Rows.map Grid.ofRows
private theorem box30328_0_gram55_run0_eq : (box30328_0_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_0_gram55_run0 := by decide +kernel

private theorem box30328_0_gram55_run : box30328_0_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_0_gram55_run0 :=
  box30328_0_gram55_run0_eq

private def box30328_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram55_run0 0 0 0 5 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram55_left : Option (Grid 12) := box30328_0_gram55_leftRows.map Grid.ofRows
private theorem box30328_0_gram55_left_eq : splitChild? row30328Orientation.signs box30328_0_gram55_run0 0 0 0 5 (84995899205686) false = box30328_0_gram55_left := by decide +kernel

private def box30328_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram55_run0 0 0 0 5 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram55_right : Option (Grid 12) := box30328_0_gram55_rightRows.map Grid.ofRows
private theorem box30328_0_gram55_right_eq : splitChild? row30328Orientation.signs box30328_0_gram55_run0 0 0 0 5 (84995899205686) true = box30328_0_gram55_right := by decide +kernel

private def box30328_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram55_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_0_gram56_run0 : Option (Grid 12) := box30328_0_gram56_run0Rows.map Grid.ofRows
private theorem box30328_0_gram56_run0_eq : (box30328_0_gram55_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_0_gram56_run0 := by decide +kernel

private theorem box30328_0_gram56_run : box30328_0_gram55_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_0_gram56_run0 :=
  box30328_0_gram56_run0_eq

private def box30328_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram56_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram56_left : Option (Grid 12) := box30328_0_gram56_leftRows.map Grid.ofRows
private theorem box30328_0_gram56_left_eq : splitChild? row30328Orientation.signs box30328_0_gram56_run0 0 0 0 7 (132586579960203) false = box30328_0_gram56_left := by decide +kernel

private def box30328_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram56_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram56_right : Option (Grid 12) := box30328_0_gram56_rightRows.map Grid.ofRows
private theorem box30328_0_gram56_right_eq : splitChild? row30328Orientation.signs box30328_0_gram56_run0 0 0 0 7 (132586579960203) true = box30328_0_gram56_right := by decide +kernel

private def box30328_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram56_left.bind (run row30328Orientation.signs 32 0x5320321031b753a7b3a571a5a372725132705320712031207210a1b753a771a5a37272a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0))).map Grid.toRows)
private def box30328_0_gram57_run0 : Option (Grid 12) := box30328_0_gram57_run0Rows.map Grid.ofRows
private theorem box30328_0_gram57_run0_eq : (box30328_0_gram56_left.bind (run row30328Orientation.signs 32 0x5320321031b753a7b3a571a5a372725132705320712031207210a1b753a771a5a37272a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0)) = box30328_0_gram57_run0 := by decide +kernel

private def box30328_0_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram57_run0.bind (run row30328Orientation.signs 1 0x5320))).map Grid.toRows)
private def box30328_0_gram57_run32 : Option (Grid 12) := box30328_0_gram57_run32Rows.map Grid.ofRows
private theorem box30328_0_gram57_run32_eq : (box30328_0_gram57_run0.bind (run row30328Orientation.signs 1 0x5320)) = box30328_0_gram57_run32 := by decide +kernel

private theorem box30328_0_gram57_run : box30328_0_gram56_left.bind (run row30328Orientation.signs 33 0x5320321031b753a7b3a571a5a372725132705320712031207210a1b753a771a5a37272a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0) = box30328_0_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x5320321031b753a7b3a571a5a372725132705320712031207210a1b753a771a5a37272a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0 box30328_0_gram57_run0_eq (box30328_0_gram57_run32_eq)

def box30328_0_gram57 : Tree 12 := .close 33 0x5320321031b753a7b3a571a5a372725132705320712031207210a1b753a771a5a37272a032707120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0
private theorem box30328_0_gram57_checked : box30328_0_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram57_run (by decide +kernel)

private def box30328_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram56_right.bind (run row30328Orientation.signs 24 0x7053537075305320321053b731b7b3a571a5a37272a053203120a1b753a7a372a07272a032707120a07272a0a0737230))).map Grid.toRows)
private def box30328_0_gram58_run0 : Option (Grid 12) := box30328_0_gram58_run0Rows.map Grid.ofRows
private theorem box30328_0_gram58_run0_eq : (box30328_0_gram56_right.bind (run row30328Orientation.signs 24 0x7053537075305320321053b731b7b3a571a5a37272a053203120a1b753a7a372a07272a032707120a07272a0a0737230)) = box30328_0_gram58_run0 := by decide +kernel

private theorem box30328_0_gram58_run : box30328_0_gram56_right.bind (run row30328Orientation.signs 24 0x7053537075305320321053b731b7b3a571a5a37272a053203120a1b753a7a372a07272a032707120a07272a0a0737230) = box30328_0_gram58_run0 :=
  box30328_0_gram58_run0_eq

def box30328_0_gram58 : Tree 12 := .close 24 0x7053537075305320321053b731b7b3a571a5a37272a053203120a1b753a7a372a07272a032707120a07272a0a0737230
private theorem box30328_0_gram58_checked : box30328_0_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram58_run (by decide +kernel)

def box30328_0_gram56 : Tree 12 := .split 2 0xa0b52150 0 7 (132586579960203) box30328_0_gram57 box30328_0_gram58
private theorem box30328_0_gram56_checked : box30328_0_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram56_run box30328_0_gram56_left_eq box30328_0_gram56_right_eq box30328_0_gram57_checked box30328_0_gram58_checked

private def box30328_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram55_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_0_gram59_run0 : Option (Grid 12) := box30328_0_gram59_run0Rows.map Grid.ofRows
private theorem box30328_0_gram59_run0_eq : (box30328_0_gram55_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_0_gram59_run0 := by decide +kernel

private theorem box30328_0_gram59_run : box30328_0_gram55_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_0_gram59_run0 :=
  box30328_0_gram59_run0_eq

private def box30328_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram59_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram59_left : Option (Grid 12) := box30328_0_gram59_leftRows.map Grid.ofRows
private theorem box30328_0_gram59_left_eq : splitChild? row30328Orientation.signs box30328_0_gram59_run0 0 0 0 7 (132586579960203) false = box30328_0_gram59_left := by decide +kernel

private def box30328_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram59_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram59_right : Option (Grid 12) := box30328_0_gram59_rightRows.map Grid.ofRows
private theorem box30328_0_gram59_right_eq : splitChild? row30328Orientation.signs box30328_0_gram59_run0 0 0 0 7 (132586579960203) true = box30328_0_gram59_right := by decide +kernel

private def box30328_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram59_left.bind (run row30328Orientation.signs 25 0x705353705320321053b731b7b3a55320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_0_gram60_run0 : Option (Grid 12) := box30328_0_gram60_run0Rows.map Grid.ofRows
private theorem box30328_0_gram60_run0_eq : (box30328_0_gram59_left.bind (run row30328Orientation.signs 25 0x705353705320321053b731b7b3a55320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_0_gram60_run0 := by decide +kernel

private theorem box30328_0_gram60_run : box30328_0_gram59_left.bind (run row30328Orientation.signs 25 0x705353705320321053b731b7b3a55320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_0_gram60_run0 :=
  box30328_0_gram60_run0_eq

def box30328_0_gram60 : Tree 12 := .close 25 0x705353705320321053b731b7b3a55320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120
private theorem box30328_0_gram60_checked : box30328_0_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram59_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram60_run (by decide +kernel)

private def box30328_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram59_right.bind (run row30328Orientation.signs 32 0x865363727632653272a05320321063b853b731b7b3a571a5a372637286505320a120321031b753a7b3a571a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b7a07272a0a07272a07120a073a07272507230))).map Grid.toRows)
private def box30328_0_gram61_run0 : Option (Grid 12) := box30328_0_gram61_run0Rows.map Grid.ofRows
private theorem box30328_0_gram61_run0_eq : (box30328_0_gram59_right.bind (run row30328Orientation.signs 32 0x865363727632653272a05320321063b853b731b7b3a571a5a372637286505320a120321031b753a7b3a571a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b7a07272a0a07272a07120a073a07272507230)) = box30328_0_gram61_run0 := by decide +kernel

private def box30328_0_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram61_run0.bind (run row30328Orientation.signs 15 0x865363727632653272a05320321063b853b731b7b3a571a5a37263728650))).map Grid.toRows)
private def box30328_0_gram61_run32 : Option (Grid 12) := box30328_0_gram61_run32Rows.map Grid.ofRows
private theorem box30328_0_gram61_run32_eq : (box30328_0_gram61_run0.bind (run row30328Orientation.signs 15 0x865363727632653272a05320321063b853b731b7b3a571a5a37263728650)) = box30328_0_gram61_run32 := by decide +kernel

private theorem box30328_0_gram61_run : box30328_0_gram59_right.bind (run row30328Orientation.signs 47 0x865363727632653272a05320321063b853b731b7b3a571a5a372637286505320a120321031b753a7b3a571a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b7a07272a0a07272a07120a073a07272507230) = box30328_0_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x865363727632653272a05320321063b853b731b7b3a571a5a372637286505320a120321031b753a7b3a571a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b7a07272a0a07272a07120a073a07272507230 box30328_0_gram61_run0_eq (box30328_0_gram61_run32_eq)

def box30328_0_gram61 : Tree 12 := .close 47 0x865363727632653272a05320321063b853b731b7b3a571a5a372637286505320a120321031b753a7b3a571a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b7a07272a0a07272a07120a073a07272507230
private theorem box30328_0_gram61_checked : box30328_0_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram59_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram61_run (by decide +kernel)

def box30328_0_gram59 : Tree 12 := .split 1 0x2150 0 7 (132586579960203) box30328_0_gram60 box30328_0_gram61
private theorem box30328_0_gram59_checked : box30328_0_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram59_run box30328_0_gram59_left_eq box30328_0_gram59_right_eq box30328_0_gram60_checked box30328_0_gram61_checked

def box30328_0_gram55 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (84995899205686) box30328_0_gram56 box30328_0_gram59
private theorem box30328_0_gram55_checked : box30328_0_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram55_run box30328_0_gram55_left_eq box30328_0_gram55_right_eq box30328_0_gram56_checked box30328_0_gram59_checked

def box30328_0_gram47 : Tree 12 := .split 2 0xb0838073 5 7 (-157600471973857) box30328_0_gram48 box30328_0_gram55
private theorem box30328_0_gram47_checked : box30328_0_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram47_run box30328_0_gram47_left_eq box30328_0_gram47_right_eq box30328_0_gram48_checked box30328_0_gram55_checked

private def box30328_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram46_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_0_gram62_run0 : Option (Grid 12) := box30328_0_gram62_run0Rows.map Grid.ofRows
private theorem box30328_0_gram62_run0_eq : (box30328_0_gram46_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_0_gram62_run0 := by decide +kernel

private theorem box30328_0_gram62_run : box30328_0_gram46_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_0_gram62_run0 :=
  box30328_0_gram62_run0_eq

private def box30328_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram62_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram62_left : Option (Grid 12) := box30328_0_gram62_leftRows.map Grid.ofRows
private theorem box30328_0_gram62_left_eq : splitChild? row30328Orientation.signs box30328_0_gram62_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram62_left := by decide +kernel

private def box30328_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram62_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram62_right : Option (Grid 12) := box30328_0_gram62_rightRows.map Grid.ofRows
private theorem box30328_0_gram62_right_eq : splitChild? row30328Orientation.signs box30328_0_gram62_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram62_right := by decide +kernel

private def box30328_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram62_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5))).map Grid.toRows)
private def box30328_0_gram63_run0 : Option (Grid 12) := box30328_0_gram63_run0Rows.map Grid.ofRows
private theorem box30328_0_gram63_run0_eq : (box30328_0_gram62_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5)) = box30328_0_gram63_run0 := by decide +kernel

private theorem box30328_0_gram63_run : box30328_0_gram62_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5) = box30328_0_gram63_run0 :=
  box30328_0_gram63_run0_eq

def box30328_0_gram63 : Tree 12 := .close 5 0x723032a7a372327072a5
private theorem box30328_0_gram63_checked : box30328_0_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram63_run (by decide +kernel)

private def box30328_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram62_right.bind (run row30328Orientation.signs 11 0xa073a37272a6a67272a6a672327072a6a672a0626072))).map Grid.toRows)
private def box30328_0_gram64_run0 : Option (Grid 12) := box30328_0_gram64_run0Rows.map Grid.ofRows
private theorem box30328_0_gram64_run0_eq : (box30328_0_gram62_right.bind (run row30328Orientation.signs 11 0xa073a37272a6a67272a6a672327072a6a672a0626072)) = box30328_0_gram64_run0 := by decide +kernel

private theorem box30328_0_gram64_run : box30328_0_gram62_right.bind (run row30328Orientation.signs 11 0xa073a37272a6a67272a6a672327072a6a672a0626072) = box30328_0_gram64_run0 :=
  box30328_0_gram64_run0_eq

private def box30328_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_run0 0 0 0 5 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram64_left : Option (Grid 12) := box30328_0_gram64_leftRows.map Grid.ofRows
private theorem box30328_0_gram64_left_eq : splitChild? row30328Orientation.signs box30328_0_gram64_run0 0 0 0 5 (84995899205686) false = box30328_0_gram64_left := by decide +kernel

private def box30328_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_run0 0 0 0 5 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram64_right : Option (Grid 12) := box30328_0_gram64_rightRows.map Grid.ofRows
private theorem box30328_0_gram64_right_eq : splitChild? row30328Orientation.signs box30328_0_gram64_run0 0 0 0 5 (84995899205686) true = box30328_0_gram64_right := by decide +kernel

private theorem box30328_0_gram65_run : box30328_0_gram64_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram64_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram64_left

private def box30328_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_left 0 0 0 7 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram65_left : Option (Grid 12) := box30328_0_gram65_leftRows.map Grid.ofRows
private theorem box30328_0_gram65_left_eq : splitChild? row30328Orientation.signs box30328_0_gram64_left 0 0 0 7 (180177260714721) false = box30328_0_gram65_left := by decide +kernel

private def box30328_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_left 0 0 0 7 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram65_right : Option (Grid 12) := box30328_0_gram65_rightRows.map Grid.ofRows
private theorem box30328_0_gram65_right_eq : splitChild? row30328Orientation.signs box30328_0_gram64_left 0 0 0 7 (180177260714721) true = box30328_0_gram65_right := by decide +kernel

private def box30328_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram65_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_0_gram66_run0 : Option (Grid 12) := box30328_0_gram66_run0Rows.map Grid.ofRows
private theorem box30328_0_gram66_run0_eq : (box30328_0_gram65_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_0_gram66_run0 := by decide +kernel

private theorem box30328_0_gram66_run : box30328_0_gram65_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_0_gram66_run0 :=
  box30328_0_gram66_run0_eq

def box30328_0_gram66 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_0_gram66_checked : box30328_0_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram66_run (by decide +kernel)

private def box30328_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram65_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_0_gram67_run0 : Option (Grid 12) := box30328_0_gram67_run0Rows.map Grid.ofRows
private theorem box30328_0_gram67_run0_eq : (box30328_0_gram65_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_0_gram67_run0 := by decide +kernel

private theorem box30328_0_gram67_run : box30328_0_gram65_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_0_gram67_run0 :=
  box30328_0_gram67_run0_eq

def box30328_0_gram67 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_0_gram67_checked : box30328_0_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram67_run (by decide +kernel)

def box30328_0_gram65 : Tree 12 := .split 0 0x0 0 7 (180177260714721) box30328_0_gram66 box30328_0_gram67
private theorem box30328_0_gram65_checked : box30328_0_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram64_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram65_run box30328_0_gram65_left_eq box30328_0_gram65_right_eq box30328_0_gram66_checked box30328_0_gram67_checked

private theorem box30328_0_gram68_run : box30328_0_gram64_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram64_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram64_right

private def box30328_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_right 0 0 0 7 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram68_left : Option (Grid 12) := box30328_0_gram68_leftRows.map Grid.ofRows
private theorem box30328_0_gram68_left_eq : splitChild? row30328Orientation.signs box30328_0_gram64_right 0 0 0 7 (180177260714721) false = box30328_0_gram68_left := by decide +kernel

private def box30328_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram64_right 0 0 0 7 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram68_right : Option (Grid 12) := box30328_0_gram68_rightRows.map Grid.ofRows
private theorem box30328_0_gram68_right_eq : splitChild? row30328Orientation.signs box30328_0_gram64_right 0 0 0 7 (180177260714721) true = box30328_0_gram68_right := by decide +kernel

private def box30328_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram68_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_0_gram69_run0 : Option (Grid 12) := box30328_0_gram69_run0Rows.map Grid.ofRows
private theorem box30328_0_gram69_run0_eq : (box30328_0_gram68_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_0_gram69_run0 := by decide +kernel

private theorem box30328_0_gram69_run : box30328_0_gram68_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_0_gram69_run0 :=
  box30328_0_gram69_run0_eq

def box30328_0_gram69 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_0_gram69_checked : box30328_0_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram69_run (by decide +kernel)

private def box30328_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram68_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_0_gram70_run0 : Option (Grid 12) := box30328_0_gram70_run0Rows.map Grid.ofRows
private theorem box30328_0_gram70_run0_eq : (box30328_0_gram68_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_0_gram70_run0 := by decide +kernel

private theorem box30328_0_gram70_run : box30328_0_gram68_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_0_gram70_run0 :=
  box30328_0_gram70_run0_eq

def box30328_0_gram70 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_0_gram70_checked : box30328_0_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram70_run (by decide +kernel)

def box30328_0_gram68 : Tree 12 := .split 0 0x0 0 7 (180177260714721) box30328_0_gram69 box30328_0_gram70
private theorem box30328_0_gram68_checked : box30328_0_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram64_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram68_run box30328_0_gram68_left_eq box30328_0_gram68_right_eq box30328_0_gram69_checked box30328_0_gram70_checked

def box30328_0_gram64 : Tree 12 := .split 11 0xa073a37272a6a67272a6a672327072a6a672a0626072 0 5 (84995899205686) box30328_0_gram65 box30328_0_gram68
private theorem box30328_0_gram64_checked : box30328_0_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram64_run box30328_0_gram64_left_eq box30328_0_gram64_right_eq box30328_0_gram65_checked box30328_0_gram68_checked

def box30328_0_gram62 : Tree 12 := .split 1 0x7230 5 7 (-157600471973857) box30328_0_gram63 box30328_0_gram64
private theorem box30328_0_gram62_checked : box30328_0_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram62_run box30328_0_gram62_left_eq box30328_0_gram62_right_eq box30328_0_gram63_checked box30328_0_gram64_checked

def box30328_0_gram46 : Tree 12 := .split 0 0x0 0 7 (156381920337462) box30328_0_gram47 box30328_0_gram62
private theorem box30328_0_gram46_checked : box30328_0_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram46_run box30328_0_gram46_left_eq box30328_0_gram46_right_eq box30328_0_gram47_checked box30328_0_gram62_checked

def box30328_0_gram32 : Tree 12 := .split 1 0x72a5 0 5 (61200558828427) box30328_0_gram33 box30328_0_gram46
private theorem box30328_0_gram32_checked : box30328_0_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram32_run box30328_0_gram32_left_eq box30328_0_gram32_right_eq box30328_0_gram33_checked box30328_0_gram46_checked

private def box30328_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram31_right.bind (run row30328Orientation.signs 11 0x53a7b2a68073a8b7a6b765b7a3b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_0_gram71_run0 : Option (Grid 12) := box30328_0_gram71_run0Rows.map Grid.ofRows
private theorem box30328_0_gram71_run0_eq : (box30328_0_gram31_right.bind (run row30328Orientation.signs 11 0x53a7b2a68073a8b7a6b765b7a3b765a7b3a787b5ba75)) = box30328_0_gram71_run0 := by decide +kernel

private theorem box30328_0_gram71_run : box30328_0_gram31_right.bind (run row30328Orientation.signs 11 0x53a7b2a68073a8b7a6b765b7a3b765a7b3a787b5ba75) = box30328_0_gram71_run0 :=
  box30328_0_gram71_run0_eq

private def box30328_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram71_run0 0 0 0 5 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram71_left : Option (Grid 12) := box30328_0_gram71_leftRows.map Grid.ofRows
private theorem box30328_0_gram71_left_eq : splitChild? row30328Orientation.signs box30328_0_gram71_run0 0 0 0 5 (61200558828427) false = box30328_0_gram71_left := by decide +kernel

private def box30328_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram71_run0 0 0 0 5 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram71_right : Option (Grid 12) := box30328_0_gram71_rightRows.map Grid.ofRows
private theorem box30328_0_gram71_right_eq : splitChild? row30328Orientation.signs box30328_0_gram71_run0 0 0 0 5 (61200558828427) true = box30328_0_gram71_right := by decide +kernel

private def box30328_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram71_left.bind (run row30328Orientation.signs 20 0x5320321053b7b3a7ba757583318087508150a320532031203210a0b5a085b0838073502187502150))).map Grid.toRows)
private def box30328_0_gram72_run0 : Option (Grid 12) := box30328_0_gram72_run0Rows.map Grid.ofRows
private theorem box30328_0_gram72_run0_eq : (box30328_0_gram71_left.bind (run row30328Orientation.signs 20 0x5320321053b7b3a7ba757583318087508150a320532031203210a0b5a085b0838073502187502150)) = box30328_0_gram72_run0 := by decide +kernel

private theorem box30328_0_gram72_run : box30328_0_gram71_left.bind (run row30328Orientation.signs 20 0x5320321053b7b3a7ba757583318087508150a320532031203210a0b5a085b0838073502187502150) = box30328_0_gram72_run0 :=
  box30328_0_gram72_run0_eq

def box30328_0_gram72 : Tree 12 := .close 20 0x5320321053b7b3a7ba757583318087508150a320532031203210a0b5a085b0838073502187502150
private theorem box30328_0_gram72_checked : box30328_0_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram72_run (by decide +kernel)

private def box30328_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram71_right.bind (run row30328Orientation.signs 5 0x8650a062b05260522150))).map Grid.toRows)
private def box30328_0_gram73_run0 : Option (Grid 12) := box30328_0_gram73_run0Rows.map Grid.ofRows
private theorem box30328_0_gram73_run0_eq : (box30328_0_gram71_right.bind (run row30328Orientation.signs 5 0x8650a062b05260522150)) = box30328_0_gram73_run0 := by decide +kernel

private theorem box30328_0_gram73_run : box30328_0_gram71_right.bind (run row30328Orientation.signs 5 0x8650a062b05260522150) = box30328_0_gram73_run0 :=
  box30328_0_gram73_run0_eq

private def box30328_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram73_run0 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram73_left : Option (Grid 12) := box30328_0_gram73_leftRows.map Grid.ofRows
private theorem box30328_0_gram73_left_eq : splitChild? row30328Orientation.signs box30328_0_gram73_run0 0 0 0 7 (156381920337462) false = box30328_0_gram73_left := by decide +kernel

private def box30328_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram73_run0 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram73_right : Option (Grid 12) := box30328_0_gram73_rightRows.map Grid.ofRows
private theorem box30328_0_gram73_right_eq : splitChild? row30328Orientation.signs box30328_0_gram73_run0 0 0 0 7 (156381920337462) true = box30328_0_gram73_right := by decide +kernel

private def box30328_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram73_left.bind (run row30328Orientation.signs 14 0x80b66075b0526052758065808650b21060b8b0a7a085a87580738750))).map Grid.toRows)
private def box30328_0_gram74_run0 : Option (Grid 12) := box30328_0_gram74_run0Rows.map Grid.ofRows
private theorem box30328_0_gram74_run0_eq : (box30328_0_gram73_left.bind (run row30328Orientation.signs 14 0x80b66075b0526052758065808650b21060b8b0a7a085a87580738750)) = box30328_0_gram74_run0 := by decide +kernel

private theorem box30328_0_gram74_run : box30328_0_gram73_left.bind (run row30328Orientation.signs 14 0x80b66075b0526052758065808650b21060b8b0a7a085a87580738750) = box30328_0_gram74_run0 :=
  box30328_0_gram74_run0_eq

def box30328_0_gram74 : Tree 12 := .close 14 0x80b66075b0526052758065808650b21060b8b0a7a085a87580738750
private theorem box30328_0_gram74_checked : box30328_0_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram74_run (by decide +kernel)

private def box30328_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram73_right.bind (run row30328Orientation.signs 8 0x80733270873072a68073873080737230))).map Grid.toRows)
private def box30328_0_gram75_run0 : Option (Grid 12) := box30328_0_gram75_run0Rows.map Grid.ofRows
private theorem box30328_0_gram75_run0_eq : (box30328_0_gram73_right.bind (run row30328Orientation.signs 8 0x80733270873072a68073873080737230)) = box30328_0_gram75_run0 := by decide +kernel

private theorem box30328_0_gram75_run : box30328_0_gram73_right.bind (run row30328Orientation.signs 8 0x80733270873072a68073873080737230) = box30328_0_gram75_run0 :=
  box30328_0_gram75_run0_eq

private def box30328_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram75_run0 0 0 5 7 (-68524970229673) false).map Grid.toRows)
private def box30328_0_gram75_left : Option (Grid 12) := box30328_0_gram75_leftRows.map Grid.ofRows
private theorem box30328_0_gram75_left_eq : splitChild? row30328Orientation.signs box30328_0_gram75_run0 0 0 5 7 (-68524970229673) false = box30328_0_gram75_left := by decide +kernel

private def box30328_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram75_run0 0 0 5 7 (-68524970229673) true).map Grid.toRows)
private def box30328_0_gram75_right : Option (Grid 12) := box30328_0_gram75_rightRows.map Grid.ofRows
private theorem box30328_0_gram75_right_eq : splitChild? row30328Orientation.signs box30328_0_gram75_run0 0 0 5 7 (-68524970229673) true = box30328_0_gram75_right := by decide +kernel

private def box30328_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram75_left.bind (run row30328Orientation.signs 32 0xa270723032a7a273a073a3203210a0733180a3203210a0738073318081508730a3203210807331808150873072a6a6b5a0738073873065b7a3b787b5ba7580738730))).map Grid.toRows)
private def box30328_0_gram76_run0 : Option (Grid 12) := box30328_0_gram76_run0Rows.map Grid.ofRows
private theorem box30328_0_gram76_run0_eq : (box30328_0_gram75_left.bind (run row30328Orientation.signs 32 0xa270723032a7a273a073a3203210a0733180a3203210a0738073318081508730a3203210807331808150873072a6a6b5a0738073873065b7a3b787b5ba7580738730)) = box30328_0_gram76_run0 := by decide +kernel

private def box30328_0_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram76_run0.bind (run row30328Orientation.signs 1 0xa270))).map Grid.toRows)
private def box30328_0_gram76_run32 : Option (Grid 12) := box30328_0_gram76_run32Rows.map Grid.ofRows
private theorem box30328_0_gram76_run32_eq : (box30328_0_gram76_run0.bind (run row30328Orientation.signs 1 0xa270)) = box30328_0_gram76_run32 := by decide +kernel

private theorem box30328_0_gram76_run : box30328_0_gram75_left.bind (run row30328Orientation.signs 33 0xa270723032a7a273a073a3203210a0733180a3203210a0738073318081508730a3203210807331808150873072a6a6b5a0738073873065b7a3b787b5ba7580738730) = box30328_0_gram76_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa270723032a7a273a073a3203210a0733180a3203210a0738073318081508730a3203210807331808150873072a6a6b5a0738073873065b7a3b787b5ba7580738730 box30328_0_gram76_run0_eq (box30328_0_gram76_run32_eq)

def box30328_0_gram76 : Tree 12 := .close 33 0xa270723032a7a273a073a3203210a0733180a3203210a0738073318081508730a3203210807331808150873072a6a6b5a0738073873065b7a3b787b5ba7580738730
private theorem box30328_0_gram76_checked : box30328_0_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram76_run (by decide +kernel)

private def box30328_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram75_right.bind (run row30328Orientation.signs 5 0xb0a6ba75758387505320))).map Grid.toRows)
private def box30328_0_gram77_run0 : Option (Grid 12) := box30328_0_gram77_run0Rows.map Grid.ofRows
private theorem box30328_0_gram77_run0_eq : (box30328_0_gram75_right.bind (run row30328Orientation.signs 5 0xb0a6ba75758387505320)) = box30328_0_gram77_run0 := by decide +kernel

private theorem box30328_0_gram77_run : box30328_0_gram75_right.bind (run row30328Orientation.signs 5 0xb0a6ba75758387505320) = box30328_0_gram77_run0 :=
  box30328_0_gram77_run0_eq

def box30328_0_gram77 : Tree 12 := .close 5 0xb0a6ba75758387505320
private theorem box30328_0_gram77_checked : box30328_0_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram77_run (by decide +kernel)

def box30328_0_gram75 : Tree 12 := .split 8 0x80733270873072a68073873080737230 5 7 (-68524970229673) box30328_0_gram76 box30328_0_gram77
private theorem box30328_0_gram75_checked : box30328_0_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram75_run box30328_0_gram75_left_eq box30328_0_gram75_right_eq box30328_0_gram76_checked box30328_0_gram77_checked

def box30328_0_gram73 : Tree 12 := .split 5 0x8650a062b05260522150 0 7 (156381920337462) box30328_0_gram74 box30328_0_gram75
private theorem box30328_0_gram73_checked : box30328_0_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram73_run box30328_0_gram73_left_eq box30328_0_gram73_right_eq box30328_0_gram74_checked box30328_0_gram75_checked

def box30328_0_gram71 : Tree 12 := .split 11 0x53a7b2a68073a8b7a6b765b7a3b765a7b3a787b5ba75 0 5 (61200558828427) box30328_0_gram72 box30328_0_gram73
private theorem box30328_0_gram71_checked : box30328_0_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram71_run box30328_0_gram71_left_eq box30328_0_gram71_right_eq box30328_0_gram72_checked box30328_0_gram73_checked

def box30328_0_gram31 : Tree 12 := .split 2 0xa0737230 5 7 (-111228342855733) box30328_0_gram32 box30328_0_gram71
theorem box30328_0_gram31_checked : box30328_0_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram31_run box30328_0_gram31_left_eq box30328_0_gram31_right_eq box30328_0_gram32_checked box30328_0_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
