module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1095_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram1096_run0 : Option (Grid 11) := box17503_5_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1096_run0_eq : (box17503_5_gram1095_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram1096_run0 := by decide +kernel

private theorem box17503_5_gram1096_run : box17503_5_gram1095_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram1096_run0 :=
  box17503_5_gram1096_run0_eq

private def box17503_5_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1096_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram1096_left : Option (Grid 11) := box17503_5_gram1096_leftRows.map Grid.ofRows
private theorem box17503_5_gram1096_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1096_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram1096_left := by decide +kernel

private def box17503_5_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1096_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram1096_right : Option (Grid 11) := box17503_5_gram1096_rightRows.map Grid.ofRows
private theorem box17503_5_gram1096_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1096_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram1096_right := by decide +kernel

private def box17503_5_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1096_left.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_5_gram1097_run0 : Option (Grid 11) := box17503_5_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1097_run0_eq : (box17503_5_gram1096_left.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_5_gram1097_run0 := by decide +kernel

private theorem box17503_5_gram1097_run : box17503_5_gram1096_left.bind (run row17503Orientation.signs 1 0x53a8) = box17503_5_gram1097_run0 :=
  box17503_5_gram1097_run0_eq

private def box17503_5_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1097_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1097_left : Option (Grid 11) := box17503_5_gram1097_leftRows.map Grid.ofRows
private theorem box17503_5_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1097_run0 0 0 1 8 (172069478299726) false = box17503_5_gram1097_left := by decide +kernel

private def box17503_5_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1097_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1097_right : Option (Grid 11) := box17503_5_gram1097_rightRows.map Grid.ofRows
private theorem box17503_5_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1097_run0 0 0 1 8 (172069478299726) true = box17503_5_gram1097_right := by decide +kernel

private def box17503_5_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1097_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram1098_run0 : Option (Grid 11) := box17503_5_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1098_run0_eq : (box17503_5_gram1097_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram1098_run0 := by decide +kernel

private theorem box17503_5_gram1098_run : box17503_5_gram1097_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram1098_run0 :=
  box17503_5_gram1098_run0_eq

private def box17503_5_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1098_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1098_left : Option (Grid 11) := box17503_5_gram1098_leftRows.map Grid.ofRows
private theorem box17503_5_gram1098_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1098_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1098_left := by decide +kernel

private def box17503_5_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1098_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1098_right : Option (Grid 11) := box17503_5_gram1098_rightRows.map Grid.ofRows
private theorem box17503_5_gram1098_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1098_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1098_right := by decide +kernel

private def box17503_5_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1098_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a484a1))).map Grid.toRows)
private def box17503_5_gram1099_run0 : Option (Grid 11) := box17503_5_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1099_run0_eq : (box17503_5_gram1098_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a484a1)) = box17503_5_gram1099_run0 := by decide +kernel

private theorem box17503_5_gram1099_run : box17503_5_gram1098_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a484a1) = box17503_5_gram1099_run0 :=
  box17503_5_gram1099_run0_eq

private def box17503_5_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1099_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1099_left : Option (Grid 11) := box17503_5_gram1099_leftRows.map Grid.ofRows
private theorem box17503_5_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1099_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1099_left := by decide +kernel

private def box17503_5_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1099_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1099_right : Option (Grid 11) := box17503_5_gram1099_rightRows.map Grid.ofRows
private theorem box17503_5_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1099_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1099_right := by decide +kernel

private def box17503_5_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1099_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram1100_run0 : Option (Grid 11) := box17503_5_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1100_run0_eq : (box17503_5_gram1099_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081)) = box17503_5_gram1100_run0 := by decide +kernel

private def box17503_5_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1100_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a9415031))).map Grid.toRows)
private def box17503_5_gram1100_run8 : Option (Grid 11) := box17503_5_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1100_run8_eq : (box17503_5_gram1100_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a9415031)) = box17503_5_gram1100_run8 := by decide +kernel

private def box17503_5_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1100_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a8))).map Grid.toRows)
private def box17503_5_gram1100_run16 : Option (Grid 11) := box17503_5_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1100_run16_eq : (box17503_5_gram1100_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a8)) = box17503_5_gram1100_run16 := by decide +kernel

private def box17503_5_gram1100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1100_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941))).map Grid.toRows)
private def box17503_5_gram1100_run24 : Option (Grid 11) := box17503_5_gram1100_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1100_run24_eq : (box17503_5_gram1100_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a251a941)) = box17503_5_gram1100_run24 := by decide +kernel

private theorem box17503_5_gram1100_run : box17503_5_gram1099_left.bind (run row17503Orientation.signs 32 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081) = box17503_5_gram1100_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081 box17503_5_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a9415031 box17503_5_gram1100_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a8 box17503_5_gram1100_run16_eq (box17503_5_gram1100_run24_eq)))

def box17503_5_gram1100 : Tree 11 := .close 32 0x3190931091a4905292a19381a251a941903195a891a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081
private theorem box17503_5_gram1100_checked : box17503_5_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1099_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1100_run (by decide +kernel)

private def box17503_5_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1099_right.bind (run row17503Orientation.signs 6 0x91a454a1a94153a891a851a8))).map Grid.toRows)
private def box17503_5_gram1101_run0 : Option (Grid 11) := box17503_5_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1101_run0_eq : (box17503_5_gram1099_right.bind (run row17503Orientation.signs 6 0x91a454a1a94153a891a851a8)) = box17503_5_gram1101_run0 := by decide +kernel

private theorem box17503_5_gram1101_run : box17503_5_gram1099_right.bind (run row17503Orientation.signs 6 0x91a454a1a94153a891a851a8) = box17503_5_gram1101_run0 :=
  box17503_5_gram1101_run0_eq

private def box17503_5_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1101_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1101_left : Option (Grid 11) := box17503_5_gram1101_leftRows.map Grid.ofRows
private theorem box17503_5_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1101_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1101_left := by decide +kernel

private def box17503_5_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1101_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1101_right : Option (Grid 11) := box17503_5_gram1101_rightRows.map Grid.ofRows
private theorem box17503_5_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1101_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1101_right := by decide +kernel

private def box17503_5_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1101_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381a251215051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1102_run0 : Option (Grid 11) := box17503_5_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1102_run0_eq : (box17503_5_gram1101_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381a251215051a850a884a1a381a0818031)) = box17503_5_gram1102_run0 := by decide +kernel

private def box17503_5_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1102_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381))).map Grid.toRows)
private def box17503_5_gram1102_run8 : Option (Grid 11) := box17503_5_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1102_run8_eq : (box17503_5_gram1102_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381)) = box17503_5_gram1102_run8 := by decide +kernel

private def box17503_5_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1102_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a285928591a4))).map Grid.toRows)
private def box17503_5_gram1102_run16 : Option (Grid 11) := box17503_5_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1102_run16_eq : (box17503_5_gram1102_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a285928591a4)) = box17503_5_gram1102_run16 := by decide +kernel

private theorem box17503_5_gram1102_run : box17503_5_gram1101_left.bind (run row17503Orientation.signs 23 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381a251215051a850a884a1a381a0818031) = box17503_5_gram1102_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381a251215051a850a884a1a381a0818031 box17503_5_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381 box17503_5_gram1102_run8_eq (box17503_5_gram1102_run16_eq))

def box17503_5_gram1102 : Tree 11 := .close 23 0x321032a921a993a8a285928591a4a94382a093a8a985a943954393814381a251215051a850a884a1a381a0818031
private theorem box17503_5_gram1102_checked : box17503_5_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1101_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1102_run (by decide +kernel)

private def box17503_5_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1101_right.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985954350a1a98193814381a08184318031))).map Grid.toRows)
private def box17503_5_gram1103_run0 : Option (Grid 11) := box17503_5_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1103_run0_eq : (box17503_5_gram1101_right.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985954350a1a98193814381a08184318031)) = box17503_5_gram1103_run0 := by decide +kernel

private def box17503_5_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1103_run0.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985))).map Grid.toRows)
private def box17503_5_gram1103_run8 : Option (Grid 11) := box17503_5_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1103_run8_eq : (box17503_5_gram1103_run0.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985)) = box17503_5_gram1103_run8 := by decide +kernel

private def box17503_5_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1103_run8.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a985))).map Grid.toRows)
private def box17503_5_gram1103_run16 : Option (Grid 11) := box17503_5_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1103_run16_eq : (box17503_5_gram1103_run8.bind (run row17503Orientation.signs 8 0x31909130931091a4905292a193819081a251a941903195a891a8a985)) = box17503_5_gram1103_run16 := by decide +kernel

private def box17503_5_gram1103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1103_run16.bind (run row17503Orientation.signs 6 0x31909130931091a4905292a1))).map Grid.toRows)
private def box17503_5_gram1103_run24 : Option (Grid 11) := box17503_5_gram1103_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1103_run24_eq : (box17503_5_gram1103_run16.bind (run row17503Orientation.signs 6 0x31909130931091a4905292a1)) = box17503_5_gram1103_run24 := by decide +kernel

private theorem box17503_5_gram1103_run : box17503_5_gram1101_right.bind (run row17503Orientation.signs 30 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985954350a1a98193814381a08184318031) = box17503_5_gram1103_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985954350a1a98193814381a08184318031 box17503_5_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985 box17503_5_gram1103_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x31909130931091a4905292a193819081a251a941903195a891a8a985 box17503_5_gram1103_run16_eq (box17503_5_gram1103_run24_eq)))

def box17503_5_gram1103 : Tree 11 := .close 30 0x31909130931091a4905292a193819081a251a941903195a891a8a98591a4a941215095a891a851a850a8a985954350a1a98193814381a08184318031
private theorem box17503_5_gram1103_checked : box17503_5_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1101_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1103_run (by decide +kernel)

def box17503_5_gram1101 : Tree 11 := .split 6 0x91a454a1a94153a891a851a8 1 8 (159705755286427) box17503_5_gram1102 box17503_5_gram1103
private theorem box17503_5_gram1101_checked : box17503_5_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1099_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1101_run box17503_5_gram1101_left_eq box17503_5_gram1101_right_eq box17503_5_gram1102_checked box17503_5_gram1103_checked

def box17503_5_gram1099 : Tree 11 := .split 5 0x51a454a151a851a484a1 8 10 (-81885787159369) box17503_5_gram1100 box17503_5_gram1101
private theorem box17503_5_gram1099_checked : box17503_5_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1098_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1099_run box17503_5_gram1099_left_eq box17503_5_gram1099_right_eq box17503_5_gram1100_checked box17503_5_gram1101_checked

private def box17503_5_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1098_right.bind (run row17503Orientation.signs 8 0x9543504354a19381a94153a8519891a451a454a14381a371a94191a851a851a484a140a1a081))).map Grid.toRows)
private def box17503_5_gram1104_run0 : Option (Grid 11) := box17503_5_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1104_run0_eq : (box17503_5_gram1098_right.bind (run row17503Orientation.signs 8 0x9543504354a19381a94153a8519891a451a454a14381a371a94191a851a851a484a140a1a081)) = box17503_5_gram1104_run0 := by decide +kernel

private def box17503_5_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1104_run0.bind (run row17503Orientation.signs 8 0x9543504354a19381a94153a8519891a451a454a14381))).map Grid.toRows)
private def box17503_5_gram1104_run8 : Option (Grid 11) := box17503_5_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1104_run8_eq : (box17503_5_gram1104_run0.bind (run row17503Orientation.signs 8 0x9543504354a19381a94153a8519891a451a454a14381)) = box17503_5_gram1104_run8 := by decide +kernel

private def box17503_5_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1104_run8.bind (run row17503Orientation.signs 3 0x9543504354a1))).map Grid.toRows)
private def box17503_5_gram1104_run16 : Option (Grid 11) := box17503_5_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1104_run16_eq : (box17503_5_gram1104_run8.bind (run row17503Orientation.signs 3 0x9543504354a1)) = box17503_5_gram1104_run16 := by decide +kernel

private theorem box17503_5_gram1104_run : box17503_5_gram1098_right.bind (run row17503Orientation.signs 19 0x9543504354a19381a94153a8519891a451a454a14381a371a94191a851a851a484a140a1a081) = box17503_5_gram1104_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9543504354a19381a94153a8519891a451a454a14381a371a94191a851a851a484a140a1a081 box17503_5_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9543504354a19381a94153a8519891a451a454a14381 box17503_5_gram1104_run8_eq (box17503_5_gram1104_run16_eq))

private def box17503_5_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1104_run16 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1104_left : Option (Grid 11) := box17503_5_gram1104_leftRows.map Grid.ofRows
private theorem box17503_5_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1104_run16 0 0 8 10 (-81885787159369) false = box17503_5_gram1104_left := by decide +kernel

private def box17503_5_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1104_run16 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1104_right : Option (Grid 11) := box17503_5_gram1104_rightRows.map Grid.ofRows
private theorem box17503_5_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1104_run16 0 0 8 10 (-81885787159369) true = box17503_5_gram1104_right := by decide +kernel

private def box17503_5_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1104_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a8a19891a4a941215091a8a98591a451a495a851a850a8a081))).map Grid.toRows)
private def box17503_5_gram1105_run0 : Option (Grid 11) := box17503_5_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1105_run0_eq : (box17503_5_gram1104_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a8a19891a4a941215091a8a98591a451a495a851a850a8a081)) = box17503_5_gram1105_run0 := by decide +kernel

private def box17503_5_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1105_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a8a19891a4a9412150))).map Grid.toRows)
private def box17503_5_gram1105_run8 : Option (Grid 11) := box17503_5_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1105_run8_eq : (box17503_5_gram1105_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a8a19891a4a9412150)) = box17503_5_gram1105_run8 := by decide +kernel

private def box17503_5_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1105_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_5_gram1105_run16 : Option (Grid 11) := box17503_5_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1105_run16_eq : (box17503_5_gram1105_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_5_gram1105_run16 := by decide +kernel

private theorem box17503_5_gram1105_run : box17503_5_gram1104_left.bind (run row17503Orientation.signs 18 0x905292a1a251903195a893a8a19891a4a941215091a8a98591a451a495a851a850a8a081) = box17503_5_gram1105_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a1a251903195a893a8a19891a4a941215091a8a98591a451a495a851a850a8a081 box17503_5_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a251903195a893a8a19891a4a9412150 box17503_5_gram1105_run8_eq (box17503_5_gram1105_run16_eq))

def box17503_5_gram1105 : Tree 11 := .close 18 0x905292a1a251903195a893a8a19891a4a941215091a8a98591a451a495a851a850a8a081
private theorem box17503_5_gram1105_checked : box17503_5_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1105_run (by decide +kernel)

private def box17503_5_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1104_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a941903195a891a451a4a94191a8a98591a495a851a850a8))).map Grid.toRows)
private def box17503_5_gram1106_run0 : Option (Grid 11) := box17503_5_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1106_run0_eq : (box17503_5_gram1104_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a941903195a891a451a4a94191a8a98591a495a851a850a8)) = box17503_5_gram1106_run0 := by decide +kernel

private def box17503_5_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1106_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a941903195a891a4))).map Grid.toRows)
private def box17503_5_gram1106_run8 : Option (Grid 11) := box17503_5_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1106_run8_eq : (box17503_5_gram1106_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a941903195a891a4)) = box17503_5_gram1106_run8 := by decide +kernel

private def box17503_5_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1106_run8.bind (run row17503Orientation.signs 5 0x31909130931093a891a4))).map Grid.toRows)
private def box17503_5_gram1106_run16 : Option (Grid 11) := box17503_5_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1106_run16_eq : (box17503_5_gram1106_run8.bind (run row17503Orientation.signs 5 0x31909130931093a891a4)) = box17503_5_gram1106_run16 := by decide +kernel

private theorem box17503_5_gram1106_run : box17503_5_gram1104_right.bind (run row17503Orientation.signs 21 0x31909130931093a891a4905292a1a391a251a941903195a891a451a4a94191a8a98591a495a851a850a8) = box17503_5_gram1106_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x31909130931093a891a4905292a1a391a251a941903195a891a451a4a94191a8a98591a495a851a850a8 box17503_5_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x31909130931093a891a4905292a1a391a251a941903195a891a4 box17503_5_gram1106_run8_eq (box17503_5_gram1106_run16_eq))

def box17503_5_gram1106 : Tree 11 := .close 21 0x31909130931093a891a4905292a1a391a251a941903195a891a451a4a94191a8a98591a495a851a850a8
private theorem box17503_5_gram1106_checked : box17503_5_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1106_run (by decide +kernel)

def box17503_5_gram1104 : Tree 11 := .split 19 0x9543504354a19381a94153a8519891a451a454a14381a371a94191a851a851a484a140a1a081 8 10 (-81885787159369) box17503_5_gram1105 box17503_5_gram1106
private theorem box17503_5_gram1104_checked : box17503_5_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1098_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1104_run box17503_5_gram1104_left_eq box17503_5_gram1104_right_eq box17503_5_gram1105_checked box17503_5_gram1106_checked

def box17503_5_gram1098 : Tree 11 := .split 1 0x8031 1 10 (158493211937338) box17503_5_gram1099 box17503_5_gram1104
private theorem box17503_5_gram1098_checked : box17503_5_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1097_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1098_run box17503_5_gram1098_left_eq box17503_5_gram1098_right_eq box17503_5_gram1099_checked box17503_5_gram1104_checked

private def box17503_5_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1097_right.bind (run row17503Orientation.signs 8 0xa94191a451a454a191a8a985a941503195a8519891a451a495a39381a941a31091a891a4a981a0818031))).map Grid.toRows)
private def box17503_5_gram1107_run0 : Option (Grid 11) := box17503_5_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1107_run0_eq : (box17503_5_gram1097_right.bind (run row17503Orientation.signs 8 0xa94191a451a454a191a8a985a941503195a8519891a451a495a39381a941a31091a891a4a981a0818031)) = box17503_5_gram1107_run0 := by decide +kernel

private def box17503_5_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1107_run0.bind (run row17503Orientation.signs 8 0xa94191a451a454a191a8a985a941503195a8519891a451a495a3))).map Grid.toRows)
private def box17503_5_gram1107_run8 : Option (Grid 11) := box17503_5_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1107_run8_eq : (box17503_5_gram1107_run0.bind (run row17503Orientation.signs 8 0xa94191a451a454a191a8a985a941503195a8519891a451a495a3)) = box17503_5_gram1107_run8 := by decide +kernel

private def box17503_5_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1107_run8.bind (run row17503Orientation.signs 5 0xa94191a451a454a191a8))).map Grid.toRows)
private def box17503_5_gram1107_run16 : Option (Grid 11) := box17503_5_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1107_run16_eq : (box17503_5_gram1107_run8.bind (run row17503Orientation.signs 5 0xa94191a451a454a191a8)) = box17503_5_gram1107_run16 := by decide +kernel

private theorem box17503_5_gram1107_run : box17503_5_gram1097_right.bind (run row17503Orientation.signs 21 0xa94191a451a454a191a8a985a941503195a8519891a451a495a39381a941a31091a891a4a981a0818031) = box17503_5_gram1107_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa94191a451a454a191a8a985a941503195a8519891a451a495a39381a941a31091a891a4a981a0818031 box17503_5_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa94191a451a454a191a8a985a941503195a8519891a451a495a3 box17503_5_gram1107_run8_eq (box17503_5_gram1107_run16_eq))

private def box17503_5_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1107_run16 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1107_left : Option (Grid 11) := box17503_5_gram1107_leftRows.map Grid.ofRows
private theorem box17503_5_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1107_run16 0 0 8 10 (-81885787159369) false = box17503_5_gram1107_left := by decide +kernel

private def box17503_5_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1107_run16 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1107_right : Option (Grid 11) := box17503_5_gram1107_rightRows.map Grid.ofRows
private theorem box17503_5_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1107_run16 0 0 8 10 (-81885787159369) true = box17503_5_gram1107_right := by decide +kernel

private def box17503_5_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1107_left.bind (run row17503Orientation.signs 3 0xa19491a8a985))).map Grid.toRows)
private def box17503_5_gram1108_run0 : Option (Grid 11) := box17503_5_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1108_run0_eq : (box17503_5_gram1107_left.bind (run row17503Orientation.signs 3 0xa19491a8a985)) = box17503_5_gram1108_run0 := by decide +kernel

private theorem box17503_5_gram1108_run : box17503_5_gram1107_left.bind (run row17503Orientation.signs 3 0xa19491a8a985) = box17503_5_gram1108_run0 :=
  box17503_5_gram1108_run0_eq

def box17503_5_gram1108 : Tree 11 := .close 3 0xa19491a8a985
private theorem box17503_5_gram1108_checked : box17503_5_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1107_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1108_run (by decide +kernel)

private def box17503_5_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1107_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941215095a893a891a851a850a8a198a985))).map Grid.toRows)
private def box17503_5_gram1109_run0 : Option (Grid 11) := box17503_5_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1109_run0_eq : (box17503_5_gram1107_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941215095a893a891a851a850a8a198a985)) = box17503_5_gram1109_run0 := by decide +kernel

private def box17503_5_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1109_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941))).map Grid.toRows)
private def box17503_5_gram1109_run8 : Option (Grid 11) := box17503_5_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1109_run8_eq : (box17503_5_gram1109_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941)) = box17503_5_gram1109_run8 := by decide +kernel

private def box17503_5_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1109_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8))).map Grid.toRows)
private def box17503_5_gram1109_run16 : Option (Grid 11) := box17503_5_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1109_run16_eq : (box17503_5_gram1109_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94192312130321032a851a8)) = box17503_5_gram1109_run16 := by decide +kernel

private def box17503_5_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1109_run16.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_5_gram1109_run24 : Option (Grid 11) := box17503_5_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1109_run24_eq : (box17503_5_gram1109_run16.bind (run row17503Orientation.signs 1 0xa291)) = box17503_5_gram1109_run24 := by decide +kernel

private theorem box17503_5_gram1109_run : box17503_5_gram1107_right.bind (run row17503Orientation.signs 25 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941215095a893a891a851a850a8a198a985) = box17503_5_gram1109_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941215095a893a891a851a850a8a198a985 box17503_5_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941 box17503_5_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2519251a94192312130321032a851a8 box17503_5_gram1109_run16_eq (box17503_5_gram1109_run24_eq)))

def box17503_5_gram1109 : Tree 11 := .close 25 0xa291a2519251a94192312130321032a851a8a198829591a4a19492a1a391a251a941215095a893a891a851a850a8a198a985
private theorem box17503_5_gram1109_checked : box17503_5_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1107_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1109_run (by decide +kernel)

def box17503_5_gram1107 : Tree 11 := .split 21 0xa94191a451a454a191a8a985a941503195a8519891a451a495a39381a941a31091a891a4a981a0818031 8 10 (-81885787159369) box17503_5_gram1108 box17503_5_gram1109
private theorem box17503_5_gram1107_checked : box17503_5_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1097_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1107_run box17503_5_gram1107_left_eq box17503_5_gram1107_right_eq box17503_5_gram1108_checked box17503_5_gram1109_checked

def box17503_5_gram1097 : Tree 11 := .split 1 0x53a8 1 8 (172069478299726) box17503_5_gram1098 box17503_5_gram1107
private theorem box17503_5_gram1097_checked : box17503_5_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1096_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1097_run box17503_5_gram1097_left_eq box17503_5_gram1097_right_eq box17503_5_gram1098_checked box17503_5_gram1107_checked

private theorem box17503_5_gram1110_run : box17503_5_gram1096_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1096_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1096_right

private def box17503_5_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1096_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1110_left : Option (Grid 11) := box17503_5_gram1110_leftRows.map Grid.ofRows
private theorem box17503_5_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1096_right 0 0 1 8 (172069478299726) false = box17503_5_gram1110_left := by decide +kernel

private def box17503_5_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1096_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1110_right : Option (Grid 11) := box17503_5_gram1110_rightRows.map Grid.ofRows
private theorem box17503_5_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1096_right 0 0 1 8 (172069478299726) true = box17503_5_gram1110_right := by decide +kernel

private def box17503_5_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1110_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_5_gram1111_run0 : Option (Grid 11) := box17503_5_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1111_run0_eq : (box17503_5_gram1110_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_5_gram1111_run0 := by decide +kernel

private theorem box17503_5_gram1111_run : box17503_5_gram1110_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_5_gram1111_run0 :=
  box17503_5_gram1111_run0_eq

private def box17503_5_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1111_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1111_left : Option (Grid 11) := box17503_5_gram1111_leftRows.map Grid.ofRows
private theorem box17503_5_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1111_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1111_left := by decide +kernel

private def box17503_5_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1111_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1111_right : Option (Grid 11) := box17503_5_gram1111_rightRows.map Grid.ofRows
private theorem box17503_5_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1111_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1111_right := by decide +kernel

private def box17503_5_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1111_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram1112_run0 : Option (Grid 11) := box17503_5_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1112_run0_eq : (box17503_5_gram1111_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram1112_run0 := by decide +kernel

private theorem box17503_5_gram1112_run : box17503_5_gram1111_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram1112_run0 :=
  box17503_5_gram1112_run0_eq

private def box17503_5_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1112_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1112_left : Option (Grid 11) := box17503_5_gram1112_leftRows.map Grid.ofRows
private theorem box17503_5_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1112_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1112_left := by decide +kernel

private def box17503_5_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1112_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1112_right : Option (Grid 11) := box17503_5_gram1112_rightRows.map Grid.ofRows
private theorem box17503_5_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1112_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1112_right := by decide +kernel

private def box17503_5_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1112_left.bind (run row17503Orientation.signs 7 0x84a184a591a454a1a94153a851a8))).map Grid.toRows)
private def box17503_5_gram1113_run0 : Option (Grid 11) := box17503_5_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1113_run0_eq : (box17503_5_gram1112_left.bind (run row17503Orientation.signs 7 0x84a184a591a454a1a94153a851a8)) = box17503_5_gram1113_run0 := by decide +kernel

private theorem box17503_5_gram1113_run : box17503_5_gram1112_left.bind (run row17503Orientation.signs 7 0x84a184a591a454a1a94153a851a8) = box17503_5_gram1113_run0 :=
  box17503_5_gram1113_run0_eq

private def box17503_5_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1113_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1113_left : Option (Grid 11) := box17503_5_gram1113_leftRows.map Grid.ofRows
private theorem box17503_5_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1113_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1113_left := by decide +kernel

private def box17503_5_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1113_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1113_right : Option (Grid 11) := box17503_5_gram1113_rightRows.map Grid.ofRows
private theorem box17503_5_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1113_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1113_right := by decide +kernel

private def box17503_5_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1113_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram1114_run0 : Option (Grid 11) := box17503_5_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1114_run0_eq : (box17503_5_gram1113_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031)) = box17503_5_gram1114_run0 := by decide +kernel

private def box17503_5_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1114_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a2512150))).map Grid.toRows)
private def box17503_5_gram1114_run8 : Option (Grid 11) := box17503_5_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1114_run8_eq : (box17503_5_gram1114_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a2512150)) = box17503_5_gram1114_run8 := by decide +kernel

private def box17503_5_gram1114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1114_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a8))).map Grid.toRows)
private def box17503_5_gram1114_run16 : Option (Grid 11) := box17503_5_gram1114_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1114_run16_eq : (box17503_5_gram1114_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a94382a095a8)) = box17503_5_gram1114_run16 := by decide +kernel

private def box17503_5_gram1114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1114_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_5_gram1114_run24 : Option (Grid 11) := box17503_5_gram1114_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1114_run24_eq : (box17503_5_gram1114_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_5_gram1114_run24 := by decide +kernel

private theorem box17503_5_gram1114_run : box17503_5_gram1113_left.bind (run row17503Orientation.signs 27 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031) = box17503_5_gram1114_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031 box17503_5_gram1114_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a2512150 box17503_5_gram1114_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a298a285928591a4a94382a095a8 box17503_5_gram1114_run16_eq (box17503_5_gram1114_run24_eq)))

def box17503_5_gram1114 : Tree 11 := .close 27 0x321032a921a993a8a298a285928591a4a94382a095a893a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031
private theorem box17503_5_gram1114_checked : box17503_5_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1113_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1114_run (by decide +kernel)

private def box17503_5_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1113_right.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1115_run0 : Option (Grid 11) := box17503_5_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1115_run0_eq : (box17503_5_gram1113_right.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943954384a1a981a38193814381a0818031)) = box17503_5_gram1115_run0 := by decide +kernel

private def box17503_5_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1115_run0.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943))).map Grid.toRows)
private def box17503_5_gram1115_run8 : Option (Grid 11) := box17503_5_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1115_run8_eq : (box17503_5_gram1115_run0.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943)) = box17503_5_gram1115_run8 := by decide +kernel

private def box17503_5_gram1115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1115_run8.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8))).map Grid.toRows)
private def box17503_5_gram1115_run16 : Option (Grid 11) := box17503_5_gram1115_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1115_run16_eq : (box17503_5_gram1115_run8.bind (run row17503Orientation.signs 8 0x93212130321093a832a821988295a285928591a482a095a891a8)) = box17503_5_gram1115_run16 := by decide +kernel

private def box17503_5_gram1115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1115_run16.bind (run row17503Orientation.signs 5 0x93212130321093a832a8))).map Grid.toRows)
private def box17503_5_gram1115_run24 : Option (Grid 11) := box17503_5_gram1115_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1115_run24_eq : (box17503_5_gram1115_run16.bind (run row17503Orientation.signs 5 0x93212130321093a832a8)) = box17503_5_gram1115_run24 := by decide +kernel

private theorem box17503_5_gram1115_run : box17503_5_gram1113_right.bind (run row17503Orientation.signs 29 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943954384a1a981a38193814381a0818031) = box17503_5_gram1115_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943954384a1a981a38193814381a0818031 box17503_5_gram1115_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943 box17503_5_gram1115_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321093a832a821988295a285928591a482a095a891a8 box17503_5_gram1115_run16_eq (box17503_5_gram1115_run24_eq)))

def box17503_5_gram1115 : Tree 11 := .close 29 0x93212130321093a832a821988295a285928591a482a095a891a8a985a9434381a25195a893a851a8a943954384a1a981a38193814381a0818031
private theorem box17503_5_gram1115_checked : box17503_5_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1113_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1115_run (by decide +kernel)

def box17503_5_gram1113 : Tree 11 := .split 7 0x84a184a591a454a1a94153a851a8 1 8 (159705755286427) box17503_5_gram1114 box17503_5_gram1115
private theorem box17503_5_gram1113_checked : box17503_5_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1112_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1113_run box17503_5_gram1113_left_eq box17503_5_gram1113_right_eq box17503_5_gram1114_checked box17503_5_gram1115_checked

private def box17503_5_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1112_right.bind (run row17503Orientation.signs 8 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a94153a891a851a851a484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1116_run0 : Option (Grid 11) := box17503_5_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1116_run0_eq : (box17503_5_gram1112_right.bind (run row17503Orientation.signs 8 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a94153a891a851a851a484a140a1a381a081)) = box17503_5_gram1116_run0 := by decide +kernel

private def box17503_5_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1116_run0.bind (run row17503Orientation.signs 8 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a941))).map Grid.toRows)
private def box17503_5_gram1116_run8 : Option (Grid 11) := box17503_5_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1116_run8_eq : (box17503_5_gram1116_run0.bind (run row17503Orientation.signs 8 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a941)) = box17503_5_gram1116_run8 := by decide +kernel

private def box17503_5_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1116_run8.bind (run row17503Orientation.signs 7 0x84a554a1a25191a451a4504354a1))).map Grid.toRows)
private def box17503_5_gram1116_run16 : Option (Grid 11) := box17503_5_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1116_run16_eq : (box17503_5_gram1116_run8.bind (run row17503Orientation.signs 7 0x84a554a1a25191a451a4504354a1)) = box17503_5_gram1116_run16 := by decide +kernel

private theorem box17503_5_gram1116_run : box17503_5_gram1112_right.bind (run row17503Orientation.signs 23 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a94153a891a851a851a484a140a1a381a081) = box17503_5_gram1116_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a94153a891a851a851a484a140a1a381a081 box17503_5_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a941 box17503_5_gram1116_run8_eq (box17503_5_gram1116_run16_eq))

private def box17503_5_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1116_run16 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1116_left : Option (Grid 11) := box17503_5_gram1116_leftRows.map Grid.ofRows
private theorem box17503_5_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1116_run16 0 0 1 8 (159705755286427) false = box17503_5_gram1116_left := by decide +kernel

private def box17503_5_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1116_run16 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1116_right : Option (Grid 11) := box17503_5_gram1116_rightRows.map Grid.ofRows
private theorem box17503_5_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1116_run16 0 0 1 8 (159705755286427) true = box17503_5_gram1116_right := by decide +kernel

private def box17503_5_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1116_left.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1117_run0 : Option (Grid 11) := box17503_5_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run0_eq : (box17503_5_gram1116_left.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943954384a140a1a38193814381a0818031)) = box17503_5_gram1117_run0 := by decide +kernel

private def box17503_5_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943))).map Grid.toRows)
private def box17503_5_gram1117_run8 : Option (Grid 11) := box17503_5_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run8_eq : (box17503_5_gram1117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943)) = box17503_5_gram1117_run8 := by decide +kernel

private def box17503_5_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1117_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a8))).map Grid.toRows)
private def box17503_5_gram1117_run16 : Option (Grid 11) := box17503_5_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run16_eq : (box17503_5_gram1117_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a8)) = box17503_5_gram1117_run16 := by decide +kernel

private def box17503_5_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1117_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943))).map Grid.toRows)
private def box17503_5_gram1117_run24 : Option (Grid 11) := box17503_5_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run24_eq : (box17503_5_gram1117_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943)) = box17503_5_gram1117_run24 := by decide +kernel

private def box17503_5_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1117_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130))).map Grid.toRows)
private def box17503_5_gram1117_run32 : Option (Grid 11) := box17503_5_gram1117_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run32_eq : (box17503_5_gram1117_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1938143814081849091802130)) = box17503_5_gram1117_run32 := by decide +kernel

private def box17503_5_gram1117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1117_run32.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_5_gram1117_run40 : Option (Grid 11) := box17503_5_gram1117_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1117_run40_eq : (box17503_5_gram1117_run32.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_5_gram1117_run40 := by decide +kernel

private theorem box17503_5_gram1117_run : box17503_5_gram1116_left.bind (run row17503Orientation.signs 42 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943954384a140a1a38193814381a0818031) = box17503_5_gram1117_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943954384a140a1a38193814381a0818031 box17503_5_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943 box17503_5_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a8 box17503_5_gram1117_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943 box17503_5_gram1117_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1938143814081849091802130 box17503_5_gram1117_run32_eq (box17503_5_gram1117_run40_eq)))))

def box17503_5_gram1117 : Tree 11 := .close 42 0x80944093905292a1938143814081849091802130321095a832a88295a985a28591a4a943905292a143819081a25182a0215095a893a891a851a890a850a8a98591a4a943954384a140a1a38193814381a0818031
private theorem box17503_5_gram1117_checked : box17503_5_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1117_run (by decide +kernel)

private def box17503_5_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1116_right.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a98591a4a9439543a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1118_run0 : Option (Grid 11) := box17503_5_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1118_run0_eq : (box17503_5_gram1116_right.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a98591a4a9439543a38193814381a0818031)) = box17503_5_gram1118_run0 := by decide +kernel

private def box17503_5_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1118_run0.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a985))).map Grid.toRows)
private def box17503_5_gram1118_run8 : Option (Grid 11) := box17503_5_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1118_run8_eq : (box17503_5_gram1118_run0.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a985)) = box17503_5_gram1118_run8 := by decide +kernel

private def box17503_5_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1118_run8.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251))).map Grid.toRows)
private def box17503_5_gram1118_run16 : Option (Grid 11) := box17503_5_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1118_run16_eq : (box17503_5_gram1118_run8.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251)) = box17503_5_gram1118_run16 := by decide +kernel

private def box17503_5_gram1118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1118_run16.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a1))).map Grid.toRows)
private def box17503_5_gram1118_run24 : Option (Grid 11) := box17503_5_gram1118_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1118_run24_eq : (box17503_5_gram1118_run16.bind (run row17503Orientation.signs 8 0x321021a992a832a8219882a5a29392a1)) = box17503_5_gram1118_run24 := by decide +kernel

private theorem box17503_5_gram1118_run : box17503_5_gram1116_right.bind (run row17503Orientation.signs 32 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a98591a4a9439543a38193814381a0818031) = box17503_5_gram1118_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a98591a4a9439543a38193814381a0818031 box17503_5_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a985 box17503_5_gram1118_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251 box17503_5_gram1118_run16_eq (box17503_5_gram1118_run24_eq)))

def box17503_5_gram1118 : Tree 11 := .close 32 0x321021a992a832a8219882a5a29392a19381a941918091a4905292a19081a251a941215095a891a851a890a850a8a98591a4a9439543a38193814381a0818031
private theorem box17503_5_gram1118_checked : box17503_5_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1118_run (by decide +kernel)

def box17503_5_gram1116 : Tree 11 := .split 23 0x84a554a1a25191a451a4504354a14381a941903191a451a454a19381a94153a891a851a851a484a140a1a381a081 1 8 (159705755286427) box17503_5_gram1117 box17503_5_gram1118
private theorem box17503_5_gram1116_checked : box17503_5_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1112_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1116_run box17503_5_gram1116_left_eq box17503_5_gram1116_right_eq box17503_5_gram1117_checked box17503_5_gram1118_checked

def box17503_5_gram1112 : Tree 11 := .split 1 0x91a8 1 10 (158493211937338) box17503_5_gram1113 box17503_5_gram1116
private theorem box17503_5_gram1112_checked : box17503_5_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1111_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1112_run box17503_5_gram1112_left_eq box17503_5_gram1112_right_eq box17503_5_gram1113_checked box17503_5_gram1116_checked

private def box17503_5_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1111_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_5_gram1119_run0 : Option (Grid 11) := box17503_5_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1119_run0_eq : (box17503_5_gram1111_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_5_gram1119_run0 := by decide +kernel

private theorem box17503_5_gram1119_run : box17503_5_gram1111_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_5_gram1119_run0 :=
  box17503_5_gram1119_run0_eq

private def box17503_5_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1119_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1119_left : Option (Grid 11) := box17503_5_gram1119_leftRows.map Grid.ofRows
private theorem box17503_5_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1119_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1119_left := by decide +kernel

private def box17503_5_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1119_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1119_right : Option (Grid 11) := box17503_5_gram1119_rightRows.map Grid.ofRows
private theorem box17503_5_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1119_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1119_right := by decide +kernel

private def box17503_5_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1119_left.bind (run row17503Orientation.signs 5 0x90319381a25151a891a4))).map Grid.toRows)
private def box17503_5_gram1120_run0 : Option (Grid 11) := box17503_5_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1120_run0_eq : (box17503_5_gram1119_left.bind (run row17503Orientation.signs 5 0x90319381a25151a891a4)) = box17503_5_gram1120_run0 := by decide +kernel

private theorem box17503_5_gram1120_run : box17503_5_gram1119_left.bind (run row17503Orientation.signs 5 0x90319381a25151a891a4) = box17503_5_gram1120_run0 :=
  box17503_5_gram1120_run0_eq

private def box17503_5_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1120_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1120_left : Option (Grid 11) := box17503_5_gram1120_leftRows.map Grid.ofRows
private theorem box17503_5_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1120_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1120_left := by decide +kernel

private def box17503_5_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1120_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1120_right : Option (Grid 11) := box17503_5_gram1120_rightRows.map Grid.ofRows
private theorem box17503_5_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1120_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1120_right := by decide +kernel

private def box17503_5_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1120_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_5_gram1121_run0 : Option (Grid 11) := box17503_5_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1121_run0_eq : (box17503_5_gram1120_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a3819381a08140818031)) = box17503_5_gram1121_run0 := by decide +kernel

private def box17503_5_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1121_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a8))).map Grid.toRows)
private def box17503_5_gram1121_run8 : Option (Grid 11) := box17503_5_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1121_run8_eq : (box17503_5_gram1121_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a8)) = box17503_5_gram1121_run8 := by decide +kernel

private def box17503_5_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1121_run8.bind (run row17503Orientation.signs 4 0x8410409890529285))).map Grid.toRows)
private def box17503_5_gram1121_run16 : Option (Grid 11) := box17503_5_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1121_run16_eq : (box17503_5_gram1121_run8.bind (run row17503Orientation.signs 4 0x8410409890529285)) = box17503_5_gram1121_run16 := by decide +kernel

private theorem box17503_5_gram1121_run : box17503_5_gram1120_left.bind (run row17503Orientation.signs 20 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a3819381a08140818031) = box17503_5_gram1121_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a3819381a08140818031 box17503_5_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8410409890529285954354a19381438182a053a851a850a8 box17503_5_gram1121_run8_eq (box17503_5_gram1121_run16_eq))

def box17503_5_gram1121 : Tree 11 := .close 20 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a3819381a08140818031
private theorem box17503_5_gram1121_checked : box17503_5_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1120_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1121_run (by decide +kernel)

private def box17503_5_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1120_right.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1122_run0 : Option (Grid 11) := box17503_5_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1122_run0_eq : (box17503_5_gram1120_right.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031)) = box17503_5_gram1122_run0 := by decide +kernel

private def box17503_5_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1122_run0.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a0))).map Grid.toRows)
private def box17503_5_gram1122_run8 : Option (Grid 11) := box17503_5_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1122_run8_eq : (box17503_5_gram1122_run0.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a0)) = box17503_5_gram1122_run8 := by decide +kernel

private def box17503_5_gram1122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1122_run8.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a285))).map Grid.toRows)
private def box17503_5_gram1122_run16 : Option (Grid 11) := box17503_5_gram1122_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1122_run16_eq : (box17503_5_gram1122_run8.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a285)) = box17503_5_gram1122_run16 := by decide +kernel

private def box17503_5_gram1122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1122_run16.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a2859285))).map Grid.toRows)
private def box17503_5_gram1122_run24 : Option (Grid 11) := box17503_5_gram1122_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1122_run24_eq : (box17503_5_gram1122_run16.bind (run row17503Orientation.signs 8 0xa941a921a980918091302130321032a921a993a890a8a2988295a2859285)) = box17503_5_gram1122_run24 := by decide +kernel

private def box17503_5_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1122_run24.bind (run row17503Orientation.signs 7 0xa941a921a9809180913021303210))).map Grid.toRows)
private def box17503_5_gram1122_run32 : Option (Grid 11) := box17503_5_gram1122_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1122_run32_eq : (box17503_5_gram1122_run24.bind (run row17503Orientation.signs 7 0xa941a921a9809180913021303210)) = box17503_5_gram1122_run32 := by decide +kernel

private theorem box17503_5_gram1122_run : box17503_5_gram1120_right.bind (run row17503Orientation.signs 39 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031) = box17503_5_gram1122_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031 box17503_5_gram1122_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a0 box17503_5_gram1122_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a285 box17503_5_gram1122_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a921a980918091302130321032a921a993a890a8a2988295a2859285 box17503_5_gram1122_run24_eq (box17503_5_gram1122_run32_eq))))

def box17503_5_gram1122 : Tree 11 := .close 39 0xa941a921a980918091302130321032a921a993a890a8a2988295a285928591a4a943905282a095a893a8a985a2859285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031
private theorem box17503_5_gram1122_checked : box17503_5_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1120_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1122_run (by decide +kernel)

def box17503_5_gram1120 : Tree 11 := .split 5 0x90319381a25151a891a4 1 8 (159705755286427) box17503_5_gram1121 box17503_5_gram1122
private theorem box17503_5_gram1120_checked : box17503_5_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1119_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1120_run box17503_5_gram1120_left_eq box17503_5_gram1120_right_eq box17503_5_gram1121_checked box17503_5_gram1122_checked

private def box17503_5_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1119_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a941903191a451a454a19381a94191a851a884a591a451a484a154a1))).map Grid.toRows)
private def box17503_5_gram1123_run0 : Option (Grid 11) := box17503_5_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1123_run0_eq : (box17503_5_gram1119_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a941903191a451a454a19381a94191a851a884a591a451a484a154a1)) = box17503_5_gram1123_run0 := by decide +kernel

private def box17503_5_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1123_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a941903191a451a454a19381))).map Grid.toRows)
private def box17503_5_gram1123_run8 : Option (Grid 11) := box17503_5_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1123_run8_eq : (box17503_5_gram1123_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a941903191a451a454a19381)) = box17503_5_gram1123_run8 := by decide +kernel

private def box17503_5_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1123_run8.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_5_gram1123_run16 : Option (Grid 11) := box17503_5_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1123_run16_eq : (box17503_5_gram1123_run8.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_5_gram1123_run16 := by decide +kernel

private theorem box17503_5_gram1123_run : box17503_5_gram1119_right.bind (run row17503Orientation.signs 18 0x91a451a454a1a251a941903191a451a454a19381a94191a851a884a591a451a484a154a1) = box17503_5_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a451a454a1a251a941903191a451a454a19381a94191a851a884a591a451a484a154a1 box17503_5_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a451a454a1a251a941903191a451a454a19381 box17503_5_gram1123_run8_eq (box17503_5_gram1123_run16_eq))

private def box17503_5_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1123_run16 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1123_left : Option (Grid 11) := box17503_5_gram1123_leftRows.map Grid.ofRows
private theorem box17503_5_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1123_run16 0 0 1 8 (159705755286427) false = box17503_5_gram1123_left := by decide +kernel

private def box17503_5_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1123_run16 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1123_right : Option (Grid 11) := box17503_5_gram1123_rightRows.map Grid.ofRows
private theorem box17503_5_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1123_run16 0 0 1 8 (159705755286427) true = box17503_5_gram1123_right := by decide +kernel

private def box17503_5_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1123_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285a9439543438182a093a853a850a8a94384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram1124_run0 : Option (Grid 11) := box17503_5_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1124_run0_eq : (box17503_5_gram1123_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285a9439543438182a093a853a850a8a94384a1a38193814381a08140818031)) = box17503_5_gram1124_run0 := by decide +kernel

private def box17503_5_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1124_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a9439543438182a093a853a850a8))).map Grid.toRows)
private def box17503_5_gram1124_run8 : Option (Grid 11) := box17503_5_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1124_run8_eq : (box17503_5_gram1124_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a9439543438182a093a853a850a8)) = box17503_5_gram1124_run8 := by decide +kernel

private def box17503_5_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1124_run8.bind (run row17503Orientation.signs 4 0x84104098905295a8))).map Grid.toRows)
private def box17503_5_gram1124_run16 : Option (Grid 11) := box17503_5_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1124_run16_eq : (box17503_5_gram1124_run8.bind (run row17503Orientation.signs 4 0x84104098905295a8)) = box17503_5_gram1124_run16 := by decide +kernel

private theorem box17503_5_gram1124_run : box17503_5_gram1123_left.bind (run row17503Orientation.signs 20 0x84104098905295a89285a9439543438182a093a853a850a8a94384a1a38193814381a08140818031) = box17503_5_gram1124_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84104098905295a89285a9439543438182a093a853a850a8a94384a1a38193814381a08140818031 box17503_5_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905295a89285a9439543438182a093a853a850a8 box17503_5_gram1124_run8_eq (box17503_5_gram1124_run16_eq))

def box17503_5_gram1124 : Tree 11 := .close 20 0x84104098905295a89285a9439543438182a093a853a850a8a94384a1a38193814381a08140818031
private theorem box17503_5_gram1124_checked : box17503_5_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1123_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1124_run (by decide +kernel)

private def box17503_5_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1123_right.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8a94384a150a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1125_run0 : Option (Grid 11) := box17503_5_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run0_eq : (box17503_5_gram1123_right.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8a94384a150a1a38193814381a0818031)) = box17503_5_gram1125_run0 := by decide +kernel

private def box17503_5_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1125_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram1125_run8 : Option (Grid 11) := box17503_5_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run8_eq : (box17503_5_gram1125_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8)) = box17503_5_gram1125_run8 := by decide +kernel

private def box17503_5_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1125_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a9439543))).map Grid.toRows)
private def box17503_5_gram1125_run16 : Option (Grid 11) := box17503_5_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run16_eq : (box17503_5_gram1125_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a9439543)) = box17503_5_gram1125_run16 := by decide +kernel

private def box17503_5_gram1125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1125_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a021503210))).map Grid.toRows)
private def box17503_5_gram1125_run24 : Option (Grid 11) := box17503_5_gram1125_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run24_eq : (box17503_5_gram1125_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a021503210)) = box17503_5_gram1125_run24 := by decide +kernel

private def box17503_5_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1125_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a4))).map Grid.toRows)
private def box17503_5_gram1125_run32 : Option (Grid 11) := box17503_5_gram1125_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run32_eq : (box17503_5_gram1125_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a28091809130213032a8a098829591a4)) = box17503_5_gram1125_run32 := by decide +kernel

private def box17503_5_gram1125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1125_run32.bind (run row17503Orientation.signs 3 0xa932a291a921))).map Grid.toRows)
private def box17503_5_gram1125_run40 : Option (Grid 11) := box17503_5_gram1125_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1125_run40_eq : (box17503_5_gram1125_run32.bind (run row17503Orientation.signs 3 0xa932a291a921)) = box17503_5_gram1125_run40 := by decide +kernel

private theorem box17503_5_gram1125_run : box17503_5_gram1123_right.bind (run row17503Orientation.signs 43 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8a94384a150a1a38193814381a0818031) = box17503_5_gram1125_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8a94384a150a1a38193814381a0818031 box17503_5_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8 box17503_5_gram1125_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a9439543 box17503_5_gram1125_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a021503210 box17503_5_gram1125_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a291a921a28091809130213032a8a098829591a4 box17503_5_gram1125_run32_eq (box17503_5_gram1125_run40_eq)))))

def box17503_5_gram1125 : Tree 11 := .close 43 0xa932a291a921a28091809130213032a8a098829591a492a3a293a9439052a25182a02150321095a893a890a8a98551a492a3a943954354a14381a251215093a853a851a850a8a94384a150a1a38193814381a0818031
private theorem box17503_5_gram1125_checked : box17503_5_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1123_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1125_run (by decide +kernel)

def box17503_5_gram1123 : Tree 11 := .split 18 0x91a451a454a1a251a941903191a451a454a19381a94191a851a884a591a451a484a154a1 1 8 (159705755286427) box17503_5_gram1124 box17503_5_gram1125
private theorem box17503_5_gram1123_checked : box17503_5_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1119_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1123_run box17503_5_gram1123_left_eq box17503_5_gram1123_right_eq box17503_5_gram1124_checked box17503_5_gram1125_checked

def box17503_5_gram1119 : Tree 11 := .split 1 0x51a8 1 10 (158493211937338) box17503_5_gram1120 box17503_5_gram1123
private theorem box17503_5_gram1119_checked : box17503_5_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1119_run box17503_5_gram1119_left_eq box17503_5_gram1119_right_eq box17503_5_gram1120_checked box17503_5_gram1123_checked

def box17503_5_gram1111 : Tree 11 := .split 1 0x51a4 8 10 (-56349978900045) box17503_5_gram1112 box17503_5_gram1119
private theorem box17503_5_gram1111_checked : box17503_5_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1110_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1111_run box17503_5_gram1111_left_eq box17503_5_gram1111_right_eq box17503_5_gram1112_checked box17503_5_gram1119_checked

private def box17503_5_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1110_right.bind (run row17503Orientation.signs 6 0x91a451a4938191a884318031))).map Grid.toRows)
private def box17503_5_gram1126_run0 : Option (Grid 11) := box17503_5_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1126_run0_eq : (box17503_5_gram1110_right.bind (run row17503Orientation.signs 6 0x91a451a4938191a884318031)) = box17503_5_gram1126_run0 := by decide +kernel

private theorem box17503_5_gram1126_run : box17503_5_gram1110_right.bind (run row17503Orientation.signs 6 0x91a451a4938191a884318031) = box17503_5_gram1126_run0 :=
  box17503_5_gram1126_run0_eq

private def box17503_5_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1126_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1126_left : Option (Grid 11) := box17503_5_gram1126_leftRows.map Grid.ofRows
private theorem box17503_5_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1126_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1126_left := by decide +kernel

private def box17503_5_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1126_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1126_right : Option (Grid 11) := box17503_5_gram1126_rightRows.map Grid.ofRows
private theorem box17503_5_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1126_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1126_right := by decide +kernel

private def box17503_5_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1126_left.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a454a14381a941a31091a851a884a1a081))).map Grid.toRows)
private def box17503_5_gram1127_run0 : Option (Grid 11) := box17503_5_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run0_eq : (box17503_5_gram1126_left.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a454a14381a941a31091a851a884a1a081)) = box17503_5_gram1127_run0 := by decide +kernel

private def box17503_5_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1127_run0.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a4))).map Grid.toRows)
private def box17503_5_gram1127_run8 : Option (Grid 11) := box17503_5_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run8_eq : (box17503_5_gram1127_run0.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a4)) = box17503_5_gram1127_run8 := by decide +kernel

private def box17503_5_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1127_run8.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8))).map Grid.toRows)
private def box17503_5_gram1127_run16 : Option (Grid 11) := box17503_5_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run16_eq : (box17503_5_gram1127_run8.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8)) = box17503_5_gram1127_run16 := by decide +kernel

private def box17503_5_gram1127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1127_run16.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251))).map Grid.toRows)
private def box17503_5_gram1127_run24 : Option (Grid 11) := box17503_5_gram1127_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run24_eq : (box17503_5_gram1127_run16.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251)) = box17503_5_gram1127_run24 := by decide +kernel

private def box17503_5_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1127_run24.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1))).map Grid.toRows)
private def box17503_5_gram1127_run32 : Option (Grid 11) := box17503_5_gram1127_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run32_eq : (box17503_5_gram1127_run24.bind (run row17503Orientation.signs 8 0x3190931093a8905292a1a391a25121505098905292a1)) = box17503_5_gram1127_run32 := by decide +kernel

private def box17503_5_gram1127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1127_run32.bind (run row17503Orientation.signs 3 0x3190931093a8))).map Grid.toRows)
private def box17503_5_gram1127_run40 : Option (Grid 11) := box17503_5_gram1127_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1127_run40_eq : (box17503_5_gram1127_run32.bind (run row17503Orientation.signs 3 0x3190931093a8)) = box17503_5_gram1127_run40 := by decide +kernel

private theorem box17503_5_gram1127_run : box17503_5_gram1126_left.bind (run row17503Orientation.signs 43 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a454a14381a941a31091a851a884a1a081) = box17503_5_gram1127_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a454a14381a941a31091a851a884a1a081 box17503_5_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a4 box17503_5_gram1127_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8 box17503_5_gram1127_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251 box17503_5_gram1127_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x3190931093a8905292a1a391a25121505098905292a1 box17503_5_gram1127_run32_eq (box17503_5_gram1127_run40_eq)))))

def box17503_5_gram1127 : Tree 11 := .close 43 0x3190931093a8905292a1a391a25121505098905292a1903193a8a28591a48295923195a8a251a94191a451a4a94191a8a98595a850a8954354a1a941503193a853a891a451a454a14381a941a31091a851a884a1a081
private theorem box17503_5_gram1127_checked : box17503_5_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1126_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1127_run (by decide +kernel)

private def box17503_5_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1126_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94191a851a8))).map Grid.toRows)
private def box17503_5_gram1128_run0 : Option (Grid 11) := box17503_5_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1128_run0_eq : (box17503_5_gram1126_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94191a851a8)) = box17503_5_gram1128_run0 := by decide +kernel

private theorem box17503_5_gram1128_run : box17503_5_gram1126_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94191a851a8) = box17503_5_gram1128_run0 :=
  box17503_5_gram1128_run0_eq

private def box17503_5_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1128_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1128_left : Option (Grid 11) := box17503_5_gram1128_leftRows.map Grid.ofRows
private theorem box17503_5_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1128_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1128_left := by decide +kernel

private def box17503_5_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1128_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1128_right : Option (Grid 11) := box17503_5_gram1128_rightRows.map Grid.ofRows
private theorem box17503_5_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1128_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1128_right := by decide +kernel

private def box17503_5_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1128_left.bind (run row17503Orientation.signs 8 0x84a5a98595a851a4954354a1438193a853a851a884a1a941))).map Grid.toRows)
private def box17503_5_gram1129_run0 : Option (Grid 11) := box17503_5_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1129_run0_eq : (box17503_5_gram1128_left.bind (run row17503Orientation.signs 8 0x84a5a98595a851a4954354a1438193a853a851a884a1a941)) = box17503_5_gram1129_run0 := by decide +kernel

private def box17503_5_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1129_run0.bind (run row17503Orientation.signs 4 0x84a5a98595a851a4))).map Grid.toRows)
private def box17503_5_gram1129_run8 : Option (Grid 11) := box17503_5_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1129_run8_eq : (box17503_5_gram1129_run0.bind (run row17503Orientation.signs 4 0x84a5a98595a851a4)) = box17503_5_gram1129_run8 := by decide +kernel

private theorem box17503_5_gram1129_run : box17503_5_gram1128_left.bind (run row17503Orientation.signs 12 0x84a5a98595a851a4954354a1438193a853a851a884a1a941) = box17503_5_gram1129_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84a5a98595a851a4954354a1438193a853a851a884a1a941 box17503_5_gram1129_run0_eq (box17503_5_gram1129_run8_eq)

private def box17503_5_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1129_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1129_left : Option (Grid 11) := box17503_5_gram1129_leftRows.map Grid.ofRows
private theorem box17503_5_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1129_run8 0 0 1 8 (184433201313025) false = box17503_5_gram1129_left := by decide +kernel

private def box17503_5_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1129_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1129_right : Option (Grid 11) := box17503_5_gram1129_rightRows.map Grid.ofRows
private theorem box17503_5_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1129_run8 0 0 1 8 (184433201313025) true = box17503_5_gram1129_right := by decide +kernel

private def box17503_5_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1129_left.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a891a4a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1130_run0 : Option (Grid 11) := box17503_5_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1130_run0_eq : (box17503_5_gram1129_left.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a891a4a94384a150a1a3814381a0818031)) = box17503_5_gram1130_run0 := by decide +kernel

private def box17503_5_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1130_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a8))).map Grid.toRows)
private def box17503_5_gram1130_run8 : Option (Grid 11) := box17503_5_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1130_run8_eq : (box17503_5_gram1130_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a8)) = box17503_5_gram1130_run8 := by decide +kernel

private def box17503_5_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1130_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a1))).map Grid.toRows)
private def box17503_5_gram1130_run16 : Option (Grid 11) := box17503_5_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1130_run16_eq : (box17503_5_gram1130_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a1)) = box17503_5_gram1130_run16 := by decide +kernel

private def box17503_5_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1130_run16.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943))).map Grid.toRows)
private def box17503_5_gram1130_run24 : Option (Grid 11) := box17503_5_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1130_run24_eq : (box17503_5_gram1130_run16.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943)) = box17503_5_gram1130_run24 := by decide +kernel

private def box17503_5_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1130_run24.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941))).map Grid.toRows)
private def box17503_5_gram1130_run32 : Option (Grid 11) := box17503_5_gram1130_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1130_run32_eq : (box17503_5_gram1130_run24.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a391a251a941)) = box17503_5_gram1130_run32 := by decide +kernel

private theorem box17503_5_gram1130_run : box17503_5_gram1129_left.bind (run row17503Orientation.signs 40 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a891a4a94384a150a1a3814381a0818031) = box17503_5_gram1130_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a891a4a94384a150a1a3814381a0818031 box17503_5_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a8 box17503_5_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a1 box17503_5_gram1130_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943 box17503_5_gram1130_run24_eq (box17503_5_gram1130_run32_eq))))

def box17503_5_gram1130 : Tree 11 := .close 40 0x312032a921a991a4a293a391a251a941918091302130321093a832a88295a943905295a893a892a882a58295a94392a14381a2519031215095a893a851a850a891a4a94384a150a1a3814381a0818031
private theorem box17503_5_gram1130_checked : box17503_5_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1130_run (by decide +kernel)

private def box17503_5_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1129_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a891a4a943a3814381a081508184318031))).map Grid.toRows)
private def box17503_5_gram1131_run0 : Option (Grid 11) := box17503_5_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1131_run0_eq : (box17503_5_gram1129_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a891a4a943a3814381a081508184318031)) = box17503_5_gram1131_run0 := by decide +kernel

private def box17503_5_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1131_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a8))).map Grid.toRows)
private def box17503_5_gram1131_run8 : Option (Grid 11) := box17503_5_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1131_run8_eq : (box17503_5_gram1131_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a8)) = box17503_5_gram1131_run8 := by decide +kernel

private def box17503_5_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1131_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251))).map Grid.toRows)
private def box17503_5_gram1131_run16 : Option (Grid 11) := box17503_5_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1131_run16_eq : (box17503_5_gram1131_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251)) = box17503_5_gram1131_run16 := by decide +kernel

private def box17503_5_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1131_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130))).map Grid.toRows)
private def box17503_5_gram1131_run24 : Option (Grid 11) := box17503_5_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1131_run24_eq : (box17503_5_gram1131_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a293a251a94191809130)) = box17503_5_gram1131_run24 := by decide +kernel

private def box17503_5_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1131_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram1131_run32 : Option (Grid 11) := box17503_5_gram1131_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1131_run32_eq : (box17503_5_gram1131_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram1131_run32 := by decide +kernel

private theorem box17503_5_gram1131_run : box17503_5_gram1129_right.bind (run row17503Orientation.signs 33 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a891a4a943a3814381a081508184318031) = box17503_5_gram1131_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a891a4a943a3814381a081508184318031 box17503_5_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a8 box17503_5_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251 box17503_5_gram1131_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a293a251a94191809130 box17503_5_gram1131_run24_eq (box17503_5_gram1131_run32_eq))))

def box17503_5_gram1131 : Tree 11 := .close 33 0x321032a921a993a8a293a251a94191809130213093a832a882a58295905292a1a251a9419031215095a893a891a851a850a891a4a943a3814381a081508184318031
private theorem box17503_5_gram1131_checked : box17503_5_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1131_run (by decide +kernel)

def box17503_5_gram1129 : Tree 11 := .split 12 0x84a5a98595a851a4954354a1438193a853a851a884a1a941 1 8 (184433201313025) box17503_5_gram1130 box17503_5_gram1131
private theorem box17503_5_gram1129_checked : box17503_5_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1128_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1129_run box17503_5_gram1129_left_eq box17503_5_gram1129_right_eq box17503_5_gram1130_checked box17503_5_gram1131_checked

private def box17503_5_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1128_right.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a891a851a891a451a454a1a081a371a941))).map Grid.toRows)
private def box17503_5_gram1132_run0 : Option (Grid 11) := box17503_5_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run0_eq : (box17503_5_gram1128_right.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a891a851a891a451a454a1a081a371a941)) = box17503_5_gram1132_run0 := by decide +kernel

private def box17503_5_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a8))).map Grid.toRows)
private def box17503_5_gram1132_run8 : Option (Grid 11) := box17503_5_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run8_eq : (box17503_5_gram1132_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a8)) = box17503_5_gram1132_run8 := by decide +kernel

private def box17503_5_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a49543))).map Grid.toRows)
private def box17503_5_gram1132_run16 : Option (Grid 11) := box17503_5_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run16_eq : (box17503_5_gram1132_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a49543)) = box17503_5_gram1132_run16 := by decide +kernel

private def box17503_5_gram1132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a9412150))).map Grid.toRows)
private def box17503_5_gram1132_run24 : Option (Grid 11) := box17503_5_gram1132_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run24_eq : (box17503_5_gram1132_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a9412150)) = box17503_5_gram1132_run24 := by decide +kernel

private def box17503_5_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a5))).map Grid.toRows)
private def box17503_5_gram1132_run32 : Option (Grid 11) := box17503_5_gram1132_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run32_eq : (box17503_5_gram1132_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a5)) = box17503_5_gram1132_run32 := by decide +kernel

private def box17503_5_gram1132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run32.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251))).map Grid.toRows)
private def box17503_5_gram1132_run40 : Option (Grid 11) := box17503_5_gram1132_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run40_eq : (box17503_5_gram1132_run32.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251)) = box17503_5_gram1132_run40 := by decide +kernel

private def box17503_5_gram1132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1132_run40.bind (run row17503Orientation.signs 7 0xa932a391a251a941329091302130))).map Grid.toRows)
private def box17503_5_gram1132_run48 : Option (Grid 11) := box17503_5_gram1132_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1132_run48_eq : (box17503_5_gram1132_run40.bind (run row17503Orientation.signs 7 0xa932a391a251a941329091302130)) = box17503_5_gram1132_run48 := by decide +kernel

private theorem box17503_5_gram1132_run : box17503_5_gram1128_right.bind (run row17503Orientation.signs 55 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a891a851a891a451a454a1a081a371a941) = box17503_5_gram1132_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a891a851a891a451a454a1a081a371a941 box17503_5_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a8 box17503_5_gram1132_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a49543 box17503_5_gram1132_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a9412150 box17503_5_gram1132_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a5 box17503_5_gram1132_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251 box17503_5_gram1132_run40_eq (box17503_5_gram1132_run48_eq))))))

def box17503_5_gram1132 : Tree 11 := .close 55 0xa932a391a251a941329091302130321093a892a832a882a5905292a1a251a94190312130321095a893a832a882a58295928591a451a454a1a251a941215095a891a850a882a5a98591a451a4954354a14381a251a9415031a31093a853a891a851a891a451a454a1a081a371a941
private theorem box17503_5_gram1132_checked : box17503_5_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1128_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1132_run (by decide +kernel)

def box17503_5_gram1128 : Tree 11 := .split 6 0x91a451a454a1a94191a851a8 1 10 (158493211937338) box17503_5_gram1129 box17503_5_gram1132
private theorem box17503_5_gram1128_checked : box17503_5_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1126_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1128_run box17503_5_gram1128_left_eq box17503_5_gram1128_right_eq box17503_5_gram1129_checked box17503_5_gram1132_checked

def box17503_5_gram1126 : Tree 11 := .split 6 0x91a451a4938191a884318031 8 10 (-56349978900045) box17503_5_gram1127 box17503_5_gram1128
private theorem box17503_5_gram1126_checked : box17503_5_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1110_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1126_run box17503_5_gram1126_left_eq box17503_5_gram1126_right_eq box17503_5_gram1127_checked box17503_5_gram1128_checked

def box17503_5_gram1110 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram1111 box17503_5_gram1126
private theorem box17503_5_gram1110_checked : box17503_5_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1096_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1110_run box17503_5_gram1110_left_eq box17503_5_gram1110_right_eq box17503_5_gram1111_checked box17503_5_gram1126_checked

def box17503_5_gram1096 : Tree 11 := .split 1 0xa371 8 10 (-69117883029707) box17503_5_gram1097 box17503_5_gram1110
theorem box17503_5_gram1096_checked : box17503_5_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1095_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1096_run box17503_5_gram1096_left_eq box17503_5_gram1096_right_eq box17503_5_gram1097_checked box17503_5_gram1110_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
