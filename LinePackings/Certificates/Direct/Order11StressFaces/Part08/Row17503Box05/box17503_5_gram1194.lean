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
private theorem box17503_5_gram1194_run : box17503_5_gram1193_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1193_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1193_left

private def box17503_5_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1193_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1194_left : Option (Grid 11) := box17503_5_gram1194_leftRows.map Grid.ofRows
private theorem box17503_5_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1193_left 0 0 1 8 (172069478299726) false = box17503_5_gram1194_left := by decide +kernel

private def box17503_5_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1193_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1194_right : Option (Grid 11) := box17503_5_gram1194_rightRows.map Grid.ofRows
private theorem box17503_5_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1193_left 0 0 1 8 (172069478299726) true = box17503_5_gram1194_right := by decide +kernel

private def box17503_5_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1194_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031))).map Grid.toRows)
private def box17503_5_gram1195_run0 : Option (Grid 11) := box17503_5_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1195_run0_eq : (box17503_5_gram1194_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031)) = box17503_5_gram1195_run0 := by decide +kernel

private theorem box17503_5_gram1195_run : box17503_5_gram1194_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031) = box17503_5_gram1195_run0 :=
  box17503_5_gram1195_run0_eq

private def box17503_5_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1195_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1195_left : Option (Grid 11) := box17503_5_gram1195_leftRows.map Grid.ofRows
private theorem box17503_5_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1195_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1195_left := by decide +kernel

private def box17503_5_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1195_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1195_right : Option (Grid 11) := box17503_5_gram1195_rightRows.map Grid.ofRows
private theorem box17503_5_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1195_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1195_right := by decide +kernel

private def box17503_5_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1195_left.bind (run row17503Orientation.signs 4 0x903191a49381a081))).map Grid.toRows)
private def box17503_5_gram1196_run0 : Option (Grid 11) := box17503_5_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1196_run0_eq : (box17503_5_gram1195_left.bind (run row17503Orientation.signs 4 0x903191a49381a081)) = box17503_5_gram1196_run0 := by decide +kernel

private theorem box17503_5_gram1196_run : box17503_5_gram1195_left.bind (run row17503Orientation.signs 4 0x903191a49381a081) = box17503_5_gram1196_run0 :=
  box17503_5_gram1196_run0_eq

private def box17503_5_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1196_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1196_left : Option (Grid 11) := box17503_5_gram1196_leftRows.map Grid.ofRows
private theorem box17503_5_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1196_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1196_left := by decide +kernel

private def box17503_5_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1196_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1196_right : Option (Grid 11) := box17503_5_gram1196_rightRows.map Grid.ofRows
private theorem box17503_5_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1196_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1196_right := by decide +kernel

private def box17503_5_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1196_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_5_gram1197_run0 : Option (Grid 11) := box17503_5_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1197_run0_eq : (box17503_5_gram1196_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_5_gram1197_run0 := by decide +kernel

private def box17503_5_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1197_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_5_gram1197_run8 : Option (Grid 11) := box17503_5_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1197_run8_eq : (box17503_5_gram1197_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_5_gram1197_run8 := by decide +kernel

private theorem box17503_5_gram1197_run : box17503_5_gram1196_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_5_gram1197_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a25151a8 box17503_5_gram1197_run0_eq (box17503_5_gram1197_run8_eq)

private def box17503_5_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1197_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1197_left : Option (Grid 11) := box17503_5_gram1197_leftRows.map Grid.ofRows
private theorem box17503_5_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1197_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1197_left := by decide +kernel

private def box17503_5_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1197_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1197_right : Option (Grid 11) := box17503_5_gram1197_rightRows.map Grid.ofRows
private theorem box17503_5_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1197_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1197_right := by decide +kernel

private def box17503_5_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1197_left.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram1198_run0 : Option (Grid 11) := box17503_5_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1198_run0_eq : (box17503_5_gram1197_left.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a89184918384a140a1a3819381a0818031)) = box17503_5_gram1198_run0 := by decide +kernel

private def box17503_5_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1198_run0.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a8))).map Grid.toRows)
private def box17503_5_gram1198_run8 : Option (Grid 11) := box17503_5_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1198_run8_eq : (box17503_5_gram1198_run0.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a8)) = box17503_5_gram1198_run8 := by decide +kernel

private def box17503_5_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1198_run8.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a1))).map Grid.toRows)
private def box17503_5_gram1198_run16 : Option (Grid 11) := box17503_5_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1198_run16_eq : (box17503_5_gram1198_run8.bind (run row17503Orientation.signs 8 0x90434392905242a0324093a890a8a2984298a2859285a943954354a1)) = box17503_5_gram1198_run16 := by decide +kernel

private def box17503_5_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1198_run16.bind (run row17503Orientation.signs 6 0x90434392905242a0324093a8))).map Grid.toRows)
private def box17503_5_gram1198_run24 : Option (Grid 11) := box17503_5_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1198_run24_eq : (box17503_5_gram1198_run16.bind (run row17503Orientation.signs 6 0x90434392905242a0324093a8)) = box17503_5_gram1198_run24 := by decide +kernel

private theorem box17503_5_gram1198_run : box17503_5_gram1197_left.bind (run row17503Orientation.signs 30 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a89184918384a140a1a3819381a0818031) = box17503_5_gram1198_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a89184918384a140a1a3819381a0818031 box17503_5_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a8 box17503_5_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90434392905242a0324093a890a8a2984298a2859285a943954354a1 box17503_5_gram1198_run16_eq (box17503_5_gram1198_run24_eq)))

def box17503_5_gram1198 : Tree 11 := .close 30 0x90434392905242a0324093a890a8a2984298a2859285a943954354a193814381a94182a042a053a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_5_gram1198_checked : box17503_5_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1197_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1198_run (by decide +kernel)

private def box17503_5_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1197_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381a94182a053a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1199_run0 : Option (Grid 11) := box17503_5_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1199_run0_eq : (box17503_5_gram1197_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381a94182a053a850a89184918384a140a1a381a0818031)) = box17503_5_gram1199_run0 := by decide +kernel

private def box17503_5_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1199_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_5_gram1199_run8 : Option (Grid 11) := box17503_5_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1199_run8_eq : (box17503_5_gram1199_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381a94182a053a8)) = box17503_5_gram1199_run8 := by decide +kernel

private def box17503_5_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1199_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_5_gram1199_run16 : Option (Grid 11) := box17503_5_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1199_run16_eq : (box17503_5_gram1199_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_5_gram1199_run16 := by decide +kernel

private theorem box17503_5_gram1199_run : box17503_5_gram1197_right.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285a943954354a193814381a94182a053a850a89184918384a140a1a381a0818031) = box17503_5_gram1199_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285a943954354a193814381a94182a053a850a89184918384a140a1a381a0818031 box17503_5_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285a943954354a193814381a94182a053a8 box17503_5_gram1199_run8_eq (box17503_5_gram1199_run16_eq))

def box17503_5_gram1199 : Tree 11 := .close 21 0x8094905292a8a2859285a943954354a193814381a94182a053a850a89184918384a140a1a381a0818031
private theorem box17503_5_gram1199_checked : box17503_5_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1197_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1199_run (by decide +kernel)

def box17503_5_gram1197 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (159705755286427) box17503_5_gram1198 box17503_5_gram1199
private theorem box17503_5_gram1197_checked : box17503_5_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1196_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1197_run box17503_5_gram1197_left_eq box17503_5_gram1197_right_eq box17503_5_gram1198_checked box17503_5_gram1199_checked

private def box17503_5_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1196_right.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a19381a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_5_gram1200_run0 : Option (Grid 11) := box17503_5_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1200_run0_eq : (box17503_5_gram1196_right.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a19381a25153a851a8918484a1a381a081)) = box17503_5_gram1200_run0 := by decide +kernel

private def box17503_5_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1200_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1))).map Grid.toRows)
private def box17503_5_gram1200_run8 : Option (Grid 11) := box17503_5_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1200_run8_eq : (box17503_5_gram1200_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1)) = box17503_5_gram1200_run8 := by decide +kernel

private def box17503_5_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1200_run8.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_5_gram1200_run16 : Option (Grid 11) := box17503_5_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1200_run16_eq : (box17503_5_gram1200_run8.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285)) = box17503_5_gram1200_run16 := by decide +kernel

private theorem box17503_5_gram1200_run : box17503_5_gram1196_right.bind (run row17503Orientation.signs 24 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a19381a25153a851a8918484a1a381a081) = box17503_5_gram1200_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a19381a25153a851a8918484a1a381a081 box17503_5_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1 box17503_5_gram1200_run8_eq (box17503_5_gram1200_run16_eq))

private def box17503_5_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1200_run16 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1200_left : Option (Grid 11) := box17503_5_gram1200_leftRows.map Grid.ofRows
private theorem box17503_5_gram1200_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1200_run16 0 0 1 8 (159705755286427) false = box17503_5_gram1200_left := by decide +kernel

private def box17503_5_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1200_run16 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1200_right : Option (Grid 11) := box17503_5_gram1200_rightRows.map Grid.ofRows
private theorem box17503_5_gram1200_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1200_run16 0 0 1 8 (159705755286427) true = box17503_5_gram1200_right := by decide +kernel

private def box17503_5_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1200_left.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1201_run0 : Option (Grid 11) := box17503_5_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1201_run0_eq : (box17503_5_gram1200_left.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a140a1a3814381a0818031)) = box17503_5_gram1201_run0 := by decide +kernel

private def box17503_5_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1201_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285))).map Grid.toRows)
private def box17503_5_gram1201_run8 : Option (Grid 11) := box17503_5_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1201_run8_eq : (box17503_5_gram1201_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285)) = box17503_5_gram1201_run8 := by decide +kernel

private theorem box17503_5_gram1201_run : box17503_5_gram1200_left.bind (run row17503Orientation.signs 13 0x8094905292a850a89285a943954384a140a1a3814381a0818031) = box17503_5_gram1201_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a850a89285a943954384a140a1a3814381a0818031 box17503_5_gram1201_run0_eq (box17503_5_gram1201_run8_eq)

def box17503_5_gram1201 : Tree 11 := .close 13 0x8094905292a850a89285a943954384a140a1a3814381a0818031
private theorem box17503_5_gram1201_checked : box17503_5_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1200_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1201_run (by decide +kernel)

private def box17503_5_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1200_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a89285a943954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1202_run0 : Option (Grid 11) := box17503_5_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1202_run0_eq : (box17503_5_gram1200_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a89285a943954384a1a3814381a0818031)) = box17503_5_gram1202_run0 := by decide +kernel

private def box17503_5_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1202_run0.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a8))).map Grid.toRows)
private def box17503_5_gram1202_run8 : Option (Grid 11) := box17503_5_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1202_run8_eq : (box17503_5_gram1202_run0.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a8)) = box17503_5_gram1202_run8 := by decide +kernel

private theorem box17503_5_gram1202_run : box17503_5_gram1200_right.bind (run row17503Orientation.signs 16 0x809440939052408193a892a890a850a89285a943954384a1a3814381a0818031) = box17503_5_gram1202_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809440939052408193a892a890a850a89285a943954384a1a3814381a0818031 box17503_5_gram1202_run0_eq (box17503_5_gram1202_run8_eq)

def box17503_5_gram1202 : Tree 11 := .close 16 0x809440939052408193a892a890a850a89285a943954384a1a3814381a0818031
private theorem box17503_5_gram1202_checked : box17503_5_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1200_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1202_run (by decide +kernel)

def box17503_5_gram1200 : Tree 11 := .split 24 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a19381a25153a851a8918484a1a381a081 1 8 (159705755286427) box17503_5_gram1201 box17503_5_gram1202
private theorem box17503_5_gram1200_checked : box17503_5_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1196_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1200_run box17503_5_gram1200_left_eq box17503_5_gram1200_right_eq box17503_5_gram1201_checked box17503_5_gram1202_checked

def box17503_5_gram1196 : Tree 11 := .split 4 0x903191a49381a081 8 10 (-30814170640722) box17503_5_gram1197 box17503_5_gram1200
private theorem box17503_5_gram1196_checked : box17503_5_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1196_run box17503_5_gram1196_left_eq box17503_5_gram1196_right_eq box17503_5_gram1197_checked box17503_5_gram1200_checked

private def box17503_5_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1195_right.bind (run row17503Orientation.signs 3 0x91a49381a041))).map Grid.toRows)
private def box17503_5_gram1203_run0 : Option (Grid 11) := box17503_5_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1203_run0_eq : (box17503_5_gram1195_right.bind (run row17503Orientation.signs 3 0x91a49381a041)) = box17503_5_gram1203_run0 := by decide +kernel

private theorem box17503_5_gram1203_run : box17503_5_gram1195_right.bind (run row17503Orientation.signs 3 0x91a49381a041) = box17503_5_gram1203_run0 :=
  box17503_5_gram1203_run0_eq

private def box17503_5_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1203_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1203_left : Option (Grid 11) := box17503_5_gram1203_leftRows.map Grid.ofRows
private theorem box17503_5_gram1203_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1203_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1203_left := by decide +kernel

private def box17503_5_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1203_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1203_right : Option (Grid 11) := box17503_5_gram1203_rightRows.map Grid.ofRows
private theorem box17503_5_gram1203_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1203_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1203_right := by decide +kernel

private def box17503_5_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1203_left.bind (run row17503Orientation.signs 3 0xa251903151a8))).map Grid.toRows)
private def box17503_5_gram1204_run0 : Option (Grid 11) := box17503_5_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1204_run0_eq : (box17503_5_gram1203_left.bind (run row17503Orientation.signs 3 0xa251903151a8)) = box17503_5_gram1204_run0 := by decide +kernel

private theorem box17503_5_gram1204_run : box17503_5_gram1203_left.bind (run row17503Orientation.signs 3 0xa251903151a8) = box17503_5_gram1204_run0 :=
  box17503_5_gram1204_run0_eq

private def box17503_5_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1204_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1204_left : Option (Grid 11) := box17503_5_gram1204_leftRows.map Grid.ofRows
private theorem box17503_5_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1204_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1204_left := by decide +kernel

private def box17503_5_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1204_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1204_right : Option (Grid 11) := box17503_5_gram1204_rightRows.map Grid.ofRows
private theorem box17503_5_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1204_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1204_right := by decide +kernel

private def box17503_5_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1204_left.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1205_run0 : Option (Grid 11) := box17503_5_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1205_run0_eq : (box17503_5_gram1204_left.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a0818031)) = box17503_5_gram1205_run0 := by decide +kernel

private def box17503_5_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1205_run0.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_5_gram1205_run8 : Option (Grid 11) := box17503_5_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1205_run8_eq : (box17503_5_gram1205_run0.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a8)) = box17503_5_gram1205_run8 := by decide +kernel

private def box17503_5_gram1205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1205_run8.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285))).map Grid.toRows)
private def box17503_5_gram1205_run16 : Option (Grid 11) := box17503_5_gram1205_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1205_run16_eq : (box17503_5_gram1205_run8.bind (run row17503Orientation.signs 8 0x9052504292a890a84298a2859285a943954382a093a8a285)) = box17503_5_gram1205_run16 := by decide +kernel

private def box17503_5_gram1205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1205_run16.bind (run row17503Orientation.signs 4 0x9052504292a890a8))).map Grid.toRows)
private def box17503_5_gram1205_run24 : Option (Grid 11) := box17503_5_gram1205_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1205_run24_eq : (box17503_5_gram1205_run16.bind (run row17503Orientation.signs 4 0x9052504292a890a8)) = box17503_5_gram1205_run24 := by decide +kernel

private theorem box17503_5_gram1205_run : box17503_5_gram1204_left.bind (run row17503Orientation.signs 28 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a0818031) = box17503_5_gram1205_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a0818031 box17503_5_gram1205_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a8 box17503_5_gram1205_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504292a890a84298a2859285a943954382a093a8a285 box17503_5_gram1205_run16_eq (box17503_5_gram1205_run24_eq)))

def box17503_5_gram1205 : Tree 11 := .close 28 0x9052504292a890a84298a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a0818031
private theorem box17503_5_gram1205_checked : box17503_5_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1204_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1205_run (by decide +kernel)

private def box17503_5_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1204_right.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a4918384a150a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram1206_run0 : Option (Grid 11) := box17503_5_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1206_run0_eq : (box17503_5_gram1204_right.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a4918384a150a140a1a981a3819381a0818031)) = box17503_5_gram1206_run0 := by decide +kernel

private def box17503_5_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1206_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a49183))).map Grid.toRows)
private def box17503_5_gram1206_run8 : Option (Grid 11) := box17503_5_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1206_run8_eq : (box17503_5_gram1206_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a49183)) = box17503_5_gram1206_run8 := by decide +kernel

private def box17503_5_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1206_run8.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a285))).map Grid.toRows)
private def box17503_5_gram1206_run16 : Option (Grid 11) := box17503_5_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1206_run16_eq : (box17503_5_gram1206_run8.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954354a182a093a8a285)) = box17503_5_gram1206_run16 := by decide +kernel

private def box17503_5_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1206_run16.bind (run row17503Orientation.signs 5 0x84104098905295a892a8))).map Grid.toRows)
private def box17503_5_gram1206_run24 : Option (Grid 11) := box17503_5_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1206_run24_eq : (box17503_5_gram1206_run16.bind (run row17503Orientation.signs 5 0x84104098905295a892a8)) = box17503_5_gram1206_run24 := by decide +kernel

private theorem box17503_5_gram1206_run : box17503_5_gram1204_right.bind (run row17503Orientation.signs 29 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a4918384a150a140a1a981a3819381a0818031) = box17503_5_gram1206_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a4918384a150a140a1a981a3819381a0818031 box17503_5_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a49183 box17503_5_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905295a892a8a2859285a943954354a182a093a8a285 box17503_5_gram1206_run16_eq (box17503_5_gram1206_run24_eq)))

def box17503_5_gram1206 : Tree 11 := .close 29 0x84104098905295a892a8a2859285a943954354a182a093a8a2854381a94182a053a851a850a891a4918384a150a140a1a981a3819381a0818031
private theorem box17503_5_gram1206_checked : box17503_5_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1204_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1206_run (by decide +kernel)

def box17503_5_gram1204 : Tree 11 := .split 3 0xa251903151a8 1 8 (159705755286427) box17503_5_gram1205 box17503_5_gram1206
private theorem box17503_5_gram1204_checked : box17503_5_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1203_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1204_run box17503_5_gram1204_left_eq box17503_5_gram1204_right_eq box17503_5_gram1205_checked box17503_5_gram1206_checked

private def box17503_5_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1203_right.bind (run row17503Orientation.signs 7 0x9183a25151a8918484a193819031))).map Grid.toRows)
private def box17503_5_gram1207_run0 : Option (Grid 11) := box17503_5_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1207_run0_eq : (box17503_5_gram1203_right.bind (run row17503Orientation.signs 7 0x9183a25151a8918484a193819031)) = box17503_5_gram1207_run0 := by decide +kernel

private theorem box17503_5_gram1207_run : box17503_5_gram1203_right.bind (run row17503Orientation.signs 7 0x9183a25151a8918484a193819031) = box17503_5_gram1207_run0 :=
  box17503_5_gram1207_run0_eq

private def box17503_5_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1207_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1207_left : Option (Grid 11) := box17503_5_gram1207_leftRows.map Grid.ofRows
private theorem box17503_5_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1207_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1207_left := by decide +kernel

private def box17503_5_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1207_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1207_right : Option (Grid 11) := box17503_5_gram1207_rightRows.map Grid.ofRows
private theorem box17503_5_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1207_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1207_right := by decide +kernel

private def box17503_5_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1207_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_5_gram1208_run0 : Option (Grid 11) := box17503_5_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1208_run0_eq : (box17503_5_gram1207_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031)) = box17503_5_gram1208_run0 := by decide +kernel

private def box17503_5_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1208_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_5_gram1208_run8 : Option (Grid 11) := box17503_5_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1208_run8_eq : (box17503_5_gram1208_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a8)) = box17503_5_gram1208_run8 := by decide +kernel

private def box17503_5_gram1208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1208_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285))).map Grid.toRows)
private def box17503_5_gram1208_run16 : Option (Grid 11) := box17503_5_gram1208_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1208_run16_eq : (box17503_5_gram1208_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285)) = box17503_5_gram1208_run16 := by decide +kernel

private theorem box17503_5_gram1208_run : box17503_5_gram1207_left.bind (run row17503Orientation.signs 24 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031) = box17503_5_gram1208_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031 box17503_5_gram1208_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a8 box17503_5_gram1208_run8_eq (box17503_5_gram1208_run16_eq))

def box17503_5_gram1208 : Tree 11 := .close 24 0x80944093905293a892a890a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031
private theorem box17503_5_gram1208_checked : box17503_5_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1207_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1208_run (by decide +kernel)

private def box17503_5_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1207_right.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a850a840a1a3814381a0815081a9418031))).map Grid.toRows)
private def box17503_5_gram1209_run0 : Option (Grid 11) := box17503_5_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1209_run0_eq : (box17503_5_gram1207_right.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a850a840a1a3814381a0815081a9418031)) = box17503_5_gram1209_run0 := by decide +kernel

private def box17503_5_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1209_run0.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a8))).map Grid.toRows)
private def box17503_5_gram1209_run8 : Option (Grid 11) := box17503_5_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1209_run8_eq : (box17503_5_gram1209_run0.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a8)) = box17503_5_gram1209_run8 := by decide +kernel

private def box17503_5_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1209_run8.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a1))).map Grid.toRows)
private def box17503_5_gram1209_run16 : Option (Grid 11) := box17503_5_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1209_run16_eq : (box17503_5_gram1209_run8.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954354a1)) = box17503_5_gram1209_run16 := by decide +kernel

private theorem box17503_5_gram1209_run : box17503_5_gram1207_right.bind (run row17503Orientation.signs 24 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a850a840a1a3814381a0815081a9418031) = box17503_5_gram1209_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a850a840a1a3814381a0815081a9418031 box17503_5_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a8 box17503_5_gram1209_run8_eq (box17503_5_gram1209_run16_eq))

def box17503_5_gram1209 : Tree 11 := .close 24 0x80944093905292a8a2859285954354a182a093a890a8a285a94382a093a853a850a840a1a3814381a0815081a9418031
private theorem box17503_5_gram1209_checked : box17503_5_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1207_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1209_run (by decide +kernel)

def box17503_5_gram1207 : Tree 11 := .split 7 0x9183a25151a8918484a193819031 1 8 (159705755286427) box17503_5_gram1208 box17503_5_gram1209
private theorem box17503_5_gram1207_checked : box17503_5_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1203_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1207_run box17503_5_gram1207_left_eq box17503_5_gram1207_right_eq box17503_5_gram1208_checked box17503_5_gram1209_checked

def box17503_5_gram1203 : Tree 11 := .split 3 0x91a49381a041 8 10 (-30814170640722) box17503_5_gram1204 box17503_5_gram1207
private theorem box17503_5_gram1203_checked : box17503_5_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1203_run box17503_5_gram1203_left_eq box17503_5_gram1203_right_eq box17503_5_gram1204_checked box17503_5_gram1207_checked

def box17503_5_gram1195 : Tree 11 := .split 6 0x84a554a151a451a8a0838031 1 10 (158493211937338) box17503_5_gram1196 box17503_5_gram1203
private theorem box17503_5_gram1195_checked : box17503_5_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1194_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1195_run box17503_5_gram1195_left_eq box17503_5_gram1195_right_eq box17503_5_gram1196_checked box17503_5_gram1203_checked

private def box17503_5_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1194_right.bind (run row17503Orientation.signs 7 0x51a454a1938191a451a4918351a8))).map Grid.toRows)
private def box17503_5_gram1210_run0 : Option (Grid 11) := box17503_5_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1210_run0_eq : (box17503_5_gram1194_right.bind (run row17503Orientation.signs 7 0x51a454a1938191a451a4918351a8)) = box17503_5_gram1210_run0 := by decide +kernel

private theorem box17503_5_gram1210_run : box17503_5_gram1194_right.bind (run row17503Orientation.signs 7 0x51a454a1938191a451a4918351a8) = box17503_5_gram1210_run0 :=
  box17503_5_gram1210_run0_eq

private def box17503_5_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1210_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1210_left : Option (Grid 11) := box17503_5_gram1210_leftRows.map Grid.ofRows
private theorem box17503_5_gram1210_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1210_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1210_left := by decide +kernel

private def box17503_5_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1210_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1210_right : Option (Grid 11) := box17503_5_gram1210_rightRows.map Grid.ofRows
private theorem box17503_5_gram1210_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1210_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1210_right := by decide +kernel

private def box17503_5_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1210_left.bind (run row17503Orientation.signs 3 0x84a184a554a1))).map Grid.toRows)
private def box17503_5_gram1211_run0 : Option (Grid 11) := box17503_5_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1211_run0_eq : (box17503_5_gram1210_left.bind (run row17503Orientation.signs 3 0x84a184a554a1)) = box17503_5_gram1211_run0 := by decide +kernel

private theorem box17503_5_gram1211_run : box17503_5_gram1210_left.bind (run row17503Orientation.signs 3 0x84a184a554a1) = box17503_5_gram1211_run0 :=
  box17503_5_gram1211_run0_eq

private def box17503_5_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1211_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1211_left : Option (Grid 11) := box17503_5_gram1211_leftRows.map Grid.ofRows
private theorem box17503_5_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1211_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1211_left := by decide +kernel

private def box17503_5_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1211_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1211_right : Option (Grid 11) := box17503_5_gram1211_rightRows.map Grid.ofRows
private theorem box17503_5_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1211_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1211_right := by decide +kernel

private def box17503_5_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1211_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918354a193a851a454a1a251a94153a851a891a49183a941))).map Grid.toRows)
private def box17503_5_gram1212_run0 : Option (Grid 11) := box17503_5_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1212_run0_eq : (box17503_5_gram1211_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918354a193a851a454a1a251a94153a851a891a49183a941)) = box17503_5_gram1212_run0 := by decide +kernel

private def box17503_5_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1212_run0.bind (run row17503Orientation.signs 7 0x93a8a94191a4918354a193a851a4))).map Grid.toRows)
private def box17503_5_gram1212_run8 : Option (Grid 11) := box17503_5_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1212_run8_eq : (box17503_5_gram1212_run0.bind (run row17503Orientation.signs 7 0x93a8a94191a4918354a193a851a4)) = box17503_5_gram1212_run8 := by decide +kernel

private theorem box17503_5_gram1212_run : box17503_5_gram1211_left.bind (run row17503Orientation.signs 15 0x93a8a94191a4918354a193a851a454a1a251a94153a851a891a49183a941) = box17503_5_gram1212_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a94191a4918354a193a851a454a1a251a94153a851a891a49183a941 box17503_5_gram1212_run0_eq (box17503_5_gram1212_run8_eq)

private def box17503_5_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1212_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1212_left : Option (Grid 11) := box17503_5_gram1212_leftRows.map Grid.ofRows
private theorem box17503_5_gram1212_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1212_run8 0 0 1 8 (184433201313025) false = box17503_5_gram1212_left := by decide +kernel

private def box17503_5_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1212_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1212_right : Option (Grid 11) := box17503_5_gram1212_rightRows.map Grid.ofRows
private theorem box17503_5_gram1212_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1212_run8 0 0 1 8 (184433201313025) true = box17503_5_gram1212_right := by decide +kernel

private def box17503_5_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1212_left.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a943954384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_5_gram1213_run0 : Option (Grid 11) := box17503_5_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run0_eq : (box17503_5_gram1212_left.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a943954384a150a140a1a3814381a08190318031)) = box17503_5_gram1213_run0 := by decide +kernel

private def box17503_5_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a9439543))).map Grid.toRows)
private def box17503_5_gram1213_run8 : Option (Grid 11) := box17503_5_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run8_eq : (box17503_5_gram1213_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a9439543)) = box17503_5_gram1213_run8 := by decide +kernel

private def box17503_5_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a94390434381))).map Grid.toRows)
private def box17503_5_gram1213_run16 : Option (Grid 11) := box17503_5_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run16_eq : (box17503_5_gram1213_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a94390434381)) = box17503_5_gram1213_run16 := by decide +kernel

private def box17503_5_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a0))).map Grid.toRows)
private def box17503_5_gram1213_run24 : Option (Grid 11) := box17503_5_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run24_eq : (box17503_5_gram1213_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a0)) = box17503_5_gram1213_run24 := by decide +kernel

private def box17503_5_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a298))).map Grid.toRows)
private def box17503_5_gram1213_run32 : Option (Grid 11) := box17503_5_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run32_eq : (box17503_5_gram1213_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a298)) = box17503_5_gram1213_run32 := by decide +kernel

private def box17503_5_gram1213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941))).map Grid.toRows)
private def box17503_5_gram1213_run40 : Option (Grid 11) := box17503_5_gram1213_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run40_eq : (box17503_5_gram1213_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905254a190a150a140a14251a941)) = box17503_5_gram1213_run40 := by decide +kernel

private def box17503_5_gram1213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1213_run40.bind (run row17503Orientation.signs 3 0x205442935043))).map Grid.toRows)
private def box17503_5_gram1213_run48 : Option (Grid 11) := box17503_5_gram1213_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1213_run48_eq : (box17503_5_gram1213_run40.bind (run row17503Orientation.signs 3 0x205442935043)) = box17503_5_gram1213_run48 := by decide +kernel

private theorem box17503_5_gram1213_run : box17503_5_gram1212_left.bind (run row17503Orientation.signs 51 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a943954384a150a140a1a3814381a08190318031) = box17503_5_gram1213_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a943954384a150a140a1a3814381a08190318031 box17503_5_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a9439543 box17503_5_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a94390434381 box17503_5_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a0 box17503_5_gram1213_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a298 box17503_5_gram1213_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x2054429350435092905254a190a150a140a14251a941 box17503_5_gram1213_run40_eq (box17503_5_gram1213_run48_eq))))))

def box17503_5_gram1213 : Tree 11 := .close 51 0x2054429350435092905254a190a150a140a14251a941a04121a0a9809180324091304310a2984298a09840988295a2859285905282a095a893a8a285928591a4a9439043438182a095a893a853a851a850a8a943954384a150a140a1a3814381a08190318031
private theorem box17503_5_gram1213_checked : box17503_5_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1212_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1213_run (by decide +kernel)

private def box17503_5_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1212_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1214_run0 : Option (Grid 11) := box17503_5_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1214_run0_eq : (box17503_5_gram1212_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8a943954384a1a3814381a08150818031)) = box17503_5_gram1214_run0 := by decide +kernel

private def box17503_5_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1214_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8))).map Grid.toRows)
private def box17503_5_gram1214_run8 : Option (Grid 11) := box17503_5_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1214_run8_eq : (box17503_5_gram1214_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8)) = box17503_5_gram1214_run8 := by decide +kernel

private def box17503_5_gram1214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1214_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3))).map Grid.toRows)
private def box17503_5_gram1214_run16 : Option (Grid 11) := box17503_5_gram1214_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1214_run16_eq : (box17503_5_gram1214_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3)) = box17503_5_gram1214_run16 := by decide +kernel

private def box17503_5_gram1214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1214_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052))).map Grid.toRows)
private def box17503_5_gram1214_run24 : Option (Grid 11) := box17503_5_gram1214_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1214_run24_eq : (box17503_5_gram1214_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29882a58295a251a94191802150913050989052)) = box17503_5_gram1214_run24 := by decide +kernel

private def box17503_5_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1214_run24.bind (run row17503Orientation.signs 6 0x312032a921a993a8a29882a5))).map Grid.toRows)
private def box17503_5_gram1214_run32 : Option (Grid 11) := box17503_5_gram1214_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1214_run32_eq : (box17503_5_gram1214_run24.bind (run row17503Orientation.signs 6 0x312032a921a993a8a29882a5)) = box17503_5_gram1214_run32 := by decide +kernel

private theorem box17503_5_gram1214_run : box17503_5_gram1212_right.bind (run row17503Orientation.signs 38 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8a943954384a1a3814381a08150818031) = box17503_5_gram1214_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8a943954384a1a3814381a08150818031 box17503_5_gram1214_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8 box17503_5_gram1214_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3 box17503_5_gram1214_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a29882a58295a251a94191802150913050989052 box17503_5_gram1214_run24_eq (box17503_5_gram1214_run32_eq))))

def box17503_5_gram1214 : Tree 11 := .close 38 0x312032a921a993a8a29882a58295a251a94191802150913050989052903195a893a892a882a5829591a492a3a9434381a251215095a893a851a850a8a943954384a1a3814381a08150818031
private theorem box17503_5_gram1214_checked : box17503_5_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1212_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1214_run (by decide +kernel)

def box17503_5_gram1212 : Tree 11 := .split 15 0x93a8a94191a4918354a193a851a454a1a251a94153a851a891a49183a941 1 8 (184433201313025) box17503_5_gram1213 box17503_5_gram1214
private theorem box17503_5_gram1212_checked : box17503_5_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1211_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1212_run box17503_5_gram1212_left_eq box17503_5_gram1212_right_eq box17503_5_gram1213_checked box17503_5_gram1214_checked

private def box17503_5_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1211_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94151a4918354a193a8a94151a891a49183))).map Grid.toRows)
private def box17503_5_gram1215_run0 : Option (Grid 11) := box17503_5_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1215_run0_eq : (box17503_5_gram1211_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94151a4918354a193a8a94151a891a49183)) = box17503_5_gram1215_run0 := by decide +kernel

private def box17503_5_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1215_run0.bind (run row17503Orientation.signs 5 0xa25193a851a454a1a941))).map Grid.toRows)
private def box17503_5_gram1215_run8 : Option (Grid 11) := box17503_5_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1215_run8_eq : (box17503_5_gram1215_run0.bind (run row17503Orientation.signs 5 0xa25193a851a454a1a941)) = box17503_5_gram1215_run8 := by decide +kernel

private theorem box17503_5_gram1215_run : box17503_5_gram1211_right.bind (run row17503Orientation.signs 13 0xa25193a851a454a1a94151a4918354a193a8a94151a891a49183) = box17503_5_gram1215_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25193a851a454a1a94151a4918354a193a8a94151a891a49183 box17503_5_gram1215_run0_eq (box17503_5_gram1215_run8_eq)

private def box17503_5_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1215_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1215_left : Option (Grid 11) := box17503_5_gram1215_leftRows.map Grid.ofRows
private theorem box17503_5_gram1215_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1215_run8 0 0 1 8 (184433201313025) false = box17503_5_gram1215_left := by decide +kernel

private def box17503_5_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1215_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1215_right : Option (Grid 11) := box17503_5_gram1215_rightRows.map Grid.ofRows
private theorem box17503_5_gram1215_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1215_run8 0 0 1 8 (184433201313025) true = box17503_5_gram1215_right := by decide +kernel

private def box17503_5_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1215_left.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_5_gram1216_run0 : Option (Grid 11) := box17503_5_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1216_run0_eq : (box17503_5_gram1215_left.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031)) = box17503_5_gram1216_run0 := by decide +kernel

private def box17503_5_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1216_run0.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a943))).map Grid.toRows)
private def box17503_5_gram1216_run8 : Option (Grid 11) := box17503_5_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1216_run8_eq : (box17503_5_gram1216_run0.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a943)) = box17503_5_gram1216_run8 := by decide +kernel

private def box17503_5_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1216_run8.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493))).map Grid.toRows)
private def box17503_5_gram1216_run16 : Option (Grid 11) := box17503_5_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1216_run16_eq : (box17503_5_gram1216_run8.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493)) = box17503_5_gram1216_run16 := by decide +kernel

private def box17503_5_gram1216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1216_run16.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a8928584939543))).map Grid.toRows)
private def box17503_5_gram1216_run24 : Option (Grid 11) := box17503_5_gram1216_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1216_run24_eq : (box17503_5_gram1216_run16.bind (run row17503Orientation.signs 8 0xa943a341a98043804310409884939052438193a8928584939543)) = box17503_5_gram1216_run24 := by decide +kernel

private def box17503_5_gram1216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1216_run24.bind (run row17503Orientation.signs 5 0xa943a341a98043804310))).map Grid.toRows)
private def box17503_5_gram1216_run32 : Option (Grid 11) := box17503_5_gram1216_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1216_run32_eq : (box17503_5_gram1216_run24.bind (run row17503Orientation.signs 5 0xa943a341a98043804310)) = box17503_5_gram1216_run32 := by decide +kernel

private theorem box17503_5_gram1216_run : box17503_5_gram1215_left.bind (run row17503Orientation.signs 37 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031) = box17503_5_gram1216_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031 box17503_5_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a943 box17503_5_gram1216_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493 box17503_5_gram1216_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa943a341a98043804310409884939052438193a8928584939543 box17503_5_gram1216_run24_eq (box17503_5_gram1216_run32_eq))))

def box17503_5_gram1216 : Tree 11 := .close 37 0xa943a341a98043804310409884939052438193a892858493954354a14381a94182a0a28551a491848493918354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_5_gram1216_checked : box17503_5_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1215_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1216_run (by decide +kernel)

private def box17503_5_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1215_right.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_5_gram1217_run0 : Option (Grid 11) := box17503_5_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run0_eq : (box17503_5_gram1215_right.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a94384a140a1a3814381a081508190318031)) = box17503_5_gram1217_run0 := by decide +kernel

private def box17503_5_gram1217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1217_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a943))).map Grid.toRows)
private def box17503_5_gram1217_run8 : Option (Grid 11) := box17503_5_gram1217_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run8_eq : (box17503_5_gram1217_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a943)) = box17503_5_gram1217_run8 := by decide +kernel

private def box17503_5_gram1217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1217_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a941))).map Grid.toRows)
private def box17503_5_gram1217_run16 : Option (Grid 11) := box17503_5_gram1217_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run16_eq : (box17503_5_gram1217_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a941)) = box17503_5_gram1217_run16 := by decide +kernel

private def box17503_5_gram1217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1217_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a89285))).map Grid.toRows)
private def box17503_5_gram1217_run24 : Option (Grid 11) := box17503_5_gram1217_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run24_eq : (box17503_5_gram1217_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a89285)) = box17503_5_gram1217_run24 := by decide +kernel

private def box17503_5_gram1217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1217_run24.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098))).map Grid.toRows)
private def box17503_5_gram1217_run32 : Option (Grid 11) := box17503_5_gram1217_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run32_eq : (box17503_5_gram1217_run24.bind (run row17503Orientation.signs 8 0x80944093905250a140a1a04195208410431095a893a890a85098)) = box17503_5_gram1217_run32 := by decide +kernel

private def box17503_5_gram1217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1217_run32.bind (run row17503Orientation.signs 5 0x80944093905250a140a1))).map Grid.toRows)
private def box17503_5_gram1217_run40 : Option (Grid 11) := box17503_5_gram1217_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1217_run40_eq : (box17503_5_gram1217_run32.bind (run row17503Orientation.signs 5 0x80944093905250a140a1)) = box17503_5_gram1217_run40 := by decide +kernel

private theorem box17503_5_gram1217_run : box17503_5_gram1215_right.bind (run row17503Orientation.signs 45 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a94384a140a1a3814381a081508190318031) = box17503_5_gram1217_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a94384a140a1a3814381a081508190318031 box17503_5_gram1217_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a943 box17503_5_gram1217_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a941 box17503_5_gram1217_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a89285 box17503_5_gram1217_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905250a140a1a04195208410431095a893a890a85098 box17503_5_gram1217_run32_eq (box17503_5_gram1217_run40_eq)))))

def box17503_5_gram1217 : Tree 11 := .close 45 0x80944093905250a140a1a04195208410431095a893a890a85098409892859052a941503182a095a8928591a451a484939183954354a1a251a94182a093a853a851a850a891a49183a94384a140a1a3814381a081508190318031
private theorem box17503_5_gram1217_checked : box17503_5_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1215_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1217_run (by decide +kernel)

def box17503_5_gram1215 : Tree 11 := .split 13 0xa25193a851a454a1a94151a4918354a193a8a94151a891a49183 1 8 (184433201313025) box17503_5_gram1216 box17503_5_gram1217
private theorem box17503_5_gram1215_checked : box17503_5_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1211_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1215_run box17503_5_gram1215_left_eq box17503_5_gram1215_right_eq box17503_5_gram1216_checked box17503_5_gram1217_checked

def box17503_5_gram1211 : Tree 11 := .split 3 0x84a184a554a1 8 10 (-30814170640722) box17503_5_gram1212 box17503_5_gram1215
private theorem box17503_5_gram1211_checked : box17503_5_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1210_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1211_run box17503_5_gram1211_left_eq box17503_5_gram1211_right_eq box17503_5_gram1212_checked box17503_5_gram1215_checked

private def box17503_5_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1210_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a851a4918354a1a371))).map Grid.toRows)
private def box17503_5_gram1218_run0 : Option (Grid 11) := box17503_5_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1218_run0_eq : (box17503_5_gram1210_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a851a4918354a1a371)) = box17503_5_gram1218_run0 := by decide +kernel

private theorem box17503_5_gram1218_run : box17503_5_gram1210_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a851a4918354a1a371) = box17503_5_gram1218_run0 :=
  box17503_5_gram1218_run0_eq

private def box17503_5_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1218_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1218_left : Option (Grid 11) := box17503_5_gram1218_leftRows.map Grid.ofRows
private theorem box17503_5_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1218_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1218_left := by decide +kernel

private def box17503_5_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1218_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1218_right : Option (Grid 11) := box17503_5_gram1218_rightRows.map Grid.ofRows
private theorem box17503_5_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1218_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1218_right := by decide +kernel

private def box17503_5_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1218_left.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a9419183954354a1438193a853a851a891a484a1a941))).map Grid.toRows)
private def box17503_5_gram1219_run0 : Option (Grid 11) := box17503_5_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1219_run0_eq : (box17503_5_gram1218_left.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a9419183954354a1438193a853a851a891a484a1a941)) = box17503_5_gram1219_run0 := by decide +kernel

private def box17503_5_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_run0.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a94191839543))).map Grid.toRows)
private def box17503_5_gram1219_run8 : Option (Grid 11) := box17503_5_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1219_run8_eq : (box17503_5_gram1219_run0.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a94191839543)) = box17503_5_gram1219_run8 := by decide +kernel

private def box17503_5_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_run8.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a49183))).map Grid.toRows)
private def box17503_5_gram1219_run16 : Option (Grid 11) := box17503_5_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1219_run16_eq : (box17503_5_gram1219_run8.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a49183)) = box17503_5_gram1219_run16 := by decide +kernel

private def box17503_5_gram1219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_run16.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a941))).map Grid.toRows)
private def box17503_5_gram1219_run24 : Option (Grid 11) := box17503_5_gram1219_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1219_run24_eq : (box17503_5_gram1219_run16.bind (run row17503Orientation.signs 8 0x95a8a94191a49183a94193a891a4a94191a49183a941)) = box17503_5_gram1219_run24 := by decide +kernel

private def box17503_5_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_run24.bind (run row17503Orientation.signs 3 0x95a8a94191a4))).map Grid.toRows)
private def box17503_5_gram1219_run32 : Option (Grid 11) := box17503_5_gram1219_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1219_run32_eq : (box17503_5_gram1219_run24.bind (run row17503Orientation.signs 3 0x95a8a94191a4)) = box17503_5_gram1219_run32 := by decide +kernel

private theorem box17503_5_gram1219_run : box17503_5_gram1218_left.bind (run row17503Orientation.signs 35 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a9419183954354a1438193a853a851a891a484a1a941) = box17503_5_gram1219_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a9419183954354a1438193a853a851a891a484a1a941 box17503_5_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a94191839543 box17503_5_gram1219_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a49183 box17503_5_gram1219_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x95a8a94191a49183a94193a891a4a94191a49183a941 box17503_5_gram1219_run24_eq (box17503_5_gram1219_run32_eq))))

private def box17503_5_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1219_run32 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1219_left : Option (Grid 11) := box17503_5_gram1219_leftRows.map Grid.ofRows
private theorem box17503_5_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1219_run32 0 0 1 8 (184433201313025) false = box17503_5_gram1219_left := by decide +kernel

private def box17503_5_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1219_run32 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1219_right : Option (Grid 11) := box17503_5_gram1219_rightRows.map Grid.ofRows
private theorem box17503_5_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1219_run32 0 0 1 8 (184433201313025) true = box17503_5_gram1219_right := by decide +kernel

private def box17503_5_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a850a89285a94350a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1220_run0 : Option (Grid 11) := box17503_5_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1220_run0_eq : (box17503_5_gram1219_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a850a89285a94350a1a3814381a0818031)) = box17503_5_gram1220_run0 := by decide +kernel

private def box17503_5_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1220_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a8))).map Grid.toRows)
private def box17503_5_gram1220_run8 : Option (Grid 11) := box17503_5_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1220_run8_eq : (box17503_5_gram1220_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a8)) = box17503_5_gram1220_run8 := by decide +kernel

private def box17503_5_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1220_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a5))).map Grid.toRows)
private def box17503_5_gram1220_run16 : Option (Grid 11) := box17503_5_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1220_run16_eq : (box17503_5_gram1220_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a5)) = box17503_5_gram1220_run16 := by decide +kernel

private def box17503_5_gram1220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1220_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251))).map Grid.toRows)
private def box17503_5_gram1220_run24 : Option (Grid 11) := box17503_5_gram1220_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1220_run24_eq : (box17503_5_gram1220_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251)) = box17503_5_gram1220_run24 := by decide +kernel

private def box17503_5_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1220_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram1220_run32 : Option (Grid 11) := box17503_5_gram1220_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1220_run32_eq : (box17503_5_gram1220_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram1220_run32 := by decide +kernel

private theorem box17503_5_gram1220_run : box17503_5_gram1219_left.bind (run row17503Orientation.signs 33 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a850a89285a94350a1a3814381a0818031) = box17503_5_gram1220_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a850a89285a94350a1a3814381a0818031 box17503_5_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a8 box17503_5_gram1220_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a5 box17503_5_gram1220_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a892a8a29882a591a4a251 box17503_5_gram1220_run24_eq (box17503_5_gram1220_run32_eq))))

def box17503_5_gram1220 : Tree 11 := .close 33 0x321032a921a993a892a8a29882a591a4a251a941918091302130321092a832a882a582959052a2519031215095a893a851a850a89285a94350a1a3814381a0818031
private theorem box17503_5_gram1220_checked : box17503_5_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1219_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1220_run (by decide +kernel)

private def box17503_5_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1219_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a293a9434381a251215093a8a94384a1a38143815081))).map Grid.toRows)
private def box17503_5_gram1221_run0 : Option (Grid 11) := box17503_5_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1221_run0_eq : (box17503_5_gram1219_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a293a9434381a251215093a8a94384a1a38143815081)) = box17503_5_gram1221_run0 := by decide +kernel

private def box17503_5_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1221_run0.bind (run row17503Orientation.signs 7 0x312032a993a821a5a293a9434381))).map Grid.toRows)
private def box17503_5_gram1221_run8 : Option (Grid 11) := box17503_5_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1221_run8_eq : (box17503_5_gram1221_run0.bind (run row17503Orientation.signs 7 0x312032a993a821a5a293a9434381)) = box17503_5_gram1221_run8 := by decide +kernel

private theorem box17503_5_gram1221_run : box17503_5_gram1219_right.bind (run row17503Orientation.signs 15 0x312032a993a821a5a293a9434381a251215093a8a94384a1a38143815081) = box17503_5_gram1221_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a993a821a5a293a9434381a251215093a8a94384a1a38143815081 box17503_5_gram1221_run0_eq (box17503_5_gram1221_run8_eq)

def box17503_5_gram1221 : Tree 11 := .close 15 0x312032a993a821a5a293a9434381a251215093a8a94384a1a38143815081
private theorem box17503_5_gram1221_checked : box17503_5_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1219_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1221_run (by decide +kernel)

def box17503_5_gram1219 : Tree 11 := .split 35 0x95a8a94191a49183a94193a891a4a94191a49183a94193a884a582a591a4a251a94191a4918393a8a94191a4918393a8a9419183954354a1438193a853a851a891a484a1a941 1 8 (184433201313025) box17503_5_gram1220 box17503_5_gram1221
private theorem box17503_5_gram1219_checked : box17503_5_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1218_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1219_run box17503_5_gram1219_left_eq box17503_5_gram1219_right_eq box17503_5_gram1220_checked box17503_5_gram1221_checked

private def box17503_5_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1218_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a851a454a151a8a941))).map Grid.toRows)
private def box17503_5_gram1222_run0 : Option (Grid 11) := box17503_5_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1222_run0_eq : (box17503_5_gram1218_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a851a454a151a8a941)) = box17503_5_gram1222_run0 := by decide +kernel

private def box17503_5_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1222_run0.bind (run row17503Orientation.signs 3 0x93a8a251a941))).map Grid.toRows)
private def box17503_5_gram1222_run8 : Option (Grid 11) := box17503_5_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1222_run8_eq : (box17503_5_gram1222_run0.bind (run row17503Orientation.signs 3 0x93a8a251a941)) = box17503_5_gram1222_run8 := by decide +kernel

private theorem box17503_5_gram1222_run : box17503_5_gram1218_right.bind (run row17503Orientation.signs 11 0x93a8a251a94151a4918354a193a851a454a151a8a941) = box17503_5_gram1222_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a251a94151a4918354a193a851a454a151a8a941 box17503_5_gram1222_run0_eq (box17503_5_gram1222_run8_eq)

private def box17503_5_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1222_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1222_left : Option (Grid 11) := box17503_5_gram1222_leftRows.map Grid.ofRows
private theorem box17503_5_gram1222_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1222_run8 0 0 1 8 (184433201313025) false = box17503_5_gram1222_left := by decide +kernel

private def box17503_5_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1222_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1222_right : Option (Grid 11) := box17503_5_gram1222_rightRows.map Grid.ofRows
private theorem box17503_5_gram1222_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1222_run8 0 0 1 8 (184433201313025) true = box17503_5_gram1222_right := by decide +kernel

private def box17503_5_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1222_left.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_5_gram1223_run0 : Option (Grid 11) := box17503_5_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run0_eq : (box17503_5_gram1222_left.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031)) = box17503_5_gram1223_run0 := by decide +kernel

private def box17503_5_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run0.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a943))).map Grid.toRows)
private def box17503_5_gram1223_run8 : Option (Grid 11) := box17503_5_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run8_eq : (box17503_5_gram1223_run0.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a943)) = box17503_5_gram1223_run8 := by decide +kernel

private def box17503_5_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run8.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a2939543))).map Grid.toRows)
private def box17503_5_gram1223_run16 : Option (Grid 11) := box17503_5_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run16_eq : (box17503_5_gram1223_run8.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a2939543)) = box17503_5_gram1223_run16 := by decide +kernel

private def box17503_5_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run16.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251))).map Grid.toRows)
private def box17503_5_gram1223_run24 : Option (Grid 11) := box17503_5_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run24_eq : (box17503_5_gram1223_run16.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251)) = box17503_5_gram1223_run24 := by decide +kernel

private def box17503_5_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run24.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a29842984098))).map Grid.toRows)
private def box17503_5_gram1223_run32 : Option (Grid 11) := box17503_5_gram1223_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run32_eq : (box17503_5_gram1223_run24.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a34132909180324021409130431093a890a8a29842984098)) = box17503_5_gram1223_run32 := by decide +kernel

private def box17503_5_gram1223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run32.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a341329091803240))).map Grid.toRows)
private def box17503_5_gram1223_run40 : Option (Grid 11) := box17503_5_gram1223_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run40_eq : (box17503_5_gram1223_run32.bind (run row17503Orientation.signs 8 0x429393a2a2514251a941a341329091803240)) = box17503_5_gram1223_run40 := by decide +kernel

private def box17503_5_gram1223_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1223_run40.bind (run row17503Orientation.signs 1 0x4293))).map Grid.toRows)
private def box17503_5_gram1223_run48 : Option (Grid 11) := box17503_5_gram1223_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1223_run48_eq : (box17503_5_gram1223_run40.bind (run row17503Orientation.signs 1 0x4293)) = box17503_5_gram1223_run48 := by decide +kernel

private theorem box17503_5_gram1223_run : box17503_5_gram1222_left.bind (run row17503Orientation.signs 49 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031) = box17503_5_gram1223_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031 box17503_5_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a943 box17503_5_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a2939543 box17503_5_gram1223_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251 box17503_5_gram1223_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x429393a2a2514251a941a34132909180324021409130431093a890a8a29842984098 box17503_5_gram1223_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x429393a2a2514251a941a341329091803240 box17503_5_gram1223_run40_eq (box17503_5_gram1223_run48_eq))))))

def box17503_5_gram1223 : Tree 11 := .close 49 0x429393a2a2514251a941a34132909180324021409130431093a890a8a298429840988295928591a48493a943905243814251503182a095a8928551a48493a293954354a1a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_5_gram1223_checked : box17503_5_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1222_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1223_run (by decide +kernel)

private def box17503_5_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1222_right.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a49183a943954384a1a381538143815081))).map Grid.toRows)
private def box17503_5_gram1224_run0 : Option (Grid 11) := box17503_5_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1224_run0_eq : (box17503_5_gram1222_right.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a49183a943954384a1a381538143815081)) = box17503_5_gram1224_run0 := by decide +kernel

private def box17503_5_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1224_run0.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a4))).map Grid.toRows)
private def box17503_5_gram1224_run8 : Option (Grid 11) := box17503_5_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1224_run8_eq : (box17503_5_gram1224_run0.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a4)) = box17503_5_gram1224_run8 := by decide +kernel

private def box17503_5_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1224_run8.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a2514251))).map Grid.toRows)
private def box17503_5_gram1224_run16 : Option (Grid 11) := box17503_5_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1224_run16_eq : (box17503_5_gram1224_run8.bind (run row17503Orientation.signs 8 0x9320321093a8329492a3a943905292a14381a2514251)) = box17503_5_gram1224_run16 := by decide +kernel

private def box17503_5_gram1224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1224_run16.bind (run row17503Orientation.signs 3 0x9320321093a8))).map Grid.toRows)
private def box17503_5_gram1224_run24 : Option (Grid 11) := box17503_5_gram1224_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1224_run24_eq : (box17503_5_gram1224_run16.bind (run row17503Orientation.signs 3 0x9320321093a8)) = box17503_5_gram1224_run24 := by decide +kernel

private theorem box17503_5_gram1224_run : box17503_5_gram1222_right.bind (run row17503Orientation.signs 27 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a49183a943954384a1a381538143815081) = box17503_5_gram1224_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a49183a943954384a1a381538143815081 box17503_5_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a4 box17503_5_gram1224_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9320321093a8329492a3a943905292a14381a2514251 box17503_5_gram1224_run16_eq (box17503_5_gram1224_run24_eq)))

def box17503_5_gram1224 : Tree 11 := .close 27 0x9320321093a8329492a3a943905292a14381a251425190315031215095a893a853a851a891a49183a943954384a1a381538143815081
private theorem box17503_5_gram1224_checked : box17503_5_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1222_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1224_run (by decide +kernel)

def box17503_5_gram1222 : Tree 11 := .split 11 0x93a8a251a94151a4918354a193a851a454a151a8a941 1 8 (184433201313025) box17503_5_gram1223 box17503_5_gram1224
private theorem box17503_5_gram1222_checked : box17503_5_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1218_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1222_run box17503_5_gram1222_left_eq box17503_5_gram1222_right_eq box17503_5_gram1223_checked box17503_5_gram1224_checked

def box17503_5_gram1218 : Tree 11 := .split 8 0x84a551a454a151a851a4918354a1a371 8 10 (-30814170640722) box17503_5_gram1219 box17503_5_gram1222
private theorem box17503_5_gram1218_checked : box17503_5_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1210_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1218_run box17503_5_gram1218_left_eq box17503_5_gram1218_right_eq box17503_5_gram1219_checked box17503_5_gram1222_checked

def box17503_5_gram1210 : Tree 11 := .split 7 0x51a454a1938191a451a4918351a8 1 10 (158493211937338) box17503_5_gram1211 box17503_5_gram1218
private theorem box17503_5_gram1210_checked : box17503_5_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1194_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1210_run box17503_5_gram1210_left_eq box17503_5_gram1210_right_eq box17503_5_gram1211_checked box17503_5_gram1218_checked

def box17503_5_gram1194 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram1195 box17503_5_gram1210
theorem box17503_5_gram1194_checked : box17503_5_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1193_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1194_run box17503_5_gram1194_left_eq box17503_5_gram1194_right_eq box17503_5_gram1195_checked box17503_5_gram1210_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
