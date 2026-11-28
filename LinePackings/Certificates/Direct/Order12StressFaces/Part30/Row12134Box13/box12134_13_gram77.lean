module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram33_right.bind (run row12134Orientation.signs 2 0xb39891a4))).map Grid.toRows)
private def box12134_13_gram77_run0 : Option (Grid 12) := box12134_13_gram77_run0Rows.map Grid.ofRows
private theorem box12134_13_gram77_run0_eq : (box12134_13_gram33_right.bind (run row12134Orientation.signs 2 0xb39891a4)) = box12134_13_gram77_run0 := by decide +kernel

private theorem box12134_13_gram77_run : box12134_13_gram33_right.bind (run row12134Orientation.signs 2 0xb39891a4) = box12134_13_gram77_run0 :=
  box12134_13_gram77_run0_eq

private def box12134_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram77_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram77_left : Option (Grid 12) := box12134_13_gram77_leftRows.map Grid.ofRows
private theorem box12134_13_gram77_left_eq : splitChild? row12134Orientation.signs box12134_13_gram77_run0 0 0 3 10 (-73001715535640) false = box12134_13_gram77_left := by decide +kernel

private def box12134_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram77_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram77_right : Option (Grid 12) := box12134_13_gram77_rightRows.map Grid.ofRows
private theorem box12134_13_gram77_right_eq : splitChild? row12134Orientation.signs box12134_13_gram77_run0 0 0 3 10 (-73001715535640) true = box12134_13_gram77_right := by decide +kernel

private def box12134_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram77_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram78_run0 : Option (Grid 12) := box12134_13_gram78_run0Rows.map Grid.ofRows
private theorem box12134_13_gram78_run0_eq : (box12134_13_gram77_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram78_run0 := by decide +kernel

private theorem box12134_13_gram78_run : box12134_13_gram77_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram78_run0 :=
  box12134_13_gram78_run0_eq

private def box12134_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram78_run0 0 0 9 10 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram78_left : Option (Grid 12) := box12134_13_gram78_leftRows.map Grid.ofRows
private theorem box12134_13_gram78_left_eq : splitChild? row12134Orientation.signs box12134_13_gram78_run0 0 0 9 10 (163640562402261) false = box12134_13_gram78_left := by decide +kernel

private def box12134_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram78_run0 0 0 9 10 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram78_right : Option (Grid 12) := box12134_13_gram78_rightRows.map Grid.ofRows
private theorem box12134_13_gram78_right_eq : splitChild? row12134Orientation.signs box12134_13_gram78_run0 0 0 9 10 (163640562402261) true = box12134_13_gram78_right := by decide +kernel

private def box12134_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_13_gram79_run0 : Option (Grid 12) := box12134_13_gram79_run0Rows.map Grid.ofRows
private theorem box12134_13_gram79_run0_eq : (box12134_13_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_13_gram79_run0 := by decide +kernel

private theorem box12134_13_gram79_run : box12134_13_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_13_gram79_run0 :=
  box12134_13_gram79_run0_eq

private def box12134_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram79_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram79_left : Option (Grid 12) := box12134_13_gram79_leftRows.map Grid.ofRows
private theorem box12134_13_gram79_left_eq : splitChild? row12134Orientation.signs box12134_13_gram79_run0 0 0 3 9 (73001715535639) false = box12134_13_gram79_left := by decide +kernel

private def box12134_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram79_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram79_right : Option (Grid 12) := box12134_13_gram79_rightRows.map Grid.ofRows
private theorem box12134_13_gram79_right_eq : splitChild? row12134Orientation.signs box12134_13_gram79_run0 0 0 3 9 (73001715535639) true = box12134_13_gram79_right := by decide +kernel

private def box12134_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram79_left.bind (run row12134Orientation.signs 5 0x43bab39443bab39443ba))).map Grid.toRows)
private def box12134_13_gram80_run0 : Option (Grid 12) := box12134_13_gram80_run0Rows.map Grid.ofRows
private theorem box12134_13_gram80_run0_eq : (box12134_13_gram79_left.bind (run row12134Orientation.signs 5 0x43bab39443bab39443ba)) = box12134_13_gram80_run0 := by decide +kernel

private theorem box12134_13_gram80_run : box12134_13_gram79_left.bind (run row12134Orientation.signs 5 0x43bab39443bab39443ba) = box12134_13_gram80_run0 :=
  box12134_13_gram80_run0_eq

private def box12134_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram80_run0 0 0 3 9 (50342003818983) false).map Grid.toRows)
private def box12134_13_gram80_left : Option (Grid 12) := box12134_13_gram80_leftRows.map Grid.ofRows
private theorem box12134_13_gram80_left_eq : splitChild? row12134Orientation.signs box12134_13_gram80_run0 0 0 3 9 (50342003818983) false = box12134_13_gram80_left := by decide +kernel

private def box12134_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram80_run0 0 0 3 9 (50342003818983) true).map Grid.toRows)
private def box12134_13_gram80_right : Option (Grid 12) := box12134_13_gram80_rightRows.map Grid.ofRows
private theorem box12134_13_gram80_right_eq : splitChild? row12134Orientation.signs box12134_13_gram80_run0 0 0 3 9 (50342003818983) true = box12134_13_gram80_right := by decide +kernel

private def box12134_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram80_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893))).map Grid.toRows)
private def box12134_13_gram81_run0 : Option (Grid 12) := box12134_13_gram81_run0Rows.map Grid.ofRows
private theorem box12134_13_gram81_run0_eq : (box12134_13_gram80_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893)) = box12134_13_gram81_run0 := by decide +kernel

private theorem box12134_13_gram81_run : box12134_13_gram80_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893) = box12134_13_gram81_run0 :=
  box12134_13_gram81_run0_eq

def box12134_13_gram81 : Tree 12 := .close 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893
private theorem box12134_13_gram81_checked : box12134_13_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram81_run (by decide +kernel)

private def box12134_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram80_right.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394))).map Grid.toRows)
private def box12134_13_gram82_run0 : Option (Grid 12) := box12134_13_gram82_run0Rows.map Grid.ofRows
private theorem box12134_13_gram82_run0_eq : (box12134_13_gram80_right.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394)) = box12134_13_gram82_run0 := by decide +kernel

private theorem box12134_13_gram82_run : box12134_13_gram80_right.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394) = box12134_13_gram82_run0 :=
  box12134_13_gram82_run0_eq

private def box12134_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram82_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram82_left : Option (Grid 12) := box12134_13_gram82_leftRows.map Grid.ofRows
private theorem box12134_13_gram82_left_eq : splitChild? row12134Orientation.signs box12134_13_gram82_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram82_left := by decide +kernel

private def box12134_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram82_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram82_right : Option (Grid 12) := box12134_13_gram82_rightRows.map Grid.ofRows
private theorem box12134_13_gram82_right_eq : splitChild? row12134Orientation.signs box12134_13_gram82_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram82_right := by decide +kernel

private def box12134_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram82_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893))).map Grid.toRows)
private def box12134_13_gram83_run0 : Option (Grid 12) := box12134_13_gram83_run0Rows.map Grid.ofRows
private theorem box12134_13_gram83_run0_eq : (box12134_13_gram82_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893)) = box12134_13_gram83_run0 := by decide +kernel

private theorem box12134_13_gram83_run : box12134_13_gram82_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893) = box12134_13_gram83_run0 :=
  box12134_13_gram83_run0_eq

def box12134_13_gram83 : Tree 12 := .close 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893
private theorem box12134_13_gram83_checked : box12134_13_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram83_run (by decide +kernel)

private def box12134_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram82_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893))).map Grid.toRows)
private def box12134_13_gram84_run0 : Option (Grid 12) := box12134_13_gram84_run0Rows.map Grid.ofRows
private theorem box12134_13_gram84_run0_eq : (box12134_13_gram82_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893)) = box12134_13_gram84_run0 := by decide +kernel

private theorem box12134_13_gram84_run : box12134_13_gram82_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893) = box12134_13_gram84_run0 :=
  box12134_13_gram84_run0_eq

def box12134_13_gram84 : Tree 12 := .close 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893
private theorem box12134_13_gram84_checked : box12134_13_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram84_run (by decide +kernel)

def box12134_13_gram82 : Tree 12 := .split 6 0x43bab39443bab39443bab394 3 10 (-95661427252296) box12134_13_gram83 box12134_13_gram84
private theorem box12134_13_gram82_checked : box12134_13_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram82_run box12134_13_gram82_left_eq box12134_13_gram82_right_eq box12134_13_gram83_checked box12134_13_gram84_checked

def box12134_13_gram80 : Tree 12 := .split 5 0x43bab39443bab39443ba 3 9 (50342003818983) box12134_13_gram81 box12134_13_gram82
private theorem box12134_13_gram80_checked : box12134_13_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram80_run box12134_13_gram80_left_eq box12134_13_gram80_right_eq box12134_13_gram81_checked box12134_13_gram82_checked

private theorem box12134_13_gram85_run : box12134_13_gram79_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram79_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram79_right

private def box12134_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram79_right 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram85_left : Option (Grid 12) := box12134_13_gram85_leftRows.map Grid.ofRows
private theorem box12134_13_gram85_left_eq : splitChild? row12134Orientation.signs box12134_13_gram79_right 0 0 3 9 (95661427252294) false = box12134_13_gram85_left := by decide +kernel

private def box12134_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram79_right 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram85_right : Option (Grid 12) := box12134_13_gram85_rightRows.map Grid.ofRows
private theorem box12134_13_gram85_right_eq : splitChild? row12134Orientation.signs box12134_13_gram79_right 0 0 3 9 (95661427252294) true = box12134_13_gram85_right := by decide +kernel

private theorem box12134_13_gram86_run : box12134_13_gram85_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram85_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram85_left

private def box12134_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram85_left 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram86_left : Option (Grid 12) := box12134_13_gram86_leftRows.map Grid.ofRows
private theorem box12134_13_gram86_left_eq : splitChild? row12134Orientation.signs box12134_13_gram85_left 0 0 3 10 (-95661427252296) false = box12134_13_gram86_left := by decide +kernel

private def box12134_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram85_left 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram86_right : Option (Grid 12) := box12134_13_gram86_rightRows.map Grid.ofRows
private theorem box12134_13_gram86_right_eq : splitChild? row12134Orientation.signs box12134_13_gram85_left 0 0 3 10 (-95661427252296) true = box12134_13_gram86_right := by decide +kernel

private def box12134_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram86_left.bind (run row12134Orientation.signs 15 0xa39797a3978197bab794819397bab794917497bab7949783817387a3a893))).map Grid.toRows)
private def box12134_13_gram87_run0 : Option (Grid 12) := box12134_13_gram87_run0Rows.map Grid.ofRows
private theorem box12134_13_gram87_run0_eq : (box12134_13_gram86_left.bind (run row12134Orientation.signs 15 0xa39797a3978197bab794819397bab794917497bab7949783817387a3a893)) = box12134_13_gram87_run0 := by decide +kernel

private theorem box12134_13_gram87_run : box12134_13_gram86_left.bind (run row12134Orientation.signs 15 0xa39797a3978197bab794819397bab794917497bab7949783817387a3a893) = box12134_13_gram87_run0 :=
  box12134_13_gram87_run0_eq

def box12134_13_gram87 : Tree 12 := .close 15 0xa39797a3978197bab794819397bab794917497bab7949783817387a3a893
private theorem box12134_13_gram87_checked : box12134_13_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram87_run (by decide +kernel)

private def box12134_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram86_right.bind (run row12134Orientation.signs 18 0x304143b943988471b3a7b794b394819397ba43bab794917491a49783a183817387a3a893))).map Grid.toRows)
private def box12134_13_gram88_run0 : Option (Grid 12) := box12134_13_gram88_run0Rows.map Grid.ofRows
private theorem box12134_13_gram88_run0_eq : (box12134_13_gram86_right.bind (run row12134Orientation.signs 18 0x304143b943988471b3a7b794b394819397ba43bab794917491a49783a183817387a3a893)) = box12134_13_gram88_run0 := by decide +kernel

private theorem box12134_13_gram88_run : box12134_13_gram86_right.bind (run row12134Orientation.signs 18 0x304143b943988471b3a7b794b394819397ba43bab794917491a49783a183817387a3a893) = box12134_13_gram88_run0 :=
  box12134_13_gram88_run0_eq

def box12134_13_gram88 : Tree 12 := .close 18 0x304143b943988471b3a7b794b394819397ba43bab794917491a49783a183817387a3a893
private theorem box12134_13_gram88_checked : box12134_13_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram88_run (by decide +kernel)

def box12134_13_gram86 : Tree 12 := .split 0 0x0 3 10 (-95661427252296) box12134_13_gram87 box12134_13_gram88
private theorem box12134_13_gram86_checked : box12134_13_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram86_run box12134_13_gram86_left_eq box12134_13_gram86_right_eq box12134_13_gram87_checked box12134_13_gram88_checked

private def box12134_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram85_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_13_gram89_run0 : Option (Grid 12) := box12134_13_gram89_run0Rows.map Grid.ofRows
private theorem box12134_13_gram89_run0_eq : (box12134_13_gram85_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_13_gram89_run0 := by decide +kernel

private theorem box12134_13_gram89_run : box12134_13_gram85_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_13_gram89_run0 :=
  box12134_13_gram89_run0_eq

private def box12134_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram89_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram89_left : Option (Grid 12) := box12134_13_gram89_leftRows.map Grid.ofRows
private theorem box12134_13_gram89_left_eq : splitChild? row12134Orientation.signs box12134_13_gram89_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram89_left := by decide +kernel

private def box12134_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram89_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram89_right : Option (Grid 12) := box12134_13_gram89_rightRows.map Grid.ofRows
private theorem box12134_13_gram89_right_eq : splitChild? row12134Orientation.signs box12134_13_gram89_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram89_right := by decide +kernel

private def box12134_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram89_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893))).map Grid.toRows)
private def box12134_13_gram90_run0 : Option (Grid 12) := box12134_13_gram90_run0Rows.map Grid.ofRows
private theorem box12134_13_gram90_run0_eq : (box12134_13_gram89_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893)) = box12134_13_gram90_run0 := by decide +kernel

private theorem box12134_13_gram90_run : box12134_13_gram89_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893) = box12134_13_gram90_run0 :=
  box12134_13_gram90_run0_eq

private def box12134_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram90_run0 0 0 9 10 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram90_left : Option (Grid 12) := box12134_13_gram90_leftRows.map Grid.ofRows
private theorem box12134_13_gram90_left_eq : splitChild? row12134Orientation.signs box12134_13_gram90_run0 0 0 9 10 (140980850685605) false = box12134_13_gram90_left := by decide +kernel

private def box12134_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram90_run0 0 0 9 10 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram90_right : Option (Grid 12) := box12134_13_gram90_rightRows.map Grid.ofRows
private theorem box12134_13_gram90_right_eq : splitChild? row12134Orientation.signs box12134_13_gram90_run0 0 0 9 10 (140980850685605) true = box12134_13_gram90_right := by decide +kernel

private def box12134_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram90_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794b394b4a943a9))).map Grid.toRows)
private def box12134_13_gram91_run0 : Option (Grid 12) := box12134_13_gram91_run0Rows.map Grid.ofRows
private theorem box12134_13_gram91_run0_eq : (box12134_13_gram90_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794b394b4a943a9)) = box12134_13_gram91_run0 := by decide +kernel

private theorem box12134_13_gram91_run : box12134_13_gram90_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794b394b4a943a9) = box12134_13_gram91_run0 :=
  box12134_13_gram91_run0_eq

def box12134_13_gram91 : Tree 12 := .close 6 0x43b9b3a7b794b394b4a943a9
private theorem box12134_13_gram91_checked : box12134_13_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram91_run (by decide +kernel)

private def box12134_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram90_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890))).map Grid.toRows)
private def box12134_13_gram92_run0 : Option (Grid 12) := box12134_13_gram92_run0Rows.map Grid.ofRows
private theorem box12134_13_gram92_run0_eq : (box12134_13_gram90_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890)) = box12134_13_gram92_run0 := by decide +kernel

private theorem box12134_13_gram92_run : box12134_13_gram90_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890) = box12134_13_gram92_run0 :=
  box12134_13_gram92_run0_eq

def box12134_13_gram92 : Tree 12 := .close 7 0xa871a83181a7a194918381a0a890
private theorem box12134_13_gram92_checked : box12134_13_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram92_run (by decide +kernel)

def box12134_13_gram90 : Tree 12 := .split 11 0x90a3a093a0739031a194978391837083817387a3a893 9 10 (140980850685605) box12134_13_gram91 box12134_13_gram92
private theorem box12134_13_gram90_checked : box12134_13_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram90_run box12134_13_gram90_left_eq box12134_13_gram90_right_eq box12134_13_gram91_checked box12134_13_gram92_checked

private def box12134_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram89_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893))).map Grid.toRows)
private def box12134_13_gram93_run0 : Option (Grid 12) := box12134_13_gram93_run0Rows.map Grid.ofRows
private theorem box12134_13_gram93_run0_eq : (box12134_13_gram89_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893)) = box12134_13_gram93_run0 := by decide +kernel

private theorem box12134_13_gram93_run : box12134_13_gram89_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893) = box12134_13_gram93_run0 :=
  box12134_13_gram93_run0_eq

private def box12134_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram93_run0 0 0 9 10 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram93_left : Option (Grid 12) := box12134_13_gram93_leftRows.map Grid.ofRows
private theorem box12134_13_gram93_left_eq : splitChild? row12134Orientation.signs box12134_13_gram93_run0 0 0 9 10 (140980850685605) false = box12134_13_gram93_left := by decide +kernel

private def box12134_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram93_run0 0 0 9 10 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram93_right : Option (Grid 12) := box12134_13_gram93_rightRows.map Grid.ofRows
private theorem box12134_13_gram93_right_eq : splitChild? row12134Orientation.signs box12134_13_gram93_run0 0 0 9 10 (140980850685605) true = box12134_13_gram93_right := by decide +kernel

private def box12134_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram93_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b39497ba43bab4a943a9))).map Grid.toRows)
private def box12134_13_gram94_run0 : Option (Grid 12) := box12134_13_gram94_run0Rows.map Grid.ofRows
private theorem box12134_13_gram94_run0_eq : (box12134_13_gram93_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b39497ba43bab4a943a9)) = box12134_13_gram94_run0 := by decide +kernel

private theorem box12134_13_gram94_run : box12134_13_gram93_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b39497ba43bab4a943a9) = box12134_13_gram94_run0 :=
  box12134_13_gram94_run0_eq

def box12134_13_gram94 : Tree 12 := .close 8 0x43b9b3a7b794b39497ba43bab4a943a9
private theorem box12134_13_gram94_checked : box12134_13_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram94_run (by decide +kernel)

private def box12134_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram93_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a397839183817391a4a19487a3a893))).map Grid.toRows)
private def box12134_13_gram95_run0 : Option (Grid 12) := box12134_13_gram95_run0Rows.map Grid.ofRows
private theorem box12134_13_gram95_run0_eq : (box12134_13_gram93_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a397839183817391a4a19487a3a893)) = box12134_13_gram95_run0 := by decide +kernel

private theorem box12134_13_gram95_run : box12134_13_gram93_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a397839183817391a4a19487a3a893) = box12134_13_gram95_run0 :=
  box12134_13_gram95_run0_eq

def box12134_13_gram95 : Tree 12 := .close 12 0x319881a7a194917481a397839183817391a4a19487a3a893
private theorem box12134_13_gram95_checked : box12134_13_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram95_run (by decide +kernel)

def box12134_13_gram93 : Tree 12 := .split 5 0x97839183817387a3a893 9 10 (140980850685605) box12134_13_gram94 box12134_13_gram95
private theorem box12134_13_gram93_checked : box12134_13_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram93_run box12134_13_gram93_left_eq box12134_13_gram93_right_eq box12134_13_gram94_checked box12134_13_gram95_checked

def box12134_13_gram89 : Tree 12 := .split 1 0x8193 3 10 (-95661427252296) box12134_13_gram90 box12134_13_gram93
private theorem box12134_13_gram89_checked : box12134_13_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram89_run box12134_13_gram89_left_eq box12134_13_gram89_right_eq box12134_13_gram90_checked box12134_13_gram93_checked

def box12134_13_gram85 : Tree 12 := .split 0 0x0 3 9 (95661427252294) box12134_13_gram86 box12134_13_gram89
private theorem box12134_13_gram85_checked : box12134_13_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram85_run box12134_13_gram85_left_eq box12134_13_gram85_right_eq box12134_13_gram86_checked box12134_13_gram89_checked

def box12134_13_gram79 : Tree 12 := .split 2 0x97bab4a9 3 9 (73001715535639) box12134_13_gram80 box12134_13_gram85
private theorem box12134_13_gram79_checked : box12134_13_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram79_run box12134_13_gram79_left_eq box12134_13_gram79_right_eq box12134_13_gram80_checked box12134_13_gram85_checked

private def box12134_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram78_right.bind (run row12134Orientation.signs 13 0xa0959580903191a89174817397ba97a887a3a89595a491a4a194))).map Grid.toRows)
private def box12134_13_gram96_run0 : Option (Grid 12) := box12134_13_gram96_run0Rows.map Grid.ofRows
private theorem box12134_13_gram96_run0_eq : (box12134_13_gram78_right.bind (run row12134Orientation.signs 13 0xa0959580903191a89174817397ba97a887a3a89595a491a4a194)) = box12134_13_gram96_run0 := by decide +kernel

private theorem box12134_13_gram96_run : box12134_13_gram78_right.bind (run row12134Orientation.signs 13 0xa0959580903191a89174817397ba97a887a3a89595a491a4a194) = box12134_13_gram96_run0 :=
  box12134_13_gram96_run0_eq

def box12134_13_gram96 : Tree 12 := .close 13 0xa0959580903191a89174817397ba97a887a3a89595a491a4a194
private theorem box12134_13_gram96_checked : box12134_13_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram96_run (by decide +kernel)

def box12134_13_gram78 : Tree 12 := .split 1 0xb3a7 9 10 (163640562402261) box12134_13_gram79 box12134_13_gram96
private theorem box12134_13_gram78_checked : box12134_13_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram78_run box12134_13_gram78_left_eq box12134_13_gram78_right_eq box12134_13_gram79_checked box12134_13_gram96_checked

private theorem box12134_13_gram97_run : box12134_13_gram77_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram77_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram77_right

private def box12134_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram77_right 0 0 9 10 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram97_left : Option (Grid 12) := box12134_13_gram97_leftRows.map Grid.ofRows
private theorem box12134_13_gram97_left_eq : splitChild? row12134Orientation.signs box12134_13_gram77_right 0 0 9 10 (163640562402261) false = box12134_13_gram97_left := by decide +kernel

private def box12134_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram77_right 0 0 9 10 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram97_right : Option (Grid 12) := box12134_13_gram97_rightRows.map Grid.ofRows
private theorem box12134_13_gram97_right_eq : splitChild? row12134Orientation.signs box12134_13_gram77_right 0 0 9 10 (163640562402261) true = box12134_13_gram97_right := by decide +kernel

private def box12134_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram97_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram98_run0 : Option (Grid 12) := box12134_13_gram98_run0Rows.map Grid.ofRows
private theorem box12134_13_gram98_run0_eq : (box12134_13_gram97_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram98_run0 := by decide +kernel

private theorem box12134_13_gram98_run : box12134_13_gram97_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram98_run0 :=
  box12134_13_gram98_run0_eq

private def box12134_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram98_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram98_left : Option (Grid 12) := box12134_13_gram98_leftRows.map Grid.ofRows
private theorem box12134_13_gram98_left_eq : splitChild? row12134Orientation.signs box12134_13_gram98_run0 0 0 3 9 (73001715535639) false = box12134_13_gram98_left := by decide +kernel

private def box12134_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram98_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram98_right : Option (Grid 12) := box12134_13_gram98_rightRows.map Grid.ofRows
private theorem box12134_13_gram98_right_eq : splitChild? row12134Orientation.signs box12134_13_gram98_run0 0 0 3 9 (73001715535639) true = box12134_13_gram98_right := by decide +kernel

private def box12134_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram98_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398))).map Grid.toRows)
private def box12134_13_gram99_run0 : Option (Grid 12) := box12134_13_gram99_run0Rows.map Grid.ofRows
private theorem box12134_13_gram99_run0_eq : (box12134_13_gram98_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398)) = box12134_13_gram99_run0 := by decide +kernel

private theorem box12134_13_gram99_run : box12134_13_gram98_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398) = box12134_13_gram99_run0 :=
  box12134_13_gram99_run0_eq

private def box12134_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram99_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram99_left : Option (Grid 12) := box12134_13_gram99_leftRows.map Grid.ofRows
private theorem box12134_13_gram99_left_eq : splitChild? row12134Orientation.signs box12134_13_gram99_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram99_left := by decide +kernel

private def box12134_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram99_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram99_right : Option (Grid 12) := box12134_13_gram99_rightRows.map Grid.ofRows
private theorem box12134_13_gram99_right_eq : splitChild? row12134Orientation.signs box12134_13_gram99_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram99_right := by decide +kernel

private def box12134_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram99_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b39493ba43b9b3a7b765b39475a34310))).map Grid.toRows)
private def box12134_13_gram100_run0 : Option (Grid 12) := box12134_13_gram100_run0Rows.map Grid.ofRows
private theorem box12134_13_gram100_run0_eq : (box12134_13_gram99_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b39493ba43b9b3a7b765b39475a34310)) = box12134_13_gram100_run0 := by decide +kernel

private theorem box12134_13_gram100_run : box12134_13_gram99_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b39493ba43b9b3a7b765b39475a34310) = box12134_13_gram100_run0 :=
  box12134_13_gram100_run0_eq

def box12134_13_gram100 : Tree 12 := .close 10 0xa3b9b3a9b39493ba43b9b3a7b765b39475a34310
private theorem box12134_13_gram100_checked : box12134_13_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram100_run (by decide +kernel)

private def box12134_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram99_right.bind (run row12134Orientation.signs 19 0xa943431093ba43bab4a9a9b34031431043bab4a9b3a9b394a983403143a993a8b3a7a893a983))).map Grid.toRows)
private def box12134_13_gram101_run0 : Option (Grid 12) := box12134_13_gram101_run0Rows.map Grid.ofRows
private theorem box12134_13_gram101_run0_eq : (box12134_13_gram99_right.bind (run row12134Orientation.signs 19 0xa943431093ba43bab4a9a9b34031431043bab4a9b3a9b394a983403143a993a8b3a7a893a983)) = box12134_13_gram101_run0 := by decide +kernel

private theorem box12134_13_gram101_run : box12134_13_gram99_right.bind (run row12134Orientation.signs 19 0xa943431093ba43bab4a9a9b34031431043bab4a9b3a9b394a983403143a993a8b3a7a893a983) = box12134_13_gram101_run0 :=
  box12134_13_gram101_run0_eq

def box12134_13_gram101 : Tree 12 := .close 19 0xa943431093ba43bab4a9a9b34031431043bab4a9b3a9b394a983403143a993a8b3a7a893a983
private theorem box12134_13_gram101_checked : box12134_13_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram101_run (by decide +kernel)

def box12134_13_gram99 : Tree 12 := .split 7 0x4031431040314310403143a95398 3 10 (-50342003818984) box12134_13_gram100 box12134_13_gram101
private theorem box12134_13_gram99_checked : box12134_13_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram99_run box12134_13_gram99_left_eq box12134_13_gram99_right_eq box12134_13_gram100_checked box12134_13_gram101_checked

private def box12134_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram98_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_13_gram102_run0 : Option (Grid 12) := box12134_13_gram102_run0Rows.map Grid.ofRows
private theorem box12134_13_gram102_run0_eq : (box12134_13_gram98_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_13_gram102_run0 := by decide +kernel

private theorem box12134_13_gram102_run : box12134_13_gram98_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_13_gram102_run0 :=
  box12134_13_gram102_run0_eq

private def box12134_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram102_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram102_left : Option (Grid 12) := box12134_13_gram102_leftRows.map Grid.ofRows
private theorem box12134_13_gram102_left_eq : splitChild? row12134Orientation.signs box12134_13_gram102_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram102_left := by decide +kernel

private def box12134_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram102_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram102_right : Option (Grid 12) := box12134_13_gram102_rightRows.map Grid.ofRows
private theorem box12134_13_gram102_right_eq : splitChild? row12134Orientation.signs box12134_13_gram102_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram102_right := by decide +kernel

private theorem box12134_13_gram103_run : box12134_13_gram102_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram102_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram102_left

private def box12134_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram102_left 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram103_left : Option (Grid 12) := box12134_13_gram103_leftRows.map Grid.ofRows
private theorem box12134_13_gram103_left_eq : splitChild? row12134Orientation.signs box12134_13_gram102_left 0 0 3 9 (95661427252294) false = box12134_13_gram103_left := by decide +kernel

private def box12134_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram102_left 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram103_right : Option (Grid 12) := box12134_13_gram103_rightRows.map Grid.ofRows
private theorem box12134_13_gram103_right_eq : splitChild? row12134Orientation.signs box12134_13_gram102_left 0 0 3 9 (95661427252294) true = box12134_13_gram103_right := by decide +kernel

private def box12134_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram103_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b3944310403143a9))).map Grid.toRows)
private def box12134_13_gram104_run0 : Option (Grid 12) := box12134_13_gram104_run0Rows.map Grid.ofRows
private theorem box12134_13_gram104_run0_eq : (box12134_13_gram103_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b3944310403143a9)) = box12134_13_gram104_run0 := by decide +kernel

private theorem box12134_13_gram104_run : box12134_13_gram103_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b3944310403143a9) = box12134_13_gram104_run0 :=
  box12134_13_gram104_run0_eq

def box12134_13_gram104 : Tree 12 := .close 7 0xa3b9b3a9b3a7b3944310403143a9
private theorem box12134_13_gram104_checked : box12134_13_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram104_run (by decide +kernel)

private def box12134_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram103_right.bind (run row12134Orientation.signs 28 0x53987084849384909580431040314310509890a4a093a0734031431090a47084849340314310a0734031431040314310403143a987a3a893))).map Grid.toRows)
private def box12134_13_gram105_run0 : Option (Grid 12) := box12134_13_gram105_run0Rows.map Grid.ofRows
private theorem box12134_13_gram105_run0_eq : (box12134_13_gram103_right.bind (run row12134Orientation.signs 28 0x53987084849384909580431040314310509890a4a093a0734031431090a47084849340314310a0734031431040314310403143a987a3a893)) = box12134_13_gram105_run0 := by decide +kernel

private theorem box12134_13_gram105_run : box12134_13_gram103_right.bind (run row12134Orientation.signs 28 0x53987084849384909580431040314310509890a4a093a0734031431090a47084849340314310a0734031431040314310403143a987a3a893) = box12134_13_gram105_run0 :=
  box12134_13_gram105_run0_eq

private def box12134_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram105_run0 0 0 9 10 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram105_left : Option (Grid 12) := box12134_13_gram105_leftRows.map Grid.ofRows
private theorem box12134_13_gram105_left_eq : splitChild? row12134Orientation.signs box12134_13_gram105_run0 0 0 9 10 (140980850685605) false = box12134_13_gram105_left := by decide +kernel

private def box12134_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram105_run0 0 0 9 10 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram105_right : Option (Grid 12) := box12134_13_gram105_rightRows.map Grid.ofRows
private theorem box12134_13_gram105_right_eq : splitChild? row12134Orientation.signs box12134_13_gram105_run0 0 0 9 10 (140980850685605) true = box12134_13_gram105_right := by decide +kernel

private def box12134_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram105_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394))).map Grid.toRows)
private def box12134_13_gram106_run0 : Option (Grid 12) := box12134_13_gram106_run0Rows.map Grid.ofRows
private theorem box12134_13_gram106_run0_eq : (box12134_13_gram105_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394)) = box12134_13_gram106_run0 := by decide +kernel

private theorem box12134_13_gram106_run : box12134_13_gram105_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394) = box12134_13_gram106_run0 :=
  box12134_13_gram106_run0_eq

def box12134_13_gram106 : Tree 12 := .close 6 0x304143bab4a9b3a9b3a7b394
private theorem box12134_13_gram106_checked : box12134_13_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram106_run (by decide +kernel)

private def box12134_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram105_right.bind (run row12134Orientation.signs 20 0xa09490a3a073403193ba43bab4a9b3a970a8b3a7b765b394a09487a375a390a3a893a093a0734031))).map Grid.toRows)
private def box12134_13_gram107_run0 : Option (Grid 12) := box12134_13_gram107_run0Rows.map Grid.ofRows
private theorem box12134_13_gram107_run0_eq : (box12134_13_gram105_right.bind (run row12134Orientation.signs 20 0xa09490a3a073403193ba43bab4a9b3a970a8b3a7b765b394a09487a375a390a3a893a093a0734031)) = box12134_13_gram107_run0 := by decide +kernel

private theorem box12134_13_gram107_run : box12134_13_gram105_right.bind (run row12134Orientation.signs 20 0xa09490a3a073403193ba43bab4a9b3a970a8b3a7b765b394a09487a375a390a3a893a093a0734031) = box12134_13_gram107_run0 :=
  box12134_13_gram107_run0_eq

def box12134_13_gram107 : Tree 12 := .close 20 0xa09490a3a073403193ba43bab4a9b3a970a8b3a7b765b394a09487a375a390a3a893a093a0734031
private theorem box12134_13_gram107_checked : box12134_13_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram107_run (by decide +kernel)

def box12134_13_gram105 : Tree 12 := .split 28 0x53987084849384909580431040314310509890a4a093a0734031431090a47084849340314310a0734031431040314310403143a987a3a893 9 10 (140980850685605) box12134_13_gram106 box12134_13_gram107
private theorem box12134_13_gram105_checked : box12134_13_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram105_run box12134_13_gram105_left_eq box12134_13_gram105_right_eq box12134_13_gram106_checked box12134_13_gram107_checked

def box12134_13_gram103 : Tree 12 := .split 0 0x0 3 9 (95661427252294) box12134_13_gram104 box12134_13_gram105
private theorem box12134_13_gram103_checked : box12134_13_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram103_run box12134_13_gram103_left_eq box12134_13_gram103_right_eq box12134_13_gram104_checked box12134_13_gram105_checked

private def box12134_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram102_right.bind (run row12134Orientation.signs 20 0xa94343104031431043bab3a9b3a7b394a3944031431040314310b76575a34031431043a940314310))).map Grid.toRows)
private def box12134_13_gram108_run0 : Option (Grid 12) := box12134_13_gram108_run0Rows.map Grid.ofRows
private theorem box12134_13_gram108_run0_eq : (box12134_13_gram102_right.bind (run row12134Orientation.signs 20 0xa94343104031431043bab3a9b3a7b394a3944031431040314310b76575a34031431043a940314310)) = box12134_13_gram108_run0 := by decide +kernel

private theorem box12134_13_gram108_run : box12134_13_gram102_right.bind (run row12134Orientation.signs 20 0xa94343104031431043bab3a9b3a7b394a3944031431040314310b76575a34031431043a940314310) = box12134_13_gram108_run0 :=
  box12134_13_gram108_run0_eq

def box12134_13_gram108 : Tree 12 := .close 20 0xa94343104031431043bab3a9b3a7b394a3944031431040314310b76575a34031431043a940314310
private theorem box12134_13_gram108_checked : box12134_13_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram108_run (by decide +kernel)

def box12134_13_gram102 : Tree 12 := .split 2 0x403143a9 3 10 (-50342003818984) box12134_13_gram103 box12134_13_gram108
private theorem box12134_13_gram102_checked : box12134_13_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram102_run box12134_13_gram102_left_eq box12134_13_gram102_right_eq box12134_13_gram103_checked box12134_13_gram108_checked

def box12134_13_gram98 : Tree 12 := .split 1 0xb4a9 3 9 (73001715535639) box12134_13_gram99 box12134_13_gram102
private theorem box12134_13_gram98_checked : box12134_13_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram98_run box12134_13_gram98_left_eq box12134_13_gram98_right_eq box12134_13_gram99_checked box12134_13_gram102_checked

private def box12134_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram97_right.bind (run row12134Orientation.signs 13 0xa09595805098903195a893a8917497ba97a5a89595a491a4a194))).map Grid.toRows)
private def box12134_13_gram109_run0 : Option (Grid 12) := box12134_13_gram109_run0Rows.map Grid.ofRows
private theorem box12134_13_gram109_run0_eq : (box12134_13_gram97_right.bind (run row12134Orientation.signs 13 0xa09595805098903195a893a8917497ba97a5a89595a491a4a194)) = box12134_13_gram109_run0 := by decide +kernel

private theorem box12134_13_gram109_run : box12134_13_gram97_right.bind (run row12134Orientation.signs 13 0xa09595805098903195a893a8917497ba97a5a89595a491a4a194) = box12134_13_gram109_run0 :=
  box12134_13_gram109_run0_eq

def box12134_13_gram109 : Tree 12 := .close 13 0xa09595805098903195a893a8917497ba97a5a89595a491a4a194
private theorem box12134_13_gram109_checked : box12134_13_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram109_run (by decide +kernel)

def box12134_13_gram97 : Tree 12 := .split 0 0x0 9 10 (163640562402261) box12134_13_gram98 box12134_13_gram109
private theorem box12134_13_gram97_checked : box12134_13_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram97_run box12134_13_gram97_left_eq box12134_13_gram97_right_eq box12134_13_gram98_checked box12134_13_gram109_checked

def box12134_13_gram77 : Tree 12 := .split 2 0xb39891a4 3 10 (-73001715535640) box12134_13_gram78 box12134_13_gram97
theorem box12134_13_gram77_checked : box12134_13_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram77_run box12134_13_gram77_left_eq box12134_13_gram77_right_eq box12134_13_gram78_checked box12134_13_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
