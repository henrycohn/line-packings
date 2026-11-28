module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4))).map Grid.toRows)
private def box12134_7_gram73_run0 : Option (Grid 12) := box12134_7_gram73_run0Rows.map Grid.ofRows
private theorem box12134_7_gram73_run0_eq : (box12134_7_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4)) = box12134_7_gram73_run0 := by decide +kernel

private theorem box12134_7_gram73_run : box12134_7_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4) = box12134_7_gram73_run0 :=
  box12134_7_gram73_run0_eq

private def box12134_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram73_run0 0 0 3 9 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram73_left : Option (Grid 12) := box12134_7_gram73_leftRows.map Grid.ofRows
private theorem box12134_7_gram73_left_eq : splitChild? row12134Orientation.signs box12134_7_gram73_run0 0 0 3 9 (67545793703079) false = box12134_7_gram73_left := by decide +kernel

private def box12134_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram73_run0 0 0 3 9 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram73_right : Option (Grid 12) := box12134_7_gram73_rightRows.map Grid.ofRows
private theorem box12134_7_gram73_right_eq : splitChild? row12134Orientation.signs box12134_7_gram73_run0 0 0 3 9 (67545793703079) true = box12134_7_gram73_right := by decide +kernel

private def box12134_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram73_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_7_gram74_run0 : Option (Grid 12) := box12134_7_gram74_run0Rows.map Grid.ofRows
private theorem box12134_7_gram74_run0_eq : (box12134_7_gram73_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_7_gram74_run0 := by decide +kernel

private theorem box12134_7_gram74_run : box12134_7_gram73_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_7_gram74_run0 :=
  box12134_7_gram74_run0_eq

private def box12134_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram74_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram74_left : Option (Grid 12) := box12134_7_gram74_leftRows.map Grid.ofRows
private theorem box12134_7_gram74_left_eq : splitChild? row12134Orientation.signs box12134_7_gram74_run0 0 0 3 10 (-67545793703079) false = box12134_7_gram74_left := by decide +kernel

private def box12134_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram74_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram74_right : Option (Grid 12) := box12134_7_gram74_rightRows.map Grid.ofRows
private theorem box12134_7_gram74_right_eq : splitChild? row12134Orientation.signs box12134_7_gram74_run0 0 0 3 10 (-67545793703079) true = box12134_7_gram74_right := by decide +kernel

private def box12134_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram75_run0 : Option (Grid 12) := box12134_7_gram75_run0Rows.map Grid.ofRows
private theorem box12134_7_gram75_run0_eq : (box12134_7_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram75_run0 := by decide +kernel

private theorem box12134_7_gram75_run : box12134_7_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram75_run0 :=
  box12134_7_gram75_run0_eq

private def box12134_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram75_run0 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram75_left : Option (Grid 12) := box12134_7_gram75_leftRows.map Grid.ofRows
private theorem box12134_7_gram75_left_eq : splitChild? row12134Orientation.signs box12134_7_gram75_run0 0 0 9 10 (160344178163677) false = box12134_7_gram75_left := by decide +kernel

private def box12134_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram75_run0 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram75_right : Option (Grid 12) := box12134_7_gram75_rightRows.map Grid.ofRows
private theorem box12134_7_gram75_right_eq : splitChild? row12134Orientation.signs box12134_7_gram75_run0 0 0 9 10 (160344178163677) true = box12134_7_gram75_right := by decide +kernel

private def box12134_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram75_left.bind (run row12134Orientation.signs 18 0x43bab39443bab39443bab39443bab39443bab39443bab39443bab39443bab39497bab4a9))).map Grid.toRows)
private def box12134_7_gram76_run0 : Option (Grid 12) := box12134_7_gram76_run0Rows.map Grid.ofRows
private theorem box12134_7_gram76_run0_eq : (box12134_7_gram75_left.bind (run row12134Orientation.signs 18 0x43bab39443bab39443bab39443bab39443bab39443bab39443bab39443bab39497bab4a9)) = box12134_7_gram76_run0 := by decide +kernel

private theorem box12134_7_gram76_run : box12134_7_gram75_left.bind (run row12134Orientation.signs 18 0x43bab39443bab39443bab39443bab39443bab39443bab39443bab39443bab39497bab4a9) = box12134_7_gram76_run0 :=
  box12134_7_gram76_run0_eq

private def box12134_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram76_run0 0 0 3 9 (44346197587929) false).map Grid.toRows)
private def box12134_7_gram76_left : Option (Grid 12) := box12134_7_gram76_leftRows.map Grid.ofRows
private theorem box12134_7_gram76_left_eq : splitChild? row12134Orientation.signs box12134_7_gram76_run0 0 0 3 9 (44346197587929) false = box12134_7_gram76_left := by decide +kernel

private def box12134_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram76_run0 0 0 3 9 (44346197587929) true).map Grid.toRows)
private def box12134_7_gram76_right : Option (Grid 12) := box12134_7_gram76_rightRows.map Grid.ofRows
private theorem box12134_7_gram76_right_eq : splitChild? row12134Orientation.signs box12134_7_gram76_run0 0 0 3 9 (44346197587929) true = box12134_7_gram76_right := by decide +kernel

private def box12134_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram76_left.bind (run row12134Orientation.signs 13 0x304143b9b4a8b3a7b765b394849343ba43b975a8b39487a3a893))).map Grid.toRows)
private def box12134_7_gram77_run0 : Option (Grid 12) := box12134_7_gram77_run0Rows.map Grid.ofRows
private theorem box12134_7_gram77_run0_eq : (box12134_7_gram76_left.bind (run row12134Orientation.signs 13 0x304143b9b4a8b3a7b765b394849343ba43b975a8b39487a3a893)) = box12134_7_gram77_run0 := by decide +kernel

private theorem box12134_7_gram77_run : box12134_7_gram76_left.bind (run row12134Orientation.signs 13 0x304143b9b4a8b3a7b765b394849343ba43b975a8b39487a3a893) = box12134_7_gram77_run0 :=
  box12134_7_gram77_run0_eq

def box12134_7_gram77 : Tree 12 := .close 13 0x304143b9b4a8b3a7b765b394849343ba43b975a8b39487a3a893
private theorem box12134_7_gram77_checked : box12134_7_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram77_run (by decide +kernel)

private def box12134_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394))).map Grid.toRows)
private def box12134_7_gram78_run0 : Option (Grid 12) := box12134_7_gram78_run0Rows.map Grid.ofRows
private theorem box12134_7_gram78_run0_eq : (box12134_7_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394)) = box12134_7_gram78_run0 := by decide +kernel

private theorem box12134_7_gram78_run : box12134_7_gram76_right.bind (run row12134Orientation.signs 2 0x43bab394) = box12134_7_gram78_run0 :=
  box12134_7_gram78_run0_eq

private def box12134_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram78_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram78_left : Option (Grid 12) := box12134_7_gram78_leftRows.map Grid.ofRows
private theorem box12134_7_gram78_left_eq : splitChild? row12134Orientation.signs box12134_7_gram78_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram78_left := by decide +kernel

private def box12134_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram78_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram78_right : Option (Grid 12) := box12134_7_gram78_rightRows.map Grid.ofRows
private theorem box12134_7_gram78_right_eq : splitChild? row12134Orientation.signs box12134_7_gram78_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram78_right := by decide +kernel

private def box12134_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram78_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893))).map Grid.toRows)
private def box12134_7_gram79_run0 : Option (Grid 12) := box12134_7_gram79_run0Rows.map Grid.ofRows
private theorem box12134_7_gram79_run0_eq : (box12134_7_gram78_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893)) = box12134_7_gram79_run0 := by decide +kernel

private theorem box12134_7_gram79_run : box12134_7_gram78_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893) = box12134_7_gram79_run0 :=
  box12134_7_gram79_run0_eq

def box12134_7_gram79 : Tree 12 := .close 8 0xa39797a3a97393a797a3978387a3a893
private theorem box12134_7_gram79_checked : box12134_7_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram79_run (by decide +kernel)

private def box12134_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_7_gram80_run0 : Option (Grid 12) := box12134_7_gram80_run0Rows.map Grid.ofRows
private theorem box12134_7_gram80_run0_eq : (box12134_7_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_7_gram80_run0 := by decide +kernel

private theorem box12134_7_gram80_run : box12134_7_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_7_gram80_run0 :=
  box12134_7_gram80_run0_eq

def box12134_7_gram80 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_7_gram80_checked : box12134_7_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram80_run (by decide +kernel)

def box12134_7_gram78 : Tree 12 := .split 2 0x43bab394 3 10 (-90745389818229) box12134_7_gram79 box12134_7_gram80
private theorem box12134_7_gram78_checked : box12134_7_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram78_run box12134_7_gram78_left_eq box12134_7_gram78_right_eq box12134_7_gram79_checked box12134_7_gram80_checked

def box12134_7_gram76 : Tree 12 := .split 18 0x43bab39443bab39443bab39443bab39443bab39443bab39443bab39443bab39497bab4a9 3 9 (44346197587929) box12134_7_gram77 box12134_7_gram78
private theorem box12134_7_gram76_checked : box12134_7_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram76_run box12134_7_gram76_left_eq box12134_7_gram76_right_eq box12134_7_gram77_checked box12134_7_gram78_checked

private def box12134_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram75_right.bind (run row12134Orientation.signs 14 0xa095958090319174978397bab76587a375a8a39891a4a19487a3a893))).map Grid.toRows)
private def box12134_7_gram81_run0 : Option (Grid 12) := box12134_7_gram81_run0Rows.map Grid.ofRows
private theorem box12134_7_gram81_run0_eq : (box12134_7_gram75_right.bind (run row12134Orientation.signs 14 0xa095958090319174978397bab76587a375a8a39891a4a19487a3a893)) = box12134_7_gram81_run0 := by decide +kernel

private theorem box12134_7_gram81_run : box12134_7_gram75_right.bind (run row12134Orientation.signs 14 0xa095958090319174978397bab76587a375a8a39891a4a19487a3a893) = box12134_7_gram81_run0 :=
  box12134_7_gram81_run0_eq

def box12134_7_gram81 : Tree 12 := .close 14 0xa095958090319174978397bab76587a375a8a39891a4a19487a3a893
private theorem box12134_7_gram81_checked : box12134_7_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram81_run (by decide +kernel)

def box12134_7_gram75 : Tree 12 := .split 1 0xb3a7 9 10 (160344178163677) box12134_7_gram76 box12134_7_gram81
private theorem box12134_7_gram75_checked : box12134_7_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram75_run box12134_7_gram75_left_eq box12134_7_gram75_right_eq box12134_7_gram76_checked box12134_7_gram81_checked

private def box12134_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram82_run0 : Option (Grid 12) := box12134_7_gram82_run0Rows.map Grid.ofRows
private theorem box12134_7_gram82_run0_eq : (box12134_7_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram82_run0 := by decide +kernel

private theorem box12134_7_gram82_run : box12134_7_gram74_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram82_run0 :=
  box12134_7_gram82_run0_eq

private def box12134_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram82_run0 0 0 9 10 (150529818536265) false).map Grid.toRows)
private def box12134_7_gram82_left : Option (Grid 12) := box12134_7_gram82_leftRows.map Grid.ofRows
private theorem box12134_7_gram82_left_eq : splitChild? row12134Orientation.signs box12134_7_gram82_run0 0 0 9 10 (150529818536265) false = box12134_7_gram82_left := by decide +kernel

private def box12134_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram82_run0 0 0 9 10 (150529818536265) true).map Grid.toRows)
private def box12134_7_gram82_right : Option (Grid 12) := box12134_7_gram82_rightRows.map Grid.ofRows
private theorem box12134_7_gram82_right_eq : splitChild? row12134Orientation.signs box12134_7_gram82_run0 0 0 9 10 (150529818536265) true = box12134_7_gram82_right := by decide +kernel

private def box12134_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram82_left.bind (run row12134Orientation.signs 19 0xb3a7b394a394b7a3431093ba43bab4a9a9b34031431043bab3a9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_7_gram83_run0 : Option (Grid 12) := box12134_7_gram83_run0Rows.map Grid.ofRows
private theorem box12134_7_gram83_run0_eq : (box12134_7_gram82_left.bind (run row12134Orientation.signs 19 0xb3a7b394a394b7a3431093ba43bab4a9a9b34031431043bab3a9b394403143104031b4a943a9)) = box12134_7_gram83_run0 := by decide +kernel

private theorem box12134_7_gram83_run : box12134_7_gram82_left.bind (run row12134Orientation.signs 19 0xb3a7b394a394b7a3431093ba43bab4a9a9b34031431043bab3a9b394403143104031b4a943a9) = box12134_7_gram83_run0 :=
  box12134_7_gram83_run0_eq

def box12134_7_gram83 : Tree 12 := .close 19 0xb3a7b394a394b7a3431093ba43bab4a9a9b34031431043bab3a9b394403143104031b4a943a9
private theorem box12134_7_gram83_checked : box12134_7_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram83_run (by decide +kernel)

private def box12134_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram82_right.bind (run row12134Orientation.signs 13 0xb3a993a8b398b3a7b895b76575a3a98395a8a398539895a3a893))).map Grid.toRows)
private def box12134_7_gram84_run0 : Option (Grid 12) := box12134_7_gram84_run0Rows.map Grid.ofRows
private theorem box12134_7_gram84_run0_eq : (box12134_7_gram82_right.bind (run row12134Orientation.signs 13 0xb3a993a8b398b3a7b895b76575a3a98395a8a398539895a3a893)) = box12134_7_gram84_run0 := by decide +kernel

private theorem box12134_7_gram84_run : box12134_7_gram82_right.bind (run row12134Orientation.signs 13 0xb3a993a8b398b3a7b895b76575a3a98395a8a398539895a3a893) = box12134_7_gram84_run0 :=
  box12134_7_gram84_run0_eq

def box12134_7_gram84 : Tree 12 := .close 13 0xb3a993a8b398b3a7b895b76575a3a98395a8a398539895a3a893
private theorem box12134_7_gram84_checked : box12134_7_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram84_run (by decide +kernel)

def box12134_7_gram82 : Tree 12 := .split 1 0xb3a7 9 10 (150529818536265) box12134_7_gram83 box12134_7_gram84
private theorem box12134_7_gram82_checked : box12134_7_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram82_run box12134_7_gram82_left_eq box12134_7_gram82_right_eq box12134_7_gram83_checked box12134_7_gram84_checked

def box12134_7_gram74 : Tree 12 := .split 1 0x5398 3 10 (-67545793703079) box12134_7_gram75 box12134_7_gram82
private theorem box12134_7_gram74_checked : box12134_7_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram74_run box12134_7_gram74_left_eq box12134_7_gram74_right_eq box12134_7_gram75_checked box12134_7_gram82_checked

private theorem box12134_7_gram85_run : box12134_7_gram73_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram73_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram73_right

private def box12134_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram73_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram85_left : Option (Grid 12) := box12134_7_gram85_leftRows.map Grid.ofRows
private theorem box12134_7_gram85_left_eq : splitChild? row12134Orientation.signs box12134_7_gram73_right 0 0 3 10 (-67545793703079) false = box12134_7_gram85_left := by decide +kernel

private def box12134_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram73_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram85_right : Option (Grid 12) := box12134_7_gram85_rightRows.map Grid.ofRows
private theorem box12134_7_gram85_right_eq : splitChild? row12134Orientation.signs box12134_7_gram73_right 0 0 3 10 (-67545793703079) true = box12134_7_gram85_right := by decide +kernel

private theorem box12134_7_gram86_run : box12134_7_gram85_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram85_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram85_left

private def box12134_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram85_left 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram86_left : Option (Grid 12) := box12134_7_gram86_leftRows.map Grid.ofRows
private theorem box12134_7_gram86_left_eq : splitChild? row12134Orientation.signs box12134_7_gram85_left 0 0 9 10 (160344178163677) false = box12134_7_gram86_left := by decide +kernel

private def box12134_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram85_left 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram86_right : Option (Grid 12) := box12134_7_gram86_rightRows.map Grid.ofRows
private theorem box12134_7_gram86_right_eq : splitChild? row12134Orientation.signs box12134_7_gram85_left 0 0 9 10 (160344178163677) true = box12134_7_gram86_right := by decide +kernel

private def box12134_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram86_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram87_run0 : Option (Grid 12) := box12134_7_gram87_run0Rows.map Grid.ofRows
private theorem box12134_7_gram87_run0_eq : (box12134_7_gram86_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram87_run0 := by decide +kernel

private theorem box12134_7_gram87_run : box12134_7_gram86_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram87_run0 :=
  box12134_7_gram87_run0_eq

private def box12134_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram87_run0 0 0 3 9 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram87_left : Option (Grid 12) := box12134_7_gram87_leftRows.map Grid.ofRows
private theorem box12134_7_gram87_left_eq : splitChild? row12134Orientation.signs box12134_7_gram87_run0 0 0 3 9 (90745389818228) false = box12134_7_gram87_left := by decide +kernel

private def box12134_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram87_run0 0 0 3 9 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram87_right : Option (Grid 12) := box12134_7_gram87_rightRows.map Grid.ofRows
private theorem box12134_7_gram87_right_eq : splitChild? row12134Orientation.signs box12134_7_gram87_run0 0 0 3 9 (90745389818228) true = box12134_7_gram87_right := by decide +kernel

private theorem box12134_7_gram88_run : box12134_7_gram87_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram87_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram87_left

private def box12134_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram87_left 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram88_left : Option (Grid 12) := box12134_7_gram88_leftRows.map Grid.ofRows
private theorem box12134_7_gram88_left_eq : splitChild? row12134Orientation.signs box12134_7_gram87_left 0 0 3 10 (-90745389818229) false = box12134_7_gram88_left := by decide +kernel

private def box12134_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram87_left 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram88_right : Option (Grid 12) := box12134_7_gram88_rightRows.map Grid.ofRows
private theorem box12134_7_gram88_right_eq : splitChild? row12134Orientation.signs box12134_7_gram87_left 0 0 3 10 (-90745389818229) true = box12134_7_gram88_right := by decide +kernel

private def box12134_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram89_run0 : Option (Grid 12) := box12134_7_gram89_run0Rows.map Grid.ofRows
private theorem box12134_7_gram89_run0_eq : (box12134_7_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram89_run0 := by decide +kernel

private theorem box12134_7_gram89_run : box12134_7_gram88_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram89_run0 :=
  box12134_7_gram89_run0_eq

private def box12134_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram89_run0 0 0 9 10 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram89_left : Option (Grid 12) := box12134_7_gram89_leftRows.map Grid.ofRows
private theorem box12134_7_gram89_left_eq : splitChild? row12134Orientation.signs box12134_7_gram89_run0 0 0 9 10 (137144582048527) false = box12134_7_gram89_left := by decide +kernel

private def box12134_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram89_run0 0 0 9 10 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram89_right : Option (Grid 12) := box12134_7_gram89_rightRows.map Grid.ofRows
private theorem box12134_7_gram89_right_eq : splitChild? row12134Orientation.signs box12134_7_gram89_run0 0 0 9 10 (137144582048527) true = box12134_7_gram89_right := by decide +kernel

private def box12134_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram89_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394))).map Grid.toRows)
private def box12134_7_gram90_run0 : Option (Grid 12) := box12134_7_gram90_run0Rows.map Grid.ofRows
private theorem box12134_7_gram90_run0_eq : (box12134_7_gram89_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394)) = box12134_7_gram90_run0 := by decide +kernel

private theorem box12134_7_gram90_run : box12134_7_gram89_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394) = box12134_7_gram90_run0 :=
  box12134_7_gram90_run0_eq

def box12134_7_gram90 : Tree 12 := .close 5 0x304143b9b4a943a9b394
private theorem box12134_7_gram90_checked : box12134_7_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram90_run (by decide +kernel)

private def box12134_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram89_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893))).map Grid.toRows)
private def box12134_7_gram91_run0 : Option (Grid 12) := box12134_7_gram91_run0Rows.map Grid.ofRows
private theorem box12134_7_gram91_run0_eq : (box12134_7_gram89_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893)) = box12134_7_gram91_run0 := by decide +kernel

private theorem box12134_7_gram91_run : box12134_7_gram89_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893) = box12134_7_gram91_run0 :=
  box12134_7_gram91_run0_eq

def box12134_7_gram91 : Tree 12 := .close 10 0x7194917497a397839183817397ba91a487a3a893
private theorem box12134_7_gram91_checked : box12134_7_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram91_run (by decide +kernel)

def box12134_7_gram89 : Tree 12 := .split 1 0xb3a7 9 10 (137144582048527) box12134_7_gram90 box12134_7_gram91
private theorem box12134_7_gram89_checked : box12134_7_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram89_run box12134_7_gram89_left_eq box12134_7_gram89_right_eq box12134_7_gram90_checked box12134_7_gram91_checked

private def box12134_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram88_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3944310439884714031819391a4a183817343a9b3a787a3a893))).map Grid.toRows)
private def box12134_7_gram92_run0 : Option (Grid 12) := box12134_7_gram92_run0Rows.map Grid.ofRows
private theorem box12134_7_gram92_run0_eq : (box12134_7_gram88_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3944310439884714031819391a4a183817343a9b3a787a3a893)) = box12134_7_gram92_run0 := by decide +kernel

private theorem box12134_7_gram92_run : box12134_7_gram88_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3944310439884714031819391a4a183817343a9b3a787a3a893) = box12134_7_gram92_run0 :=
  box12134_7_gram92_run0_eq

def box12134_7_gram92 : Tree 12 := .close 15 0xa3b9b3a9b3944310439884714031819391a4a183817343a9b3a787a3a893
private theorem box12134_7_gram92_checked : box12134_7_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram92_run (by decide +kernel)

def box12134_7_gram88 : Tree 12 := .split 0 0x0 3 10 (-90745389818229) box12134_7_gram89 box12134_7_gram92
private theorem box12134_7_gram88_checked : box12134_7_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram87_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram88_run box12134_7_gram88_left_eq box12134_7_gram88_right_eq box12134_7_gram89_checked box12134_7_gram92_checked

private def box12134_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram87_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_7_gram93_run0 : Option (Grid 12) := box12134_7_gram93_run0Rows.map Grid.ofRows
private theorem box12134_7_gram93_run0_eq : (box12134_7_gram87_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_7_gram93_run0 := by decide +kernel

private theorem box12134_7_gram93_run : box12134_7_gram87_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_7_gram93_run0 :=
  box12134_7_gram93_run0_eq

private def box12134_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram93_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram93_left : Option (Grid 12) := box12134_7_gram93_leftRows.map Grid.ofRows
private theorem box12134_7_gram93_left_eq : splitChild? row12134Orientation.signs box12134_7_gram93_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram93_left := by decide +kernel

private def box12134_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram93_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram93_right : Option (Grid 12) := box12134_7_gram93_rightRows.map Grid.ofRows
private theorem box12134_7_gram93_right_eq : splitChild? row12134Orientation.signs box12134_7_gram93_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram93_right := by decide +kernel

private def box12134_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram93_left.bind (run row12134Orientation.signs 18 0xa18381a0a890a81090a490a3a0314031a093a07343a19031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_7_gram94_run0 : Option (Grid 12) := box12134_7_gram94_run0Rows.map Grid.ofRows
private theorem box12134_7_gram94_run0_eq : (box12134_7_gram93_left.bind (run row12134Orientation.signs 18 0xa18381a0a890a81090a490a3a0314031a093a07343a19031a19491837083817387a3a893)) = box12134_7_gram94_run0 := by decide +kernel

private theorem box12134_7_gram94_run : box12134_7_gram93_left.bind (run row12134Orientation.signs 18 0xa18381a0a890a81090a490a3a0314031a093a07343a19031a19491837083817387a3a893) = box12134_7_gram94_run0 :=
  box12134_7_gram94_run0_eq

def box12134_7_gram94 : Tree 12 := .close 18 0xa18381a0a890a81090a490a3a0314031a093a07343a19031a19491837083817387a3a893
private theorem box12134_7_gram94_checked : box12134_7_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram94_run (by decide +kernel)

private def box12134_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram93_right.bind (run row12134Orientation.signs 13 0x90a4a093a073903140314310918370838173403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram95_run0 : Option (Grid 12) := box12134_7_gram95_run0Rows.map Grid.ofRows
private theorem box12134_7_gram95_run0_eq : (box12134_7_gram93_right.bind (run row12134Orientation.signs 13 0x90a4a093a073903140314310918370838173403143a987a3a893)) = box12134_7_gram95_run0 := by decide +kernel

private theorem box12134_7_gram95_run : box12134_7_gram93_right.bind (run row12134Orientation.signs 13 0x90a4a093a073903140314310918370838173403143a987a3a893) = box12134_7_gram95_run0 :=
  box12134_7_gram95_run0_eq

private def box12134_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram95_run0 0 0 9 10 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram95_left : Option (Grid 12) := box12134_7_gram95_leftRows.map Grid.ofRows
private theorem box12134_7_gram95_left_eq : splitChild? row12134Orientation.signs box12134_7_gram95_run0 0 0 9 10 (137144582048527) false = box12134_7_gram95_left := by decide +kernel

private def box12134_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram95_run0 0 0 9 10 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram95_right : Option (Grid 12) := box12134_7_gram95_rightRows.map Grid.ofRows
private theorem box12134_7_gram95_right_eq : splitChild? row12134Orientation.signs box12134_7_gram95_run0 0 0 9 10 (137144582048527) true = box12134_7_gram95_right := by decide +kernel

private def box12134_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram95_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b394978397bab4a9))).map Grid.toRows)
private def box12134_7_gram96_run0 : Option (Grid 12) := box12134_7_gram96_run0Rows.map Grid.ofRows
private theorem box12134_7_gram96_run0_eq : (box12134_7_gram95_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b394978397bab4a9)) = box12134_7_gram96_run0 := by decide +kernel

private theorem box12134_7_gram96_run : box12134_7_gram95_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b394978397bab4a9) = box12134_7_gram96_run0 :=
  box12134_7_gram96_run0_eq

def box12134_7_gram96 : Tree 12 := .close 7 0xb3a9b3a7b794b394978397bab4a9
private theorem box12134_7_gram96_checked : box12134_7_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram96_run (by decide +kernel)

private def box12134_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram95_right.bind (run row12134Orientation.signs 8 0x30a1a031a194a09490a3a09340314310))).map Grid.toRows)
private def box12134_7_gram97_run0 : Option (Grid 12) := box12134_7_gram97_run0Rows.map Grid.ofRows
private theorem box12134_7_gram97_run0_eq : (box12134_7_gram95_right.bind (run row12134Orientation.signs 8 0x30a1a031a194a09490a3a09340314310)) = box12134_7_gram97_run0 := by decide +kernel

private theorem box12134_7_gram97_run : box12134_7_gram95_right.bind (run row12134Orientation.signs 8 0x30a1a031a194a09490a3a09340314310) = box12134_7_gram97_run0 :=
  box12134_7_gram97_run0_eq

def box12134_7_gram97 : Tree 12 := .close 8 0x30a1a031a194a09490a3a09340314310
private theorem box12134_7_gram97_checked : box12134_7_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram95_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram97_run (by decide +kernel)

def box12134_7_gram95 : Tree 12 := .split 13 0x90a4a093a073903140314310918370838173403143a987a3a893 9 10 (137144582048527) box12134_7_gram96 box12134_7_gram97
private theorem box12134_7_gram95_checked : box12134_7_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram95_run box12134_7_gram95_left_eq box12134_7_gram95_right_eq box12134_7_gram96_checked box12134_7_gram97_checked

def box12134_7_gram93 : Tree 12 := .split 1 0x8193 3 10 (-90745389818229) box12134_7_gram94 box12134_7_gram95
private theorem box12134_7_gram93_checked : box12134_7_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram87_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram93_run box12134_7_gram93_left_eq box12134_7_gram93_right_eq box12134_7_gram94_checked box12134_7_gram95_checked

def box12134_7_gram87 : Tree 12 := .split 1 0xb4a9 3 9 (90745389818228) box12134_7_gram88 box12134_7_gram93
private theorem box12134_7_gram87_checked : box12134_7_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram87_run box12134_7_gram87_left_eq box12134_7_gram87_right_eq box12134_7_gram88_checked box12134_7_gram93_checked

private def box12134_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram86_right.bind (run row12134Orientation.signs 32 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a89491748193a09391838173a0739781708184719031917487a38193817397bab3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_7_gram98_run0 : Option (Grid 12) := box12134_7_gram98_run0Rows.map Grid.ofRows
private theorem box12134_7_gram98_run0_eq : (box12134_7_gram86_right.bind (run row12134Orientation.signs 32 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a89491748193a09391838173a0739781708184719031917487a38193817397bab3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893)) = box12134_7_gram98_run0 := by decide +kernel

private def box12134_7_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram98_run0.bind (run row12134Orientation.signs 29 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a8949174))).map Grid.toRows)
private def box12134_7_gram98_run32 : Option (Grid 12) := box12134_7_gram98_run32Rows.map Grid.ofRows
private theorem box12134_7_gram98_run32_eq : (box12134_7_gram98_run0.bind (run row12134Orientation.signs 29 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a8949174)) = box12134_7_gram98_run32 := by decide +kernel

private theorem box12134_7_gram98_run : box12134_7_gram86_right.bind (run row12134Orientation.signs 61 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a89491748193a09391838173a0739781708184719031917487a38193817397bab3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893) = box12134_7_gram98_run32 :=
  run_from_eq row12134Orientation.signs 32 29 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a89491748193a09391838173a0739781708184719031917487a38193817397bab3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893 box12134_7_gram98_run0_eq (box12134_7_gram98_run32_eq)

def box12134_7_gram98 : Tree 12 := .close 61 0xa19491749183817397818731a980a180a850a09891a490a4a894817487a390a3a093a183a07384719031403143bab4a870a84398a187a89491748193a09391838173a0739781708184719031917487a38193817397bab3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893
private theorem box12134_7_gram98_checked : box12134_7_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram98_run (by decide +kernel)

def box12134_7_gram86 : Tree 12 := .split 0 0x0 9 10 (160344178163677) box12134_7_gram87 box12134_7_gram98
private theorem box12134_7_gram86_checked : box12134_7_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram85_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram86_run box12134_7_gram86_left_eq box12134_7_gram86_right_eq box12134_7_gram87_checked box12134_7_gram98_checked

private theorem box12134_7_gram99_run : box12134_7_gram85_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram85_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram85_right

private def box12134_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram85_right 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram99_left : Option (Grid 12) := box12134_7_gram99_leftRows.map Grid.ofRows
private theorem box12134_7_gram99_left_eq : splitChild? row12134Orientation.signs box12134_7_gram85_right 0 0 9 10 (160344178163677) false = box12134_7_gram99_left := by decide +kernel

private def box12134_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram85_right 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram99_right : Option (Grid 12) := box12134_7_gram99_rightRows.map Grid.ofRows
private theorem box12134_7_gram99_right_eq : splitChild? row12134Orientation.signs box12134_7_gram85_right 0 0 9 10 (160344178163677) true = box12134_7_gram99_right := by decide +kernel

private def box12134_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram99_left.bind (run row12134Orientation.signs 18 0x53a8a89340314310a39440314310403143104031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_7_gram100_run0 : Option (Grid 12) := box12134_7_gram100_run0Rows.map Grid.ofRows
private theorem box12134_7_gram100_run0_eq : (box12134_7_gram99_left.bind (run row12134Orientation.signs 18 0x53a8a89340314310a39440314310403143104031431040314310403143104031b4a943a9)) = box12134_7_gram100_run0 := by decide +kernel

private theorem box12134_7_gram100_run : box12134_7_gram99_left.bind (run row12134Orientation.signs 18 0x53a8a89340314310a39440314310403143104031431040314310403143104031b4a943a9) = box12134_7_gram100_run0 :=
  box12134_7_gram100_run0_eq

private def box12134_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram100_run0 0 0 3 9 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram100_left : Option (Grid 12) := box12134_7_gram100_leftRows.map Grid.ofRows
private theorem box12134_7_gram100_left_eq : splitChild? row12134Orientation.signs box12134_7_gram100_run0 0 0 3 9 (90745389818228) false = box12134_7_gram100_left := by decide +kernel

private def box12134_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram100_run0 0 0 3 9 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram100_right : Option (Grid 12) := box12134_7_gram100_rightRows.map Grid.ofRows
private theorem box12134_7_gram100_right_eq : splitChild? row12134Orientation.signs box12134_7_gram100_run0 0 0 3 9 (90745389818228) true = box12134_7_gram100_right := by decide +kernel

private def box12134_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram100_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b765b394a39475a3))).map Grid.toRows)
private def box12134_7_gram101_run0 : Option (Grid 12) := box12134_7_gram101_run0Rows.map Grid.ofRows
private theorem box12134_7_gram101_run0_eq : (box12134_7_gram100_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b765b394a39475a3)) = box12134_7_gram101_run0 := by decide +kernel

private theorem box12134_7_gram101_run : box12134_7_gram100_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b765b394a39475a3) = box12134_7_gram101_run0 :=
  box12134_7_gram101_run0_eq

def box12134_7_gram101 : Tree 12 := .close 7 0xa3b9b3a9b3a7b765b394a39475a3
private theorem box12134_7_gram101_checked : box12134_7_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram101_run (by decide +kernel)

private def box12134_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram100_right.bind (run row12134Orientation.signs 21 0x94a3a943431093ba43baa3b9b3a9b3a7a394b7a34031431043bab3a9b3a7b765b394a39475a340314310))).map Grid.toRows)
private def box12134_7_gram102_run0 : Option (Grid 12) := box12134_7_gram102_run0Rows.map Grid.ofRows
private theorem box12134_7_gram102_run0_eq : (box12134_7_gram100_right.bind (run row12134Orientation.signs 21 0x94a3a943431093ba43baa3b9b3a9b3a7a394b7a34031431043bab3a9b3a7b765b394a39475a340314310)) = box12134_7_gram102_run0 := by decide +kernel

private theorem box12134_7_gram102_run : box12134_7_gram100_right.bind (run row12134Orientation.signs 21 0x94a3a943431093ba43baa3b9b3a9b3a7a394b7a34031431043bab3a9b3a7b765b394a39475a340314310) = box12134_7_gram102_run0 :=
  box12134_7_gram102_run0_eq

def box12134_7_gram102 : Tree 12 := .close 21 0x94a3a943431093ba43baa3b9b3a9b3a7a394b7a34031431043bab3a9b3a7b765b394a39475a340314310
private theorem box12134_7_gram102_checked : box12134_7_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram100_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram102_run (by decide +kernel)

def box12134_7_gram100 : Tree 12 := .split 18 0x53a8a89340314310a39440314310403143104031431040314310403143104031b4a943a9 3 9 (90745389818228) box12134_7_gram101 box12134_7_gram102
private theorem box12134_7_gram100_checked : box12134_7_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram100_run box12134_7_gram100_left_eq box12134_7_gram100_right_eq box12134_7_gram101_checked box12134_7_gram102_checked

private def box12134_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram99_right.bind (run row12134Orientation.signs 32 0x97ba97a59580b7659031917475a353a897a595809031917497ba97a5a895b76595809031917475a397ba53a8539897a5a895b76575a395ba53a8539895a491a4a194a893))).map Grid.toRows)
private def box12134_7_gram103_run0 : Option (Grid 12) := box12134_7_gram103_run0Rows.map Grid.ofRows
private theorem box12134_7_gram103_run0_eq : (box12134_7_gram99_right.bind (run row12134Orientation.signs 32 0x97ba97a59580b7659031917475a353a897a595809031917497ba97a5a895b76595809031917475a397ba53a8539897a5a895b76575a395ba53a8539895a491a4a194a893)) = box12134_7_gram103_run0 := by decide +kernel

private def box12134_7_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram103_run0.bind (run row12134Orientation.signs 2 0x97ba97a5))).map Grid.toRows)
private def box12134_7_gram103_run32 : Option (Grid 12) := box12134_7_gram103_run32Rows.map Grid.ofRows
private theorem box12134_7_gram103_run32_eq : (box12134_7_gram103_run0.bind (run row12134Orientation.signs 2 0x97ba97a5)) = box12134_7_gram103_run32 := by decide +kernel

private theorem box12134_7_gram103_run : box12134_7_gram99_right.bind (run row12134Orientation.signs 34 0x97ba97a59580b7659031917475a353a897a595809031917497ba97a5a895b76595809031917475a397ba53a8539897a5a895b76575a395ba53a8539895a491a4a194a893) = box12134_7_gram103_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0x97ba97a59580b7659031917475a353a897a595809031917497ba97a5a895b76595809031917475a397ba53a8539897a5a895b76575a395ba53a8539895a491a4a194a893 box12134_7_gram103_run0_eq (box12134_7_gram103_run32_eq)

private def box12134_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram103_run32 0 0 3 9 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram103_left : Option (Grid 12) := box12134_7_gram103_leftRows.map Grid.ofRows
private theorem box12134_7_gram103_left_eq : splitChild? row12134Orientation.signs box12134_7_gram103_run32 0 0 3 9 (90745389818228) false = box12134_7_gram103_left := by decide +kernel

private def box12134_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram103_run32 0 0 3 9 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram103_right : Option (Grid 12) := box12134_7_gram103_rightRows.map Grid.ofRows
private theorem box12134_7_gram103_right_eq : splitChild? row12134Orientation.signs box12134_7_gram103_run32 0 0 3 9 (90745389818228) true = box12134_7_gram103_right := by decide +kernel

private def box12134_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram103_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b395b76575a3a983b398a3985398b895))).map Grid.toRows)
private def box12134_7_gram104_run0 : Option (Grid 12) := box12134_7_gram104_run0Rows.map Grid.ofRows
private theorem box12134_7_gram104_run0_eq : (box12134_7_gram103_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b395b76575a3a983b398a3985398b895)) = box12134_7_gram104_run0 := by decide +kernel

private theorem box12134_7_gram104_run : box12134_7_gram103_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b395b76575a3a983b398a3985398b895) = box12134_7_gram104_run0 :=
  box12134_7_gram104_run0_eq

def box12134_7_gram104 : Tree 12 := .close 10 0xa3b9b3a7b395b76575a3a983b398a3985398b895
private theorem box12134_7_gram104_checked : box12134_7_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram103_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram104_run (by decide +kernel)

private def box12134_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram103_right.bind (run row12134Orientation.signs 32 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081903140319580a1804310a08591a4a19481934391a08190314031a1804310a89591a4a0819580a180a08581934391a08190314031a098a895a194917481934391))).map Grid.toRows)
private def box12134_7_gram105_run0 : Option (Grid 12) := box12134_7_gram105_run0Rows.map Grid.ofRows
private theorem box12134_7_gram105_run0_eq : (box12134_7_gram103_right.bind (run row12134Orientation.signs 32 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081903140319580a1804310a08591a4a19481934391a08190314031a1804310a89591a4a0819580a180a08581934391a08190314031a098a895a194917481934391)) = box12134_7_gram105_run0 := by decide +kernel

private def box12134_7_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram105_run0.bind (run row12134Orientation.signs 32 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081))).map Grid.toRows)
private def box12134_7_gram105_run32 : Option (Grid 12) := box12134_7_gram105_run32Rows.map Grid.ofRows
private theorem box12134_7_gram105_run32_eq : (box12134_7_gram105_run0.bind (run row12134Orientation.signs 32 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081)) = box12134_7_gram105_run32 := by decide +kernel

private def box12134_7_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram105_run32.bind (run row12134Orientation.signs 9 0xa095958090a4a08140314310a895a085a194))).map Grid.toRows)
private def box12134_7_gram105_run64 : Option (Grid 12) := box12134_7_gram105_run64Rows.map Grid.ofRows
private theorem box12134_7_gram105_run64_eq : (box12134_7_gram105_run32.bind (run row12134Orientation.signs 9 0xa095958090a4a08140314310a895a085a194)) = box12134_7_gram105_run64 := by decide +kernel

private theorem box12134_7_gram105_run : box12134_7_gram103_right.bind (run row12134Orientation.signs 73 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081903140319580a1804310a08591a4a19481934391a08190314031a1804310a89591a4a0819580a180a08581934391a08190314031a098a895a194917481934391) = box12134_7_gram105_run64 :=
  run_from_eq row12134Orientation.signs 32 41 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081903140319580a1804310a08591a4a19481934391a08190314031a1804310a89591a4a0819580a180a08581934391a08190314031a098a895a194917481934391 box12134_7_gram105_run0_eq (run_from_eq row12134Orientation.signs 32 9 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081 box12134_7_gram105_run32_eq (box12134_7_gram105_run64_eq))

def box12134_7_gram105 : Tree 12 := .close 73 0xa095958090a4a08140314310a895a085a19481934391403195804310a89591a4a1944391903140319580a1804310a895a08591a4a19480a381934391a081903140319580a1804310a89591a481934391a081903140319580a1804310a08591a4a19481934391a08190314031a1804310a89591a4a0819580a180a08581934391a08190314031a098a895a194917481934391
private theorem box12134_7_gram105_checked : box12134_7_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram105_run (by decide +kernel)

def box12134_7_gram103 : Tree 12 := .split 34 0x97ba97a59580b7659031917475a353a897a595809031917497ba97a5a895b76595809031917475a397ba53a8539897a5a895b76575a395ba53a8539895a491a4a194a893 3 9 (90745389818228) box12134_7_gram104 box12134_7_gram105
private theorem box12134_7_gram103_checked : box12134_7_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram103_run box12134_7_gram103_left_eq box12134_7_gram103_right_eq box12134_7_gram104_checked box12134_7_gram105_checked

def box12134_7_gram99 : Tree 12 := .split 0 0x0 9 10 (160344178163677) box12134_7_gram100 box12134_7_gram103
private theorem box12134_7_gram99_checked : box12134_7_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram99_run box12134_7_gram99_left_eq box12134_7_gram99_right_eq box12134_7_gram100_checked box12134_7_gram103_checked

def box12134_7_gram85 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box12134_7_gram86 box12134_7_gram99
private theorem box12134_7_gram85_checked : box12134_7_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram85_run box12134_7_gram85_left_eq box12134_7_gram85_right_eq box12134_7_gram86_checked box12134_7_gram99_checked

def box12134_7_gram73 : Tree 12 := .split 2 0x95ba91a4 3 9 (67545793703079) box12134_7_gram74 box12134_7_gram85
theorem box12134_7_gram73_checked : box12134_7_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram73_run box12134_7_gram73_left_eq box12134_7_gram73_right_eq box12134_7_gram74_checked box12134_7_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
