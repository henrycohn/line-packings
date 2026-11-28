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
private def box12134_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram140_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_13_gram218_run0 : Option (Grid 12) := box12134_13_gram218_run0Rows.map Grid.ofRows
private theorem box12134_13_gram218_run0_eq : (box12134_13_gram140_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_13_gram218_run0 := by decide +kernel

private theorem box12134_13_gram218_run : box12134_13_gram140_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_13_gram218_run0 :=
  box12134_13_gram218_run0_eq

private def box12134_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram218_run0 0 0 3 9 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram218_left : Option (Grid 12) := box12134_13_gram218_leftRows.map Grid.ofRows
private theorem box12134_13_gram218_left_eq : splitChild? row12134Orientation.signs box12134_13_gram218_run0 0 0 3 9 (163640562402261) false = box12134_13_gram218_left := by decide +kernel

private def box12134_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram218_run0 0 0 3 9 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram218_right : Option (Grid 12) := box12134_13_gram218_rightRows.map Grid.ofRows
private theorem box12134_13_gram218_right_eq : splitChild? row12134Orientation.signs box12134_13_gram218_run0 0 0 3 9 (163640562402261) true = box12134_13_gram218_right := by decide +kernel

private def box12134_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram218_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_13_gram219_run0 : Option (Grid 12) := box12134_13_gram219_run0Rows.map Grid.ofRows
private theorem box12134_13_gram219_run0_eq : (box12134_13_gram218_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_13_gram219_run0 := by decide +kernel

private theorem box12134_13_gram219_run : box12134_13_gram218_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_13_gram219_run0 :=
  box12134_13_gram219_run0_eq

private def box12134_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram219_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram219_left : Option (Grid 12) := box12134_13_gram219_leftRows.map Grid.ofRows
private theorem box12134_13_gram219_left_eq : splitChild? row12134Orientation.signs box12134_13_gram219_run0 0 0 3 10 (-73001715535640) false = box12134_13_gram219_left := by decide +kernel

private def box12134_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram219_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram219_right : Option (Grid 12) := box12134_13_gram219_rightRows.map Grid.ofRows
private theorem box12134_13_gram219_right_eq : splitChild? row12134Orientation.signs box12134_13_gram219_run0 0 0 3 10 (-73001715535640) true = box12134_13_gram219_right := by decide +kernel

private theorem box12134_13_gram220_run : box12134_13_gram219_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram219_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram219_left

private def box12134_13_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram219_left 0 0 9 10 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram220_left : Option (Grid 12) := box12134_13_gram220_leftRows.map Grid.ofRows
private theorem box12134_13_gram220_left_eq : splitChild? row12134Orientation.signs box12134_13_gram219_left 0 0 9 10 (163640562402261) false = box12134_13_gram220_left := by decide +kernel

private def box12134_13_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram219_left 0 0 9 10 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram220_right : Option (Grid 12) := box12134_13_gram220_rightRows.map Grid.ofRows
private theorem box12134_13_gram220_right_eq : splitChild? row12134Orientation.signs box12134_13_gram219_left 0 0 9 10 (163640562402261) true = box12134_13_gram220_right := by decide +kernel

private def box12134_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram220_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram221_run0 : Option (Grid 12) := box12134_13_gram221_run0Rows.map Grid.ofRows
private theorem box12134_13_gram221_run0_eq : (box12134_13_gram220_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram221_run0 := by decide +kernel

private theorem box12134_13_gram221_run : box12134_13_gram220_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram221_run0 :=
  box12134_13_gram221_run0_eq

private def box12134_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram221_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram221_left : Option (Grid 12) := box12134_13_gram221_leftRows.map Grid.ofRows
private theorem box12134_13_gram221_left_eq : splitChild? row12134Orientation.signs box12134_13_gram221_run0 0 0 3 9 (140980850685605) false = box12134_13_gram221_left := by decide +kernel

private def box12134_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram221_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram221_right : Option (Grid 12) := box12134_13_gram221_rightRows.map Grid.ofRows
private theorem box12134_13_gram221_right_eq : splitChild? row12134Orientation.signs box12134_13_gram221_run0 0 0 3 9 (140980850685605) true = box12134_13_gram221_right := by decide +kernel

private def box12134_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram221_left.bind (run row12134Orientation.signs 3 0x8193a0939031))).map Grid.toRows)
private def box12134_13_gram222_run0 : Option (Grid 12) := box12134_13_gram222_run0Rows.map Grid.ofRows
private theorem box12134_13_gram222_run0_eq : (box12134_13_gram221_left.bind (run row12134Orientation.signs 3 0x8193a0939031)) = box12134_13_gram222_run0 := by decide +kernel

private theorem box12134_13_gram222_run : box12134_13_gram221_left.bind (run row12134Orientation.signs 3 0x8193a0939031) = box12134_13_gram222_run0 :=
  box12134_13_gram222_run0_eq

private def box12134_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram222_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram222_left : Option (Grid 12) := box12134_13_gram222_leftRows.map Grid.ofRows
private theorem box12134_13_gram222_left_eq : splitChild? row12134Orientation.signs box12134_13_gram222_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram222_left := by decide +kernel

private def box12134_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram222_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram222_right : Option (Grid 12) := box12134_13_gram222_rightRows.map Grid.ofRows
private theorem box12134_13_gram222_right_eq : splitChild? row12134Orientation.signs box12134_13_gram222_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram222_right := by decide +kernel

private def box12134_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram222_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_13_gram223_run0 : Option (Grid 12) := box12134_13_gram223_run0Rows.map Grid.ofRows
private theorem box12134_13_gram223_run0_eq : (box12134_13_gram222_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893)) = box12134_13_gram223_run0 := by decide +kernel

private theorem box12134_13_gram223_run : box12134_13_gram222_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893) = box12134_13_gram223_run0 :=
  box12134_13_gram223_run0_eq

def box12134_13_gram223 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847187a3a893
private theorem box12134_13_gram223_checked : box12134_13_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram223_run (by decide +kernel)

private def box12134_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram222_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893))).map Grid.toRows)
private def box12134_13_gram224_run0 : Option (Grid 12) := box12134_13_gram224_run0Rows.map Grid.ofRows
private theorem box12134_13_gram224_run0_eq : (box12134_13_gram222_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893)) = box12134_13_gram224_run0 := by decide +kernel

private theorem box12134_13_gram224_run : box12134_13_gram222_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893) = box12134_13_gram224_run0 :=
  box12134_13_gram224_run0_eq

def box12134_13_gram224 : Tree 12 := .close 10 0x80a1a081a031a19491838173a073708187a3a893
private theorem box12134_13_gram224_checked : box12134_13_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram222_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram224_run (by decide +kernel)

def box12134_13_gram222 : Tree 12 := .split 3 0x8193a0939031 3 10 (-95661427252296) box12134_13_gram223 box12134_13_gram224
private theorem box12134_13_gram222_checked : box12134_13_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram222_run box12134_13_gram222_left_eq box12134_13_gram222_right_eq box12134_13_gram223_checked box12134_13_gram224_checked

private def box12134_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram221_right.bind (run row12134Orientation.signs 32 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031a89043ba43988173a07370818471903187a391838173a89087a3a093a073708187319031a89090a38193a09391838173a07370818731903187a391a3a8938193))).map Grid.toRows)
private def box12134_13_gram225_run0 : Option (Grid 12) := box12134_13_gram225_run0Rows.map Grid.ofRows
private theorem box12134_13_gram225_run0_eq : (box12134_13_gram221_right.bind (run row12134Orientation.signs 32 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031a89043ba43988173a07370818471903187a391838173a89087a3a093a073708187319031a89090a38193a09391838173a07370818731903187a391a3a8938193)) = box12134_13_gram225_run0 := by decide +kernel

private def box12134_13_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram225_run0.bind (run row12134Orientation.signs 26 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031))).map Grid.toRows)
private def box12134_13_gram225_run32 : Option (Grid 12) := box12134_13_gram225_run32Rows.map Grid.ofRows
private theorem box12134_13_gram225_run32_eq : (box12134_13_gram225_run0.bind (run row12134Orientation.signs 26 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031)) = box12134_13_gram225_run32 := by decide +kernel

private theorem box12134_13_gram225_run : box12134_13_gram221_right.bind (run row12134Orientation.signs 58 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031a89043ba43988173a07370818471903187a391838173a89087a3a093a073708187319031a89090a38193a09391838173a07370818731903187a391a3a8938193) = box12134_13_gram225_run32 :=
  run_from_eq row12134Orientation.signs 32 26 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031a89043ba43988173a07370818471903187a391838173a89087a3a093a073708187319031a89090a38193a09391838173a07370818731903187a391a3a8938193 box12134_13_gram225_run0_eq (box12134_13_gram225_run32_eq)

def box12134_13_gram225 : Tree 12 := .close 58 0x319881a791a4a19487a39183873181a0a890a850a13090a4a194a09490a391838173a073708140314310439887a3847187314031a89043ba43988173a07370818471903187a391838173a89087a3a093a073708187319031a89090a38193a09391838173a07370818731903187a391a3a8938193
private theorem box12134_13_gram225_checked : box12134_13_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram225_run (by decide +kernel)

def box12134_13_gram221 : Tree 12 := .split 1 0xb4a9 3 9 (140980850685605) box12134_13_gram222 box12134_13_gram225
private theorem box12134_13_gram221_checked : box12134_13_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram220_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram221_run box12134_13_gram221_left_eq box12134_13_gram221_right_eq box12134_13_gram222_checked box12134_13_gram225_checked

private def box12134_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram220_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893))).map Grid.toRows)
private def box12134_13_gram226_run0 : Option (Grid 12) := box12134_13_gram226_run0Rows.map Grid.ofRows
private theorem box12134_13_gram226_run0_eq : (box12134_13_gram220_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893)) = box12134_13_gram226_run0 := by decide +kernel

private theorem box12134_13_gram226_run : box12134_13_gram220_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893) = box12134_13_gram226_run0 :=
  box12134_13_gram226_run0_eq

def box12134_13_gram226 : Tree 12 := .close 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893
private theorem box12134_13_gram226_checked : box12134_13_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram220_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram226_run (by decide +kernel)

def box12134_13_gram220 : Tree 12 := .split 0 0x0 9 10 (163640562402261) box12134_13_gram221 box12134_13_gram226
private theorem box12134_13_gram220_checked : box12134_13_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram219_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram220_run box12134_13_gram220_left_eq box12134_13_gram220_right_eq box12134_13_gram221_checked box12134_13_gram226_checked

private def box12134_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram219_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_13_gram227_run0 : Option (Grid 12) := box12134_13_gram227_run0Rows.map Grid.ofRows
private theorem box12134_13_gram227_run0_eq : (box12134_13_gram219_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_13_gram227_run0 := by decide +kernel

private theorem box12134_13_gram227_run : box12134_13_gram219_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_13_gram227_run0 :=
  box12134_13_gram227_run0_eq

private def box12134_13_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram227_run0 0 0 9 10 (160512369207272) false).map Grid.toRows)
private def box12134_13_gram227_left : Option (Grid 12) := box12134_13_gram227_leftRows.map Grid.ofRows
private theorem box12134_13_gram227_left_eq : splitChild? row12134Orientation.signs box12134_13_gram227_run0 0 0 9 10 (160512369207272) false = box12134_13_gram227_left := by decide +kernel

private def box12134_13_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram227_run0 0 0 9 10 (160512369207272) true).map Grid.toRows)
private def box12134_13_gram227_right : Option (Grid 12) := box12134_13_gram227_rightRows.map Grid.ofRows
private theorem box12134_13_gram227_right_eq : splitChild? row12134Orientation.signs box12134_13_gram227_run0 0 0 9 10 (160512369207272) true = box12134_13_gram227_right := by decide +kernel

private def box12134_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram227_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram228_run0 : Option (Grid 12) := box12134_13_gram228_run0Rows.map Grid.ofRows
private theorem box12134_13_gram228_run0_eq : (box12134_13_gram227_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram228_run0 := by decide +kernel

private theorem box12134_13_gram228_run : box12134_13_gram227_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram228_run0 :=
  box12134_13_gram228_run0_eq

private def box12134_13_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram228_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram228_left : Option (Grid 12) := box12134_13_gram228_leftRows.map Grid.ofRows
private theorem box12134_13_gram228_left_eq : splitChild? row12134Orientation.signs box12134_13_gram228_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram228_left := by decide +kernel

private def box12134_13_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram228_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram228_right : Option (Grid 12) := box12134_13_gram228_rightRows.map Grid.ofRows
private theorem box12134_13_gram228_right_eq : splitChild? row12134Orientation.signs box12134_13_gram228_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram228_right := by decide +kernel

private def box12134_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram228_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram229_run0 : Option (Grid 12) := box12134_13_gram229_run0Rows.map Grid.ofRows
private theorem box12134_13_gram229_run0_eq : (box12134_13_gram228_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram229_run0 := by decide +kernel

private theorem box12134_13_gram229_run : box12134_13_gram228_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram229_run0 :=
  box12134_13_gram229_run0_eq

private def box12134_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram229_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram229_left : Option (Grid 12) := box12134_13_gram229_leftRows.map Grid.ofRows
private theorem box12134_13_gram229_left_eq : splitChild? row12134Orientation.signs box12134_13_gram229_run0 0 0 3 9 (140980850685605) false = box12134_13_gram229_left := by decide +kernel

private def box12134_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram229_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram229_right : Option (Grid 12) := box12134_13_gram229_rightRows.map Grid.ofRows
private theorem box12134_13_gram229_right_eq : splitChild? row12134Orientation.signs box12134_13_gram229_run0 0 0 3 9 (140980850685605) true = box12134_13_gram229_right := by decide +kernel

private def box12134_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram229_left.bind (run row12134Orientation.signs 32 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391708191a48193a13091a4a09490a3a0734031a1304310a09470848493a0934031431090a490a3a073708140314310403143ba43a9b39887a3a8938193a0939031))).map Grid.toRows)
private def box12134_13_gram230_run0 : Option (Grid 12) := box12134_13_gram230_run0Rows.map Grid.ofRows
private theorem box12134_13_gram230_run0_eq : (box12134_13_gram229_left.bind (run row12134Orientation.signs 32 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391708191a48193a13091a4a09490a3a0734031a1304310a09470848493a0934031431090a490a3a073708140314310403143ba43a9b39887a3a8938193a0939031)) = box12134_13_gram230_run0 := by decide +kernel

private def box12134_13_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram230_run0.bind (run row12134Orientation.signs 19 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391))).map Grid.toRows)
private def box12134_13_gram230_run32 : Option (Grid 12) := box12134_13_gram230_run32Rows.map Grid.ofRows
private theorem box12134_13_gram230_run32_eq : (box12134_13_gram230_run0.bind (run row12134Orientation.signs 19 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391)) = box12134_13_gram230_run32 := by decide +kernel

private theorem box12134_13_gram230_run : box12134_13_gram229_left.bind (run row12134Orientation.signs 51 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391708191a48193a13091a4a09490a3a0734031a1304310a09470848493a0934031431090a490a3a073708140314310403143ba43a9b39887a3a8938193a0939031) = box12134_13_gram230_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391708191a48193a13091a4a09490a3a0734031a1304310a09470848493a0934031431090a490a3a073708140314310403143ba43a9b39887a3a8938193a0939031 box12134_13_gram230_run0_eq (box12134_13_gram230_run32_eq)

def box12134_13_gram230 : Tree 12 := .close 51 0xa093a073904140314390a3204310321091a490a4a094403121a0a1304310a09490a3a0734391708191a48193a13091a4a09490a3a0734031a1304310a09470848493a0934031431090a490a3a073708140314310403143ba43a9b39887a3a8938193a0939031
private theorem box12134_13_gram230_checked : box12134_13_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram229_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram230_run (by decide +kernel)

private def box12134_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram229_right.bind (run row12134Orientation.signs 11 0xb3a7b76575a3a07370819031539887a3a89381939183))).map Grid.toRows)
private def box12134_13_gram231_run0 : Option (Grid 12) := box12134_13_gram231_run0Rows.map Grid.ofRows
private theorem box12134_13_gram231_run0_eq : (box12134_13_gram229_right.bind (run row12134Orientation.signs 11 0xb3a7b76575a3a07370819031539887a3a89381939183)) = box12134_13_gram231_run0 := by decide +kernel

private theorem box12134_13_gram231_run : box12134_13_gram229_right.bind (run row12134Orientation.signs 11 0xb3a7b76575a3a07370819031539887a3a89381939183) = box12134_13_gram231_run0 :=
  box12134_13_gram231_run0_eq

private def box12134_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram231_run0 0 0 9 10 (139416754088111) false).map Grid.toRows)
private def box12134_13_gram231_left : Option (Grid 12) := box12134_13_gram231_leftRows.map Grid.ofRows
private theorem box12134_13_gram231_left_eq : splitChild? row12134Orientation.signs box12134_13_gram231_run0 0 0 9 10 (139416754088111) false = box12134_13_gram231_left := by decide +kernel

private def box12134_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram231_run0 0 0 9 10 (139416754088111) true).map Grid.toRows)
private def box12134_13_gram231_right : Option (Grid 12) := box12134_13_gram231_rightRows.map Grid.ofRows
private theorem box12134_13_gram231_right_eq : splitChild? row12134Orientation.signs box12134_13_gram231_run0 0 0 9 10 (139416754088111) true = box12134_13_gram231_right := by decide +kernel

private def box12134_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram231_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3))).map Grid.toRows)
private def box12134_13_gram232_run0 : Option (Grid 12) := box12134_13_gram232_run0Rows.map Grid.ofRows
private theorem box12134_13_gram232_run0_eq : (box12134_13_gram231_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3)) = box12134_13_gram232_run0 := by decide +kernel

private theorem box12134_13_gram232_run : box12134_13_gram231_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3) = box12134_13_gram232_run0 :=
  box12134_13_gram232_run0_eq

def box12134_13_gram232 : Tree 12 := .close 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3
private theorem box12134_13_gram232_checked : box12134_13_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram231_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram232_run (by decide +kernel)

private def box12134_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram231_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram233_run0 : Option (Grid 12) := box12134_13_gram233_run0Rows.map Grid.ofRows
private theorem box12134_13_gram233_run0_eq : (box12134_13_gram231_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893)) = box12134_13_gram233_run0 := by decide +kernel

private theorem box12134_13_gram233_run : box12134_13_gram231_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893) = box12134_13_gram233_run0 :=
  box12134_13_gram233_run0_eq

def box12134_13_gram233 : Tree 12 := .close 11 0xa09490a3a093a0737081403143bab4a943a987a3a893
private theorem box12134_13_gram233_checked : box12134_13_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram231_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram233_run (by decide +kernel)

def box12134_13_gram231 : Tree 12 := .split 11 0xb3a7b76575a3a07370819031539887a3a89381939183 9 10 (139416754088111) box12134_13_gram232 box12134_13_gram233
private theorem box12134_13_gram231_checked : box12134_13_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram229_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram231_run box12134_13_gram231_left_eq box12134_13_gram231_right_eq box12134_13_gram232_checked box12134_13_gram233_checked

def box12134_13_gram229 : Tree 12 := .split 1 0xb3a7 3 9 (140980850685605) box12134_13_gram230 box12134_13_gram231
private theorem box12134_13_gram229_checked : box12134_13_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram228_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram229_run box12134_13_gram229_left_eq box12134_13_gram229_right_eq box12134_13_gram230_checked box12134_13_gram231_checked

private def box12134_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram228_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_13_gram234_run0 : Option (Grid 12) := box12134_13_gram234_run0Rows.map Grid.ofRows
private theorem box12134_13_gram234_run0_eq : (box12134_13_gram228_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_13_gram234_run0 := by decide +kernel

private theorem box12134_13_gram234_run : box12134_13_gram228_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_13_gram234_run0 :=
  box12134_13_gram234_run0_eq

private def box12134_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram234_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram234_left : Option (Grid 12) := box12134_13_gram234_leftRows.map Grid.ofRows
private theorem box12134_13_gram234_left_eq : splitChild? row12134Orientation.signs box12134_13_gram234_run0 0 0 3 9 (140980850685605) false = box12134_13_gram234_left := by decide +kernel

private def box12134_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram234_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram234_right : Option (Grid 12) := box12134_13_gram234_rightRows.map Grid.ofRows
private theorem box12134_13_gram234_right_eq : splitChild? row12134Orientation.signs box12134_13_gram234_run0 0 0 3 9 (140980850685605) true = box12134_13_gram234_right := by decide +kernel

private def box12134_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram234_left.bind (run row12134Orientation.signs 8 0x94a3a9434310a39440314310403143a9))).map Grid.toRows)
private def box12134_13_gram235_run0 : Option (Grid 12) := box12134_13_gram235_run0Rows.map Grid.ofRows
private theorem box12134_13_gram235_run0_eq : (box12134_13_gram234_left.bind (run row12134Orientation.signs 8 0x94a3a9434310a39440314310403143a9)) = box12134_13_gram235_run0 := by decide +kernel

private theorem box12134_13_gram235_run : box12134_13_gram234_left.bind (run row12134Orientation.signs 8 0x94a3a9434310a39440314310403143a9) = box12134_13_gram235_run0 :=
  box12134_13_gram235_run0_eq

def box12134_13_gram235 : Tree 12 := .close 8 0x94a3a9434310a39440314310403143a9
private theorem box12134_13_gram235_checked : box12134_13_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram234_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram235_run (by decide +kernel)

private def box12134_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram234_right.bind (run row12134Orientation.signs 20 0x84934310408184934310408184934310408184934310408184934310403181934391917497839183))).map Grid.toRows)
private def box12134_13_gram236_run0 : Option (Grid 12) := box12134_13_gram236_run0Rows.map Grid.ofRows
private theorem box12134_13_gram236_run0_eq : (box12134_13_gram234_right.bind (run row12134Orientation.signs 20 0x84934310408184934310408184934310408184934310408184934310403181934391917497839183)) = box12134_13_gram236_run0 := by decide +kernel

private theorem box12134_13_gram236_run : box12134_13_gram234_right.bind (run row12134Orientation.signs 20 0x84934310408184934310408184934310408184934310408184934310403181934391917497839183) = box12134_13_gram236_run0 :=
  box12134_13_gram236_run0_eq

private def box12134_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram236_run0 0 0 9 10 (139416754088111) false).map Grid.toRows)
private def box12134_13_gram236_left : Option (Grid 12) := box12134_13_gram236_leftRows.map Grid.ofRows
private theorem box12134_13_gram236_left_eq : splitChild? row12134Orientation.signs box12134_13_gram236_run0 0 0 9 10 (139416754088111) false = box12134_13_gram236_left := by decide +kernel

private def box12134_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram236_run0 0 0 9 10 (139416754088111) true).map Grid.toRows)
private def box12134_13_gram236_right : Option (Grid 12) := box12134_13_gram236_rightRows.map Grid.ofRows
private theorem box12134_13_gram236_right_eq : splitChild? row12134Orientation.signs box12134_13_gram236_run0 0 0 9 10 (139416754088111) true = box12134_13_gram236_right := by decide +kernel

private def box12134_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram236_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram237_run0 : Option (Grid 12) := box12134_13_gram237_run0Rows.map Grid.ofRows
private theorem box12134_13_gram237_run0_eq : (box12134_13_gram236_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram237_run0 := by decide +kernel

private theorem box12134_13_gram237_run : box12134_13_gram236_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram237_run0 :=
  box12134_13_gram237_run0_eq

def box12134_13_gram237 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram237_checked : box12134_13_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram236_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram237_run (by decide +kernel)

private def box12134_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram236_right.bind (run row12134Orientation.signs 13 0xa0434031a3204310a210a094a09390414031431043a990a34081))).map Grid.toRows)
private def box12134_13_gram238_run0 : Option (Grid 12) := box12134_13_gram238_run0Rows.map Grid.ofRows
private theorem box12134_13_gram238_run0_eq : (box12134_13_gram236_right.bind (run row12134Orientation.signs 13 0xa0434031a3204310a210a094a09390414031431043a990a34081)) = box12134_13_gram238_run0 := by decide +kernel

private theorem box12134_13_gram238_run : box12134_13_gram236_right.bind (run row12134Orientation.signs 13 0xa0434031a3204310a210a094a09390414031431043a990a34081) = box12134_13_gram238_run0 :=
  box12134_13_gram238_run0_eq

def box12134_13_gram238 : Tree 12 := .close 13 0xa0434031a3204310a210a094a09390414031431043a990a34081
private theorem box12134_13_gram238_checked : box12134_13_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram236_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram238_run (by decide +kernel)

def box12134_13_gram236 : Tree 12 := .split 20 0x84934310408184934310408184934310408184934310408184934310403181934391917497839183 9 10 (139416754088111) box12134_13_gram237 box12134_13_gram238
private theorem box12134_13_gram236_checked : box12134_13_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram234_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram236_run box12134_13_gram236_left_eq box12134_13_gram236_right_eq box12134_13_gram237_checked box12134_13_gram238_checked

def box12134_13_gram234 : Tree 12 := .split 2 0x87a3a073 3 9 (140980850685605) box12134_13_gram235 box12134_13_gram236
private theorem box12134_13_gram234_checked : box12134_13_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram228_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram234_run box12134_13_gram234_left_eq box12134_13_gram234_right_eq box12134_13_gram235_checked box12134_13_gram236_checked

def box12134_13_gram228 : Tree 12 := .split 1 0xb4a9 3 10 (-50342003818984) box12134_13_gram229 box12134_13_gram234
private theorem box12134_13_gram228_checked : box12134_13_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram227_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram228_run box12134_13_gram228_left_eq box12134_13_gram228_right_eq box12134_13_gram229_checked box12134_13_gram234_checked

private def box12134_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram227_right.bind (run row12134Orientation.signs 26 0xa095958090a440314310a09890a4a09390414031431043914031917443919731a085917497ba97a5a895b76575a395ba53a991a4))).map Grid.toRows)
private def box12134_13_gram239_run0 : Option (Grid 12) := box12134_13_gram239_run0Rows.map Grid.ofRows
private theorem box12134_13_gram239_run0_eq : (box12134_13_gram227_right.bind (run row12134Orientation.signs 26 0xa095958090a440314310a09890a4a09390414031431043914031917443919731a085917497ba97a5a895b76575a395ba53a991a4)) = box12134_13_gram239_run0 := by decide +kernel

private theorem box12134_13_gram239_run : box12134_13_gram227_right.bind (run row12134Orientation.signs 26 0xa095958090a440314310a09890a4a09390414031431043914031917443919731a085917497ba97a5a895b76575a395ba53a991a4) = box12134_13_gram239_run0 :=
  box12134_13_gram239_run0_eq

def box12134_13_gram239 : Tree 12 := .close 26 0xa095958090a440314310a09890a4a09390414031431043914031917443919731a085917497ba97a5a895b76575a395ba53a991a4
private theorem box12134_13_gram239_checked : box12134_13_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram227_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram239_run (by decide +kernel)

def box12134_13_gram227 : Tree 12 := .split 1 0xa983 9 10 (160512369207272) box12134_13_gram228 box12134_13_gram239
private theorem box12134_13_gram227_checked : box12134_13_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram219_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram227_run box12134_13_gram227_left_eq box12134_13_gram227_right_eq box12134_13_gram228_checked box12134_13_gram239_checked

def box12134_13_gram219 : Tree 12 := .split 1 0xb398 3 10 (-73001715535640) box12134_13_gram220 box12134_13_gram227
private theorem box12134_13_gram219_checked : box12134_13_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram218_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram219_run box12134_13_gram219_left_eq box12134_13_gram219_right_eq box12134_13_gram220_checked box12134_13_gram227_checked

private def box12134_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram218_right.bind (run row12134Orientation.signs 2 0x53989183))).map Grid.toRows)
private def box12134_13_gram240_run0 : Option (Grid 12) := box12134_13_gram240_run0Rows.map Grid.ofRows
private theorem box12134_13_gram240_run0_eq : (box12134_13_gram218_right.bind (run row12134Orientation.signs 2 0x53989183)) = box12134_13_gram240_run0 := by decide +kernel

private theorem box12134_13_gram240_run : box12134_13_gram218_right.bind (run row12134Orientation.signs 2 0x53989183) = box12134_13_gram240_run0 :=
  box12134_13_gram240_run0_eq

private def box12134_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram240_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram240_left : Option (Grid 12) := box12134_13_gram240_leftRows.map Grid.ofRows
private theorem box12134_13_gram240_left_eq : splitChild? row12134Orientation.signs box12134_13_gram240_run0 0 0 3 10 (-73001715535640) false = box12134_13_gram240_left := by decide +kernel

private def box12134_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram240_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram240_right : Option (Grid 12) := box12134_13_gram240_rightRows.map Grid.ofRows
private theorem box12134_13_gram240_right_eq : splitChild? row12134Orientation.signs box12134_13_gram240_run0 0 0 3 10 (-73001715535640) true = box12134_13_gram240_right := by decide +kernel

private def box12134_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram240_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3))).map Grid.toRows)
private def box12134_13_gram241_run0 : Option (Grid 12) := box12134_13_gram241_run0Rows.map Grid.ofRows
private theorem box12134_13_gram241_run0_eq : (box12134_13_gram240_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3)) = box12134_13_gram241_run0 := by decide +kernel

private theorem box12134_13_gram241_run : box12134_13_gram240_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3) = box12134_13_gram241_run0 :=
  box12134_13_gram241_run0_eq

private def box12134_13_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram241_run0 0 0 9 10 (150268008172380) false).map Grid.toRows)
private def box12134_13_gram241_left : Option (Grid 12) := box12134_13_gram241_leftRows.map Grid.ofRows
private theorem box12134_13_gram241_left_eq : splitChild? row12134Orientation.signs box12134_13_gram241_run0 0 0 9 10 (150268008172380) false = box12134_13_gram241_left := by decide +kernel

private def box12134_13_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram241_run0 0 0 9 10 (150268008172380) true).map Grid.toRows)
private def box12134_13_gram241_right : Option (Grid 12) := box12134_13_gram241_rightRows.map Grid.ofRows
private theorem box12134_13_gram241_right_eq : splitChild? row12134Orientation.signs box12134_13_gram241_run0 0 0 9 10 (150268008172380) true = box12134_13_gram241_right := by decide +kernel

private def box12134_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram241_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894))).map Grid.toRows)
private def box12134_13_gram242_run0 : Option (Grid 12) := box12134_13_gram242_run0Rows.map Grid.ofRows
private theorem box12134_13_gram242_run0_eq : (box12134_13_gram241_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894)) = box12134_13_gram242_run0 := by decide +kernel

private theorem box12134_13_gram242_run : box12134_13_gram241_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894) = box12134_13_gram242_run0 :=
  box12134_13_gram242_run0_eq

private def box12134_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram242_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box12134_13_gram242_left : Option (Grid 12) := box12134_13_gram242_leftRows.map Grid.ofRows
private theorem box12134_13_gram242_left_eq : splitChild? row12134Orientation.signs box12134_13_gram242_run0 0 0 3 9 (186300274118917) false = box12134_13_gram242_left := by decide +kernel

private def box12134_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram242_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box12134_13_gram242_right : Option (Grid 12) := box12134_13_gram242_rightRows.map Grid.ofRows
private theorem box12134_13_gram242_right_eq : splitChild? row12134Orientation.signs box12134_13_gram242_run0 0 0 3 9 (186300274118917) true = box12134_13_gram242_right := by decide +kernel

private def box12134_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram242_left.bind (run row12134Orientation.signs 26 0x9174978391839741873181a0a890a194a09487a390a3978391838173a073708140818731a89087a390a3a89384938193a0939031))).map Grid.toRows)
private def box12134_13_gram243_run0 : Option (Grid 12) := box12134_13_gram243_run0Rows.map Grid.ofRows
private theorem box12134_13_gram243_run0_eq : (box12134_13_gram242_left.bind (run row12134Orientation.signs 26 0x9174978391839741873181a0a890a194a09487a390a3978391838173a073708140818731a89087a390a3a89384938193a0939031)) = box12134_13_gram243_run0 := by decide +kernel

private theorem box12134_13_gram243_run : box12134_13_gram242_left.bind (run row12134Orientation.signs 26 0x9174978391839741873181a0a890a194a09487a390a3978391838173a073708140818731a89087a390a3a89384938193a0939031) = box12134_13_gram243_run0 :=
  box12134_13_gram243_run0_eq

def box12134_13_gram243 : Tree 12 := .close 26 0x9174978391839741873181a0a890a194a09487a390a3978391838173a073708140818731a89087a390a3a89384938193a0939031
private theorem box12134_13_gram243_checked : box12134_13_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram242_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram243_run (by decide +kernel)

private def box12134_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram242_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093))).map Grid.toRows)
private def box12134_13_gram244_run0 : Option (Grid 12) := box12134_13_gram244_run0Rows.map Grid.ofRows
private theorem box12134_13_gram244_run0_eq : (box12134_13_gram242_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093)) = box12134_13_gram244_run0 := by decide +kernel

private theorem box12134_13_gram244_run : box12134_13_gram242_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093) = box12134_13_gram244_run0 :=
  box12134_13_gram244_run0_eq

def box12134_13_gram244 : Tree 12 := .close 6 0x30a1a081a19491a38193a093
private theorem box12134_13_gram244_checked : box12134_13_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram242_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram244_run (by decide +kernel)

def box12134_13_gram242 : Tree 12 := .split 9 0x403143baa073b3a17081b19487a3b4a9a894 3 9 (186300274118917) box12134_13_gram243 box12134_13_gram244
private theorem box12134_13_gram242_checked : box12134_13_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram241_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram242_run box12134_13_gram242_left_eq box12134_13_gram242_right_eq box12134_13_gram243_checked box12134_13_gram244_checked

private def box12134_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram241_right.bind (run row12134Orientation.signs 3 0x53a9539895a3))).map Grid.toRows)
private def box12134_13_gram245_run0 : Option (Grid 12) := box12134_13_gram245_run0Rows.map Grid.ofRows
private theorem box12134_13_gram245_run0_eq : (box12134_13_gram241_right.bind (run row12134Orientation.signs 3 0x53a9539895a3)) = box12134_13_gram245_run0 := by decide +kernel

private theorem box12134_13_gram245_run : box12134_13_gram241_right.bind (run row12134Orientation.signs 3 0x53a9539895a3) = box12134_13_gram245_run0 :=
  box12134_13_gram245_run0_eq

def box12134_13_gram245 : Tree 12 := .close 3 0x53a9539895a3
private theorem box12134_13_gram245_checked : box12134_13_gram245.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram241_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram245_run (by decide +kernel)

def box12134_13_gram241 : Tree 12 := .split 5 0x81939031b3a7a19491a3 9 10 (150268008172380) box12134_13_gram242 box12134_13_gram245
private theorem box12134_13_gram241_checked : box12134_13_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram240_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram241_run box12134_13_gram241_left_eq box12134_13_gram241_right_eq box12134_13_gram242_checked box12134_13_gram245_checked

private def box12134_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram240_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_13_gram246_run0 : Option (Grid 12) := box12134_13_gram246_run0Rows.map Grid.ofRows
private theorem box12134_13_gram246_run0_eq : (box12134_13_gram240_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_13_gram246_run0 := by decide +kernel

private theorem box12134_13_gram246_run : box12134_13_gram240_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_13_gram246_run0 :=
  box12134_13_gram246_run0_eq

private def box12134_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram246_run0 0 0 9 10 (154547421806372) false).map Grid.toRows)
private def box12134_13_gram246_left : Option (Grid 12) := box12134_13_gram246_leftRows.map Grid.ofRows
private theorem box12134_13_gram246_left_eq : splitChild? row12134Orientation.signs box12134_13_gram246_run0 0 0 9 10 (154547421806372) false = box12134_13_gram246_left := by decide +kernel

private def box12134_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram246_run0 0 0 9 10 (154547421806372) true).map Grid.toRows)
private def box12134_13_gram246_right : Option (Grid 12) := box12134_13_gram246_rightRows.map Grid.ofRows
private theorem box12134_13_gram246_right_eq : splitChild? row12134Orientation.signs box12134_13_gram246_run0 0 0 9 10 (154547421806372) true = box12134_13_gram246_right := by decide +kernel

private theorem box12134_13_gram247_run : box12134_13_gram246_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram246_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram246_left

private def box12134_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram246_left 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box12134_13_gram247_left : Option (Grid 12) := box12134_13_gram247_leftRows.map Grid.ofRows
private theorem box12134_13_gram247_left_eq : splitChild? row12134Orientation.signs box12134_13_gram246_left 0 0 3 9 (186300274118917) false = box12134_13_gram247_left := by decide +kernel

private def box12134_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram246_left 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box12134_13_gram247_right : Option (Grid 12) := box12134_13_gram247_rightRows.map Grid.ofRows
private theorem box12134_13_gram247_right_eq : splitChild? row12134Orientation.signs box12134_13_gram246_left 0 0 3 9 (186300274118917) true = box12134_13_gram247_right := by decide +kernel

private def box12134_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram247_left.bind (run row12134Orientation.signs 4 0x9031a19481939183))).map Grid.toRows)
private def box12134_13_gram248_run0 : Option (Grid 12) := box12134_13_gram248_run0Rows.map Grid.ofRows
private theorem box12134_13_gram248_run0_eq : (box12134_13_gram247_left.bind (run row12134Orientation.signs 4 0x9031a19481939183)) = box12134_13_gram248_run0 := by decide +kernel

private theorem box12134_13_gram248_run : box12134_13_gram247_left.bind (run row12134Orientation.signs 4 0x9031a19481939183) = box12134_13_gram248_run0 :=
  box12134_13_gram248_run0_eq

private def box12134_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram248_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram248_left : Option (Grid 12) := box12134_13_gram248_leftRows.map Grid.ofRows
private theorem box12134_13_gram248_left_eq : splitChild? row12134Orientation.signs box12134_13_gram248_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram248_left := by decide +kernel

private def box12134_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram248_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram248_right : Option (Grid 12) := box12134_13_gram248_rightRows.map Grid.ofRows
private theorem box12134_13_gram248_right_eq : splitChild? row12134Orientation.signs box12134_13_gram248_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram248_right := by decide +kernel

private def box12134_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram248_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093))).map Grid.toRows)
private def box12134_13_gram249_run0 : Option (Grid 12) := box12134_13_gram249_run0Rows.map Grid.ofRows
private theorem box12134_13_gram249_run0_eq : (box12134_13_gram248_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093)) = box12134_13_gram249_run0 := by decide +kernel

private theorem box12134_13_gram249_run : box12134_13_gram248_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093) = box12134_13_gram249_run0 :=
  box12134_13_gram249_run0_eq

private def box12134_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram249_run0 0 0 9 10 (136434280387661) false).map Grid.toRows)
private def box12134_13_gram249_left : Option (Grid 12) := box12134_13_gram249_leftRows.map Grid.ofRows
private theorem box12134_13_gram249_left_eq : splitChild? row12134Orientation.signs box12134_13_gram249_run0 0 0 9 10 (136434280387661) false = box12134_13_gram249_left := by decide +kernel

private def box12134_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram249_run0 0 0 9 10 (136434280387661) true).map Grid.toRows)
private def box12134_13_gram249_right : Option (Grid 12) := box12134_13_gram249_rightRows.map Grid.ofRows
private theorem box12134_13_gram249_right_eq : splitChild? row12134Orientation.signs box12134_13_gram249_run0 0 0 9 10 (136434280387661) true = box12134_13_gram249_right := by decide +kernel

private def box12134_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram249_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3))).map Grid.toRows)
private def box12134_13_gram250_run0 : Option (Grid 12) := box12134_13_gram250_run0Rows.map Grid.ofRows
private theorem box12134_13_gram250_run0_eq : (box12134_13_gram249_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3)) = box12134_13_gram250_run0 := by decide +kernel

private theorem box12134_13_gram250_run : box12134_13_gram249_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3) = box12134_13_gram250_run0 :=
  box12134_13_gram250_run0_eq

def box12134_13_gram250 : Tree 12 := .close 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3
private theorem box12134_13_gram250_checked : box12134_13_gram250.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram249_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram250_run (by decide +kernel)

private def box12134_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram249_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893))).map Grid.toRows)
private def box12134_13_gram251_run0 : Option (Grid 12) := box12134_13_gram251_run0Rows.map Grid.ofRows
private theorem box12134_13_gram251_run0_eq : (box12134_13_gram249_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893)) = box12134_13_gram251_run0 := by decide +kernel

private theorem box12134_13_gram251_run : box12134_13_gram249_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893) = box12134_13_gram251_run0 :=
  box12134_13_gram251_run0_eq

def box12134_13_gram251 : Tree 12 := .close 4 0xa081a031a194a893
private theorem box12134_13_gram251_checked : box12134_13_gram251.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram249_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram251_run (by decide +kernel)

def box12134_13_gram249 : Tree 12 := .split 5 0xa073708187a3a893a093 9 10 (136434280387661) box12134_13_gram250 box12134_13_gram251
private theorem box12134_13_gram249_checked : box12134_13_gram249.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram248_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram249_run box12134_13_gram249_left_eq box12134_13_gram249_right_eq box12134_13_gram250_checked box12134_13_gram251_checked

private def box12134_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram248_right.bind (run row12134Orientation.signs 9 0xa093439190319174978387a381a3a893a073))).map Grid.toRows)
private def box12134_13_gram252_run0 : Option (Grid 12) := box12134_13_gram252_run0Rows.map Grid.ofRows
private theorem box12134_13_gram252_run0_eq : (box12134_13_gram248_right.bind (run row12134Orientation.signs 9 0xa093439190319174978387a381a3a893a073)) = box12134_13_gram252_run0 := by decide +kernel

private theorem box12134_13_gram252_run : box12134_13_gram248_right.bind (run row12134Orientation.signs 9 0xa093439190319174978387a381a3a893a073) = box12134_13_gram252_run0 :=
  box12134_13_gram252_run0_eq

private def box12134_13_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram252_run0 0 0 9 10 (136434280387661) false).map Grid.toRows)
private def box12134_13_gram252_left : Option (Grid 12) := box12134_13_gram252_leftRows.map Grid.ofRows
private theorem box12134_13_gram252_left_eq : splitChild? row12134Orientation.signs box12134_13_gram252_run0 0 0 9 10 (136434280387661) false = box12134_13_gram252_left := by decide +kernel

private def box12134_13_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram252_run0 0 0 9 10 (136434280387661) true).map Grid.toRows)
private def box12134_13_gram252_right : Option (Grid 12) := box12134_13_gram252_rightRows.map Grid.ofRows
private theorem box12134_13_gram252_right_eq : splitChild? row12134Orientation.signs box12134_13_gram252_run0 0 0 9 10 (136434280387661) true = box12134_13_gram252_right := by decide +kernel

private def box12134_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram252_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram253_run0 : Option (Grid 12) := box12134_13_gram253_run0Rows.map Grid.ofRows
private theorem box12134_13_gram253_run0_eq : (box12134_13_gram252_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram253_run0 := by decide +kernel

private theorem box12134_13_gram253_run : box12134_13_gram252_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram253_run0 :=
  box12134_13_gram253_run0_eq

def box12134_13_gram253 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram253_checked : box12134_13_gram253.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram252_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram253_run (by decide +kernel)

private def box12134_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram252_right.bind (run row12134Orientation.signs 5 0xa320a031a194a081a890))).map Grid.toRows)
private def box12134_13_gram254_run0 : Option (Grid 12) := box12134_13_gram254_run0Rows.map Grid.ofRows
private theorem box12134_13_gram254_run0_eq : (box12134_13_gram252_right.bind (run row12134Orientation.signs 5 0xa320a031a194a081a890)) = box12134_13_gram254_run0 := by decide +kernel

private theorem box12134_13_gram254_run : box12134_13_gram252_right.bind (run row12134Orientation.signs 5 0xa320a031a194a081a890) = box12134_13_gram254_run0 :=
  box12134_13_gram254_run0_eq

def box12134_13_gram254 : Tree 12 := .close 5 0xa320a031a194a081a890
private theorem box12134_13_gram254_checked : box12134_13_gram254.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram252_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram254_run (by decide +kernel)

def box12134_13_gram252 : Tree 12 := .split 9 0xa093439190319174978387a381a3a893a073 9 10 (136434280387661) box12134_13_gram253 box12134_13_gram254
private theorem box12134_13_gram252_checked : box12134_13_gram252.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram248_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram252_run box12134_13_gram252_left_eq box12134_13_gram252_right_eq box12134_13_gram253_checked box12134_13_gram254_checked

def box12134_13_gram248 : Tree 12 := .split 4 0x9031a19481939183 3 10 (-50342003818984) box12134_13_gram249 box12134_13_gram252
private theorem box12134_13_gram248_checked : box12134_13_gram248.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram247_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram248_run box12134_13_gram248_left_eq box12134_13_gram248_right_eq box12134_13_gram249_checked box12134_13_gram252_checked

private def box12134_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram247_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a04190314031439884a143a1a194819391839083))).map Grid.toRows)
private def box12134_13_gram255_run0 : Option (Grid 12) := box12134_13_gram255_run0Rows.map Grid.ofRows
private theorem box12134_13_gram255_run0_eq : (box12134_13_gram247_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a04190314031439884a143a1a194819391839083)) = box12134_13_gram255_run0 := by decide +kernel

private theorem box12134_13_gram255_run : box12134_13_gram247_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a04190314031439884a143a1a194819391839083) = box12134_13_gram255_run0 :=
  box12134_13_gram255_run0_eq

def box12134_13_gram255 : Tree 12 := .close 21 0x32a1324142a021a04390a210421090a540a1a031a094a04190314031439884a143a1a194819391839083
private theorem box12134_13_gram255_checked : box12134_13_gram255.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram247_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram255_run (by decide +kernel)

def box12134_13_gram247 : Tree 12 := .split 0 0x0 3 9 (186300274118917) box12134_13_gram248 box12134_13_gram255
private theorem box12134_13_gram247_checked : box12134_13_gram247.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram246_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram247_run box12134_13_gram247_left_eq box12134_13_gram247_right_eq box12134_13_gram248_checked box12134_13_gram255_checked

private def box12134_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram246_right.bind (run row12134Orientation.signs 27 0xa32121303210a2972197729591749783758387a19271213097a532a5a8957295a1948193973195ba75a953a997a595a491a4a19492a3))).map Grid.toRows)
private def box12134_13_gram256_run0 : Option (Grid 12) := box12134_13_gram256_run0Rows.map Grid.ofRows
private theorem box12134_13_gram256_run0_eq : (box12134_13_gram246_right.bind (run row12134Orientation.signs 27 0xa32121303210a2972197729591749783758387a19271213097a532a5a8957295a1948193973195ba75a953a997a595a491a4a19492a3)) = box12134_13_gram256_run0 := by decide +kernel

private theorem box12134_13_gram256_run : box12134_13_gram246_right.bind (run row12134Orientation.signs 27 0xa32121303210a2972197729591749783758387a19271213097a532a5a8957295a1948193973195ba75a953a997a595a491a4a19492a3) = box12134_13_gram256_run0 :=
  box12134_13_gram256_run0_eq

def box12134_13_gram256 : Tree 12 := .close 27 0xa32121303210a2972197729591749783758387a19271213097a532a5a8957295a1948193973195ba75a953a997a595a491a4a19492a3
private theorem box12134_13_gram256_checked : box12134_13_gram256.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram246_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram256_run (by decide +kernel)

def box12134_13_gram246 : Tree 12 := .split 2 0x978387a3 9 10 (154547421806372) box12134_13_gram247 box12134_13_gram256
private theorem box12134_13_gram246_checked : box12134_13_gram246.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram240_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram246_run box12134_13_gram246_left_eq box12134_13_gram246_right_eq box12134_13_gram247_checked box12134_13_gram256_checked

def box12134_13_gram240 : Tree 12 := .split 2 0x53989183 3 10 (-73001715535640) box12134_13_gram241 box12134_13_gram246
private theorem box12134_13_gram240_checked : box12134_13_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram218_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram240_run box12134_13_gram240_left_eq box12134_13_gram240_right_eq box12134_13_gram241_checked box12134_13_gram246_checked

def box12134_13_gram218 : Tree 12 := .split 1 0x91a4 3 9 (163640562402261) box12134_13_gram219 box12134_13_gram240
theorem box12134_13_gram218_checked : box12134_13_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram218_run box12134_13_gram218_left_eq box12134_13_gram218_right_eq box12134_13_gram219_checked box12134_13_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
