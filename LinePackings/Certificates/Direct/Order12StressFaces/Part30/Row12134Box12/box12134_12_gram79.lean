module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram33_right.bind (run row12134Orientation.signs 4 0xb398539895ba91a4))).map Grid.toRows)
private def box12134_12_gram79_run0 : Option (Grid 12) := box12134_12_gram79_run0Rows.map Grid.ofRows
private theorem box12134_12_gram79_run0_eq : (box12134_12_gram33_right.bind (run row12134Orientation.signs 4 0xb398539895ba91a4)) = box12134_12_gram79_run0 := by decide +kernel

private theorem box12134_12_gram79_run : box12134_12_gram33_right.bind (run row12134Orientation.signs 4 0xb398539895ba91a4) = box12134_12_gram79_run0 :=
  box12134_12_gram79_run0_eq

private def box12134_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram79_run0 0 0 3 9 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram79_left : Option (Grid 12) := box12134_12_gram79_leftRows.map Grid.ofRows
private theorem box12134_12_gram79_left_eq : splitChild? row12134Orientation.signs box12134_12_gram79_run0 0 0 3 9 (72088758595503) false = box12134_12_gram79_left := by decide +kernel

private def box12134_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram79_run0 0 0 3 9 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram79_right : Option (Grid 12) := box12134_12_gram79_rightRows.map Grid.ofRows
private theorem box12134_12_gram79_right_eq : splitChild? row12134Orientation.signs box12134_12_gram79_run0 0 0 3 9 (72088758595503) true = box12134_12_gram79_right := by decide +kernel

private def box12134_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram79_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_12_gram80_run0 : Option (Grid 12) := box12134_12_gram80_run0Rows.map Grid.ofRows
private theorem box12134_12_gram80_run0_eq : (box12134_12_gram79_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_12_gram80_run0 := by decide +kernel

private theorem box12134_12_gram80_run : box12134_12_gram79_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_12_gram80_run0 :=
  box12134_12_gram80_run0_eq

private def box12134_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram80_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram80_left : Option (Grid 12) := box12134_12_gram80_leftRows.map Grid.ofRows
private theorem box12134_12_gram80_left_eq : splitChild? row12134Orientation.signs box12134_12_gram80_run0 0 0 3 10 (-72088758595504) false = box12134_12_gram80_left := by decide +kernel

private def box12134_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram80_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram80_right : Option (Grid 12) := box12134_12_gram80_rightRows.map Grid.ofRows
private theorem box12134_12_gram80_right_eq : splitChild? row12134Orientation.signs box12134_12_gram80_run0 0 0 3 10 (-72088758595504) true = box12134_12_gram80_right := by decide +kernel

private def box12134_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_12_gram81_run0 : Option (Grid 12) := box12134_12_gram81_run0Rows.map Grid.ofRows
private theorem box12134_12_gram81_run0_eq : (box12134_12_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_12_gram81_run0 := by decide +kernel

private theorem box12134_12_gram81_run : box12134_12_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_12_gram81_run0 :=
  box12134_12_gram81_run0_eq

private def box12134_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram81_run0 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram81_left : Option (Grid 12) := box12134_12_gram81_leftRows.map Grid.ofRows
private theorem box12134_12_gram81_left_eq : splitChild? row12134Orientation.signs box12134_12_gram81_run0 0 0 9 10 (163089952817594) false = box12134_12_gram81_left := by decide +kernel

private def box12134_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram81_run0 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram81_right : Option (Grid 12) := box12134_12_gram81_rightRows.map Grid.ofRows
private theorem box12134_12_gram81_right_eq : splitChild? row12134Orientation.signs box12134_12_gram81_run0 0 0 9 10 (163089952817594) true = box12134_12_gram81_right := by decide +kernel

private def box12134_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram81_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9))).map Grid.toRows)
private def box12134_12_gram82_run0 : Option (Grid 12) := box12134_12_gram82_run0Rows.map Grid.ofRows
private theorem box12134_12_gram82_run0_eq : (box12134_12_gram81_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9)) = box12134_12_gram82_run0 := by decide +kernel

private theorem box12134_12_gram82_run : box12134_12_gram81_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9) = box12134_12_gram82_run0 :=
  box12134_12_gram82_run0_eq

private def box12134_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram82_run0 0 0 3 9 (49338460039980) false).map Grid.toRows)
private def box12134_12_gram82_left : Option (Grid 12) := box12134_12_gram82_leftRows.map Grid.ofRows
private theorem box12134_12_gram82_left_eq : splitChild? row12134Orientation.signs box12134_12_gram82_run0 0 0 3 9 (49338460039980) false = box12134_12_gram82_left := by decide +kernel

private def box12134_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram82_run0 0 0 3 9 (49338460039980) true).map Grid.toRows)
private def box12134_12_gram82_right : Option (Grid 12) := box12134_12_gram82_rightRows.map Grid.ofRows
private theorem box12134_12_gram82_right_eq : splitChild? row12134Orientation.signs box12134_12_gram82_run0 0 0 3 9 (49338460039980) true = box12134_12_gram82_right := by decide +kernel

private def box12134_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram82_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893))).map Grid.toRows)
private def box12134_12_gram83_run0 : Option (Grid 12) := box12134_12_gram83_run0Rows.map Grid.ofRows
private theorem box12134_12_gram83_run0_eq : (box12134_12_gram82_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893)) = box12134_12_gram83_run0 := by decide +kernel

private theorem box12134_12_gram83_run : box12134_12_gram82_left.bind (run row12134Orientation.signs 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893) = box12134_12_gram83_run0 :=
  box12134_12_gram83_run0_eq

def box12134_12_gram83 : Tree 12 := .close 10 0xa3b9b3a7b794b394978343ba43b9b39487a3a893
private theorem box12134_12_gram83_checked : box12134_12_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram83_run (by decide +kernel)

private theorem box12134_12_gram84_run : box12134_12_gram82_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram82_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram82_right

private def box12134_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram82_right 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram84_left : Option (Grid 12) := box12134_12_gram84_leftRows.map Grid.ofRows
private theorem box12134_12_gram84_left_eq : splitChild? row12134Orientation.signs box12134_12_gram82_right 0 0 3 10 (-94839057151027) false = box12134_12_gram84_left := by decide +kernel

private def box12134_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram82_right 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram84_right : Option (Grid 12) := box12134_12_gram84_rightRows.map Grid.ofRows
private theorem box12134_12_gram84_right_eq : splitChild? row12134Orientation.signs box12134_12_gram82_right 0 0 3 10 (-94839057151027) true = box12134_12_gram84_right := by decide +kernel

private def box12134_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram84_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893))).map Grid.toRows)
private def box12134_12_gram85_run0 : Option (Grid 12) := box12134_12_gram85_run0Rows.map Grid.ofRows
private theorem box12134_12_gram85_run0_eq : (box12134_12_gram84_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893)) = box12134_12_gram85_run0 := by decide +kernel

private theorem box12134_12_gram85_run : box12134_12_gram84_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893) = box12134_12_gram85_run0 :=
  box12134_12_gram85_run0_eq

def box12134_12_gram85 : Tree 12 := .close 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893
private theorem box12134_12_gram85_checked : box12134_12_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram85_run (by decide +kernel)

private def box12134_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_12_gram86_run0 : Option (Grid 12) := box12134_12_gram86_run0Rows.map Grid.ofRows
private theorem box12134_12_gram86_run0_eq : (box12134_12_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_12_gram86_run0 := by decide +kernel

private theorem box12134_12_gram86_run : box12134_12_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_12_gram86_run0 :=
  box12134_12_gram86_run0_eq

def box12134_12_gram86 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_12_gram86_checked : box12134_12_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram86_run (by decide +kernel)

def box12134_12_gram84 : Tree 12 := .split 0 0x0 3 10 (-94839057151027) box12134_12_gram85 box12134_12_gram86
private theorem box12134_12_gram84_checked : box12134_12_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram84_run box12134_12_gram84_left_eq box12134_12_gram84_right_eq box12134_12_gram85_checked box12134_12_gram86_checked

def box12134_12_gram82 : Tree 12 := .split 5 0x43bab39497ba43bab4a9 3 9 (49338460039980) box12134_12_gram83 box12134_12_gram84
private theorem box12134_12_gram82_checked : box12134_12_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram82_run box12134_12_gram82_left_eq box12134_12_gram82_right_eq box12134_12_gram83_checked box12134_12_gram84_checked

private def box12134_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram81_right.bind (run row12134Orientation.signs 32 0xb1a4a1949174b1a3b4939783a183b3a143bab1a991a8a198b3a7b495b76575b4b19481949174817487a3a8938493817397ba54ba43ba54b9b4a984a997a8a39891a4a19487a3a893))).map Grid.toRows)
private def box12134_12_gram87_run0 : Option (Grid 12) := box12134_12_gram87_run0Rows.map Grid.ofRows
private theorem box12134_12_gram87_run0_eq : (box12134_12_gram81_right.bind (run row12134Orientation.signs 32 0xb1a4a1949174b1a3b4939783a183b3a143bab1a991a8a198b3a7b495b76575b4b19481949174817487a3a8938493817397ba54ba43ba54b9b4a984a997a8a39891a4a19487a3a893)) = box12134_12_gram87_run0 := by decide +kernel

private def box12134_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram87_run0.bind (run row12134Orientation.signs 4 0xb1a4a1949174b1a3))).map Grid.toRows)
private def box12134_12_gram87_run32 : Option (Grid 12) := box12134_12_gram87_run32Rows.map Grid.ofRows
private theorem box12134_12_gram87_run32_eq : (box12134_12_gram87_run0.bind (run row12134Orientation.signs 4 0xb1a4a1949174b1a3)) = box12134_12_gram87_run32 := by decide +kernel

private theorem box12134_12_gram87_run : box12134_12_gram81_right.bind (run row12134Orientation.signs 36 0xb1a4a1949174b1a3b4939783a183b3a143bab1a991a8a198b3a7b495b76575b4b19481949174817487a3a8938493817397ba54ba43ba54b9b4a984a997a8a39891a4a19487a3a893) = box12134_12_gram87_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xb1a4a1949174b1a3b4939783a183b3a143bab1a991a8a198b3a7b495b76575b4b19481949174817487a3a8938493817397ba54ba43ba54b9b4a984a997a8a39891a4a19487a3a893 box12134_12_gram87_run0_eq (box12134_12_gram87_run32_eq)

def box12134_12_gram87 : Tree 12 := .close 36 0xb1a4a1949174b1a3b4939783a183b3a143bab1a991a8a198b3a7b495b76575b4b19481949174817487a3a8938493817397ba54ba43ba54b9b4a984a997a8a39891a4a19487a3a893
private theorem box12134_12_gram87_checked : box12134_12_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram87_run (by decide +kernel)

def box12134_12_gram81 : Tree 12 := .split 1 0xb3a7 9 10 (163089952817594) box12134_12_gram82 box12134_12_gram87
private theorem box12134_12_gram81_checked : box12134_12_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram81_run box12134_12_gram81_left_eq box12134_12_gram81_right_eq box12134_12_gram82_checked box12134_12_gram87_checked

private def box12134_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram80_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983))).map Grid.toRows)
private def box12134_12_gram88_run0 : Option (Grid 12) := box12134_12_gram88_run0Rows.map Grid.ofRows
private theorem box12134_12_gram88_run0_eq : (box12134_12_gram80_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983)) = box12134_12_gram88_run0 := by decide +kernel

private theorem box12134_12_gram88_run : box12134_12_gram80_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983) = box12134_12_gram88_run0 :=
  box12134_12_gram88_run0_eq

private def box12134_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram88_run0 0 0 9 10 (150030426482069) false).map Grid.toRows)
private def box12134_12_gram88_left : Option (Grid 12) := box12134_12_gram88_leftRows.map Grid.ofRows
private theorem box12134_12_gram88_left_eq : splitChild? row12134Orientation.signs box12134_12_gram88_run0 0 0 9 10 (150030426482069) false = box12134_12_gram88_left := by decide +kernel

private def box12134_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram88_run0 0 0 9 10 (150030426482069) true).map Grid.toRows)
private def box12134_12_gram88_right : Option (Grid 12) := box12134_12_gram88_rightRows.map Grid.ofRows
private theorem box12134_12_gram88_right_eq : splitChild? row12134Orientation.signs box12134_12_gram88_run0 0 0 9 10 (150030426482069) true = box12134_12_gram88_right := by decide +kernel

private def box12134_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram88_left.bind (run row12134Orientation.signs 16 0x304143baa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_12_gram89_run0 : Option (Grid 12) := box12134_12_gram89_run0Rows.map Grid.ofRows
private theorem box12134_12_gram89_run0_eq : (box12134_12_gram88_left.bind (run row12134Orientation.signs 16 0x304143baa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9)) = box12134_12_gram89_run0 := by decide +kernel

private theorem box12134_12_gram89_run : box12134_12_gram88_left.bind (run row12134Orientation.signs 16 0x304143baa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9) = box12134_12_gram89_run0 :=
  box12134_12_gram89_run0_eq

def box12134_12_gram89 : Tree 12 := .close 16 0x304143baa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9
private theorem box12134_12_gram89_checked : box12134_12_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram89_run (by decide +kernel)

private def box12134_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram88_right.bind (run row12134Orientation.signs 12 0x849797a387a3a8938493a98397ba84a943a993a8a398a893))).map Grid.toRows)
private def box12134_12_gram90_run0 : Option (Grid 12) := box12134_12_gram90_run0Rows.map Grid.ofRows
private theorem box12134_12_gram90_run0_eq : (box12134_12_gram88_right.bind (run row12134Orientation.signs 12 0x849797a387a3a8938493a98397ba84a943a993a8a398a893)) = box12134_12_gram90_run0 := by decide +kernel

private theorem box12134_12_gram90_run : box12134_12_gram88_right.bind (run row12134Orientation.signs 12 0x849797a387a3a8938493a98397ba84a943a993a8a398a893) = box12134_12_gram90_run0 :=
  box12134_12_gram90_run0_eq

def box12134_12_gram90 : Tree 12 := .close 12 0x849797a387a3a8938493a98397ba84a943a993a8a398a893
private theorem box12134_12_gram90_checked : box12134_12_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram90_run (by decide +kernel)

def box12134_12_gram88 : Tree 12 := .split 4 0xb76575a3b3a7a983 9 10 (150030426482069) box12134_12_gram89 box12134_12_gram90
private theorem box12134_12_gram88_checked : box12134_12_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram88_run box12134_12_gram88_left_eq box12134_12_gram88_right_eq box12134_12_gram89_checked box12134_12_gram90_checked

def box12134_12_gram80 : Tree 12 := .split 1 0x5398 3 10 (-72088758595504) box12134_12_gram81 box12134_12_gram88
private theorem box12134_12_gram80_checked : box12134_12_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram80_run box12134_12_gram80_left_eq box12134_12_gram80_right_eq box12134_12_gram81_checked box12134_12_gram88_checked

private theorem box12134_12_gram91_run : box12134_12_gram79_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram79_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram79_right

private def box12134_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram79_right 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram91_left : Option (Grid 12) := box12134_12_gram91_leftRows.map Grid.ofRows
private theorem box12134_12_gram91_left_eq : splitChild? row12134Orientation.signs box12134_12_gram79_right 0 0 3 10 (-72088758595504) false = box12134_12_gram91_left := by decide +kernel

private def box12134_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram79_right 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram91_right : Option (Grid 12) := box12134_12_gram91_rightRows.map Grid.ofRows
private theorem box12134_12_gram91_right_eq : splitChild? row12134Orientation.signs box12134_12_gram79_right 0 0 3 10 (-72088758595504) true = box12134_12_gram91_right := by decide +kernel

private theorem box12134_12_gram92_run : box12134_12_gram91_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram91_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram91_left

private def box12134_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram91_left 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram92_left : Option (Grid 12) := box12134_12_gram92_leftRows.map Grid.ofRows
private theorem box12134_12_gram92_left_eq : splitChild? row12134Orientation.signs box12134_12_gram91_left 0 0 9 10 (163089952817594) false = box12134_12_gram92_left := by decide +kernel

private def box12134_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram91_left 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram92_right : Option (Grid 12) := box12134_12_gram92_rightRows.map Grid.ofRows
private theorem box12134_12_gram92_right_eq : splitChild? row12134Orientation.signs box12134_12_gram91_left 0 0 9 10 (163089952817594) true = box12134_12_gram92_right := by decide +kernel

private def box12134_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_12_gram93_run0 : Option (Grid 12) := box12134_12_gram93_run0Rows.map Grid.ofRows
private theorem box12134_12_gram93_run0_eq : (box12134_12_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_12_gram93_run0 := by decide +kernel

private theorem box12134_12_gram93_run : box12134_12_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_12_gram93_run0 :=
  box12134_12_gram93_run0_eq

private def box12134_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram93_run0 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram93_left : Option (Grid 12) := box12134_12_gram93_leftRows.map Grid.ofRows
private theorem box12134_12_gram93_left_eq : splitChild? row12134Orientation.signs box12134_12_gram93_run0 0 0 3 9 (94839057151026) false = box12134_12_gram93_left := by decide +kernel

private def box12134_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram93_run0 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram93_right : Option (Grid 12) := box12134_12_gram93_rightRows.map Grid.ofRows
private theorem box12134_12_gram93_right_eq : splitChild? row12134Orientation.signs box12134_12_gram93_run0 0 0 3 9 (94839057151026) true = box12134_12_gram93_right := by decide +kernel

private theorem box12134_12_gram94_run : box12134_12_gram93_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram93_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram93_left

private def box12134_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram93_left 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram94_left : Option (Grid 12) := box12134_12_gram94_leftRows.map Grid.ofRows
private theorem box12134_12_gram94_left_eq : splitChild? row12134Orientation.signs box12134_12_gram93_left 0 0 3 10 (-94839057151027) false = box12134_12_gram94_left := by decide +kernel

private def box12134_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram93_left 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram94_right : Option (Grid 12) := box12134_12_gram94_rightRows.map Grid.ofRows
private theorem box12134_12_gram94_right_eq : splitChild? row12134Orientation.signs box12134_12_gram93_left 0 0 3 10 (-94839057151027) true = box12134_12_gram94_right := by decide +kernel

private def box12134_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram94_left.bind (run row12134Orientation.signs 14 0x304143b9b3a7b794b3944391917497bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_12_gram95_run0 : Option (Grid 12) := box12134_12_gram95_run0Rows.map Grid.ofRows
private theorem box12134_12_gram95_run0_eq : (box12134_12_gram94_left.bind (run row12134Orientation.signs 14 0x304143b9b3a7b794b3944391917497bab79497839183817387a3a893)) = box12134_12_gram95_run0 := by decide +kernel

private theorem box12134_12_gram95_run : box12134_12_gram94_left.bind (run row12134Orientation.signs 14 0x304143b9b3a7b794b3944391917497bab79497839183817387a3a893) = box12134_12_gram95_run0 :=
  box12134_12_gram95_run0_eq

def box12134_12_gram95 : Tree 12 := .close 14 0x304143b9b3a7b794b3944391917497bab79497839183817387a3a893
private theorem box12134_12_gram95_checked : box12134_12_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram95_run (by decide +kernel)

private def box12134_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram94_right.bind (run row12134Orientation.signs 14 0x304143b9b3a7b7949783439187318193917497bab794978387a3a893))).map Grid.toRows)
private def box12134_12_gram96_run0 : Option (Grid 12) := box12134_12_gram96_run0Rows.map Grid.ofRows
private theorem box12134_12_gram96_run0_eq : (box12134_12_gram94_right.bind (run row12134Orientation.signs 14 0x304143b9b3a7b7949783439187318193917497bab794978387a3a893)) = box12134_12_gram96_run0 := by decide +kernel

private theorem box12134_12_gram96_run : box12134_12_gram94_right.bind (run row12134Orientation.signs 14 0x304143b9b3a7b7949783439187318193917497bab794978387a3a893) = box12134_12_gram96_run0 :=
  box12134_12_gram96_run0_eq

def box12134_12_gram96 : Tree 12 := .close 14 0x304143b9b3a7b7949783439187318193917497bab794978387a3a893
private theorem box12134_12_gram96_checked : box12134_12_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram96_run (by decide +kernel)

def box12134_12_gram94 : Tree 12 := .split 0 0x0 3 10 (-94839057151027) box12134_12_gram95 box12134_12_gram96
private theorem box12134_12_gram94_checked : box12134_12_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram94_run box12134_12_gram94_left_eq box12134_12_gram94_right_eq box12134_12_gram95_checked box12134_12_gram96_checked

private def box12134_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram93_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_12_gram97_run0 : Option (Grid 12) := box12134_12_gram97_run0Rows.map Grid.ofRows
private theorem box12134_12_gram97_run0_eq : (box12134_12_gram93_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_12_gram97_run0 := by decide +kernel

private theorem box12134_12_gram97_run : box12134_12_gram93_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_12_gram97_run0 :=
  box12134_12_gram97_run0_eq

private def box12134_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram97_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram97_left : Option (Grid 12) := box12134_12_gram97_leftRows.map Grid.ofRows
private theorem box12134_12_gram97_left_eq : splitChild? row12134Orientation.signs box12134_12_gram97_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram97_left := by decide +kernel

private def box12134_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram97_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram97_right : Option (Grid 12) := box12134_12_gram97_rightRows.map Grid.ofRows
private theorem box12134_12_gram97_right_eq : splitChild? row12134Orientation.signs box12134_12_gram97_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram97_right := by decide +kernel

private def box12134_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram97_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893))).map Grid.toRows)
private def box12134_12_gram98_run0 : Option (Grid 12) := box12134_12_gram98_run0Rows.map Grid.ofRows
private theorem box12134_12_gram98_run0_eq : (box12134_12_gram97_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893)) = box12134_12_gram98_run0 := by decide +kernel

private theorem box12134_12_gram98_run : box12134_12_gram97_left.bind (run row12134Orientation.signs 11 0x90a3a093a0739031a194978391837083817387a3a893) = box12134_12_gram98_run0 :=
  box12134_12_gram98_run0_eq

private def box12134_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram98_run0 0 0 9 10 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram98_left : Option (Grid 12) := box12134_12_gram98_leftRows.map Grid.ofRows
private theorem box12134_12_gram98_left_eq : splitChild? row12134Orientation.signs box12134_12_gram98_run0 0 0 9 10 (140339654262071) false = box12134_12_gram98_left := by decide +kernel

private def box12134_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram98_run0 0 0 9 10 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram98_right : Option (Grid 12) := box12134_12_gram98_rightRows.map Grid.ofRows
private theorem box12134_12_gram98_right_eq : splitChild? row12134Orientation.signs box12134_12_gram98_run0 0 0 9 10 (140339654262071) true = box12134_12_gram98_right := by decide +kernel

private def box12134_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram98_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b79497ba43bab4a9))).map Grid.toRows)
private def box12134_12_gram99_run0 : Option (Grid 12) := box12134_12_gram99_run0Rows.map Grid.ofRows
private theorem box12134_12_gram99_run0_eq : (box12134_12_gram98_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b79497ba43bab4a9)) = box12134_12_gram99_run0 := by decide +kernel

private theorem box12134_12_gram99_run : box12134_12_gram98_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b79497ba43bab4a9) = box12134_12_gram99_run0 :=
  box12134_12_gram99_run0_eq

def box12134_12_gram99 : Tree 12 := .close 6 0x43b9b3a7b79497ba43bab4a9
private theorem box12134_12_gram99_checked : box12134_12_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram99_run (by decide +kernel)

private def box12134_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram98_right.bind (run row12134Orientation.signs 8 0xa83181a7a194719487a3918381a0a890))).map Grid.toRows)
private def box12134_12_gram100_run0 : Option (Grid 12) := box12134_12_gram100_run0Rows.map Grid.ofRows
private theorem box12134_12_gram100_run0_eq : (box12134_12_gram98_right.bind (run row12134Orientation.signs 8 0xa83181a7a194719487a3918381a0a890)) = box12134_12_gram100_run0 := by decide +kernel

private theorem box12134_12_gram100_run : box12134_12_gram98_right.bind (run row12134Orientation.signs 8 0xa83181a7a194719487a3918381a0a890) = box12134_12_gram100_run0 :=
  box12134_12_gram100_run0_eq

def box12134_12_gram100 : Tree 12 := .close 8 0xa83181a7a194719487a3918381a0a890
private theorem box12134_12_gram100_checked : box12134_12_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram100_run (by decide +kernel)

def box12134_12_gram98 : Tree 12 := .split 11 0x90a3a093a0739031a194978391837083817387a3a893 9 10 (140339654262071) box12134_12_gram99 box12134_12_gram100
private theorem box12134_12_gram98_checked : box12134_12_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram98_run box12134_12_gram98_left_eq box12134_12_gram98_right_eq box12134_12_gram99_checked box12134_12_gram100_checked

private def box12134_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram97_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893))).map Grid.toRows)
private def box12134_12_gram101_run0 : Option (Grid 12) := box12134_12_gram101_run0Rows.map Grid.ofRows
private theorem box12134_12_gram101_run0_eq : (box12134_12_gram97_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893)) = box12134_12_gram101_run0 := by decide +kernel

private theorem box12134_12_gram101_run : box12134_12_gram97_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893) = box12134_12_gram101_run0 :=
  box12134_12_gram101_run0_eq

private def box12134_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram101_run0 0 0 9 10 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram101_left : Option (Grid 12) := box12134_12_gram101_leftRows.map Grid.ofRows
private theorem box12134_12_gram101_left_eq : splitChild? row12134Orientation.signs box12134_12_gram101_run0 0 0 9 10 (140339654262071) false = box12134_12_gram101_left := by decide +kernel

private def box12134_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram101_run0 0 0 9 10 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram101_right : Option (Grid 12) := box12134_12_gram101_rightRows.map Grid.ofRows
private theorem box12134_12_gram101_right_eq : splitChild? row12134Orientation.signs box12134_12_gram101_run0 0 0 9 10 (140339654262071) true = box12134_12_gram101_right := by decide +kernel

private def box12134_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram101_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_12_gram102_run0 : Option (Grid 12) := box12134_12_gram102_run0Rows.map Grid.ofRows
private theorem box12134_12_gram102_run0_eq : (box12134_12_gram101_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9)) = box12134_12_gram102_run0 := by decide +kernel

private theorem box12134_12_gram102_run : box12134_12_gram101_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9) = box12134_12_gram102_run0 :=
  box12134_12_gram102_run0_eq

def box12134_12_gram102 : Tree 12 := .close 7 0x43b9b3a7b794b39497ba43bab4a9
private theorem box12134_12_gram102_checked : box12134_12_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram102_run (by decide +kernel)

private def box12134_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a39183817397ba91a4a19487a3a893))).map Grid.toRows)
private def box12134_12_gram103_run0 : Option (Grid 12) := box12134_12_gram103_run0Rows.map Grid.ofRows
private theorem box12134_12_gram103_run0_eq : (box12134_12_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a39183817397ba91a4a19487a3a893)) = box12134_12_gram103_run0 := by decide +kernel

private theorem box12134_12_gram103_run : box12134_12_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a194917481a39183817397ba91a4a19487a3a893) = box12134_12_gram103_run0 :=
  box12134_12_gram103_run0_eq

def box12134_12_gram103 : Tree 12 := .close 12 0x319881a7a194917481a39183817397ba91a4a19487a3a893
private theorem box12134_12_gram103_checked : box12134_12_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram103_run (by decide +kernel)

def box12134_12_gram101 : Tree 12 := .split 6 0x978391838173b3a787a3a893 9 10 (140339654262071) box12134_12_gram102 box12134_12_gram103
private theorem box12134_12_gram101_checked : box12134_12_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram101_run box12134_12_gram101_left_eq box12134_12_gram101_right_eq box12134_12_gram102_checked box12134_12_gram103_checked

def box12134_12_gram97 : Tree 12 := .split 1 0x8193 3 10 (-94839057151027) box12134_12_gram98 box12134_12_gram101
private theorem box12134_12_gram97_checked : box12134_12_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram97_run box12134_12_gram97_left_eq box12134_12_gram97_right_eq box12134_12_gram98_checked box12134_12_gram101_checked

def box12134_12_gram93 : Tree 12 := .split 2 0x97bab4a9 3 9 (94839057151026) box12134_12_gram94 box12134_12_gram97
private theorem box12134_12_gram93_checked : box12134_12_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram93_run box12134_12_gram93_left_eq box12134_12_gram93_right_eq box12134_12_gram94_checked box12134_12_gram97_checked

private def box12134_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram92_right.bind (run row12134Orientation.signs 10 0xa09595809031917497ba97a891a4a19487a3a893))).map Grid.toRows)
private def box12134_12_gram104_run0 : Option (Grid 12) := box12134_12_gram104_run0Rows.map Grid.ofRows
private theorem box12134_12_gram104_run0_eq : (box12134_12_gram92_right.bind (run row12134Orientation.signs 10 0xa09595809031917497ba97a891a4a19487a3a893)) = box12134_12_gram104_run0 := by decide +kernel

private theorem box12134_12_gram104_run : box12134_12_gram92_right.bind (run row12134Orientation.signs 10 0xa09595809031917497ba97a891a4a19487a3a893) = box12134_12_gram104_run0 :=
  box12134_12_gram104_run0_eq

def box12134_12_gram104 : Tree 12 := .close 10 0xa09595809031917497ba97a891a4a19487a3a893
private theorem box12134_12_gram104_checked : box12134_12_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram104_run (by decide +kernel)

def box12134_12_gram92 : Tree 12 := .split 0 0x0 9 10 (163089952817594) box12134_12_gram93 box12134_12_gram104
private theorem box12134_12_gram92_checked : box12134_12_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram92_run box12134_12_gram92_left_eq box12134_12_gram92_right_eq box12134_12_gram93_checked box12134_12_gram104_checked

private theorem box12134_12_gram105_run : box12134_12_gram91_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram91_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram91_right

private def box12134_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram91_right 0 0 9 10 (162535470301252) false).map Grid.toRows)
private def box12134_12_gram105_left : Option (Grid 12) := box12134_12_gram105_leftRows.map Grid.ofRows
private theorem box12134_12_gram105_left_eq : splitChild? row12134Orientation.signs box12134_12_gram91_right 0 0 9 10 (162535470301252) false = box12134_12_gram105_left := by decide +kernel

private def box12134_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram91_right 0 0 9 10 (162535470301252) true).map Grid.toRows)
private def box12134_12_gram105_right : Option (Grid 12) := box12134_12_gram105_rightRows.map Grid.ofRows
private theorem box12134_12_gram105_right_eq : splitChild? row12134Orientation.signs box12134_12_gram91_right 0 0 9 10 (162535470301252) true = box12134_12_gram105_right := by decide +kernel

private def box12134_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_12_gram106_run0 : Option (Grid 12) := box12134_12_gram106_run0Rows.map Grid.ofRows
private theorem box12134_12_gram106_run0_eq : (box12134_12_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9)) = box12134_12_gram106_run0 := by decide +kernel

private theorem box12134_12_gram106_run : box12134_12_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9) = box12134_12_gram106_run0 :=
  box12134_12_gram106_run0_eq

private def box12134_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram106_run0 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram106_left : Option (Grid 12) := box12134_12_gram106_leftRows.map Grid.ofRows
private theorem box12134_12_gram106_left_eq : splitChild? row12134Orientation.signs box12134_12_gram106_run0 0 0 3 9 (94839057151026) false = box12134_12_gram106_left := by decide +kernel

private def box12134_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram106_run0 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram106_right : Option (Grid 12) := box12134_12_gram106_rightRows.map Grid.ofRows
private theorem box12134_12_gram106_right_eq : splitChild? row12134Orientation.signs box12134_12_gram106_run0 0 0 3 9 (94839057151026) true = box12134_12_gram106_right := by decide +kernel

private def box12134_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram106_left.bind (run row12134Orientation.signs 20 0xa943431093ba43baa3b9b3a9b3a7b765a39475a3403153404310a39440314310b394403143a95398))).map Grid.toRows)
private def box12134_12_gram107_run0 : Option (Grid 12) := box12134_12_gram107_run0Rows.map Grid.ofRows
private theorem box12134_12_gram107_run0_eq : (box12134_12_gram106_left.bind (run row12134Orientation.signs 20 0xa943431093ba43baa3b9b3a9b3a7b765a39475a3403153404310a39440314310b394403143a95398)) = box12134_12_gram107_run0 := by decide +kernel

private theorem box12134_12_gram107_run : box12134_12_gram106_left.bind (run row12134Orientation.signs 20 0xa943431093ba43baa3b9b3a9b3a7b765a39475a3403153404310a39440314310b394403143a95398) = box12134_12_gram107_run0 :=
  box12134_12_gram107_run0_eq

def box12134_12_gram107 : Tree 12 := .close 20 0xa943431093ba43baa3b9b3a9b3a7b765a39475a3403153404310a39440314310b394403143a95398
private theorem box12134_12_gram107_checked : box12134_12_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram107_run (by decide +kernel)

private def box12134_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram106_right.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7b765a394708487a375a3a8938493904340315340431043bab3a9b3a7b765b394a39475a34031534043105098a3949043403143104031431043a9903140314310))).map Grid.toRows)
private def box12134_12_gram108_run0 : Option (Grid 12) := box12134_12_gram108_run0Rows.map Grid.ofRows
private theorem box12134_12_gram108_run0_eq : (box12134_12_gram106_right.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7b765a394708487a375a3a8938493904340315340431043bab3a9b3a7b765b394a39475a34031534043105098a3949043403143104031431043a9903140314310)) = box12134_12_gram108_run0 := by decide +kernel

private def box12134_12_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_run0.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7))).map Grid.toRows)
private def box12134_12_gram108_run32 : Option (Grid 12) := box12134_12_gram108_run32Rows.map Grid.ofRows
private theorem box12134_12_gram108_run32_eq : (box12134_12_gram108_run0.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7)) = box12134_12_gram108_run32 := by decide +kernel

private def box12134_12_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_run32.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394))).map Grid.toRows)
private def box12134_12_gram108_run64 : Option (Grid 12) := box12134_12_gram108_run64Rows.map Grid.ofRows
private theorem box12134_12_gram108_run64_eq : (box12134_12_gram108_run32.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394)) = box12134_12_gram108_run64 := by decide +kernel

private def box12134_12_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_run64.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a3))).map Grid.toRows)
private def box12134_12_gram108_run96 : Option (Grid 12) := box12134_12_gram108_run96Rows.map Grid.ofRows
private theorem box12134_12_gram108_run96_eq : (box12134_12_gram108_run64.bind (run row12134Orientation.signs 32 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a3)) = box12134_12_gram108_run96 := by decide +kernel

private def box12134_12_gram108_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_run96.bind (run row12134Orientation.signs 13 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9))).map Grid.toRows)
private def box12134_12_gram108_run128 : Option (Grid 12) := box12134_12_gram108_run128Rows.map Grid.ofRows
private theorem box12134_12_gram108_run128_eq : (box12134_12_gram108_run96.bind (run row12134Orientation.signs 13 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9)) = box12134_12_gram108_run128 := by decide +kernel

private theorem box12134_12_gram108_run : box12134_12_gram106_right.bind (run row12134Orientation.signs 141 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7b765a394708487a375a3a8938493904340315340431043bab3a9b3a7b765b394a39475a34031534043105098a3949043403143104031431043a9903140314310) = box12134_12_gram108_run128 :=
  run_from_eq row12134Orientation.signs 32 109 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7b765a394708487a375a3a8938493904340315340431043bab3a9b3a7b765b394a39475a34031534043105098a3949043403143104031431043a9903140314310 box12134_12_gram108_run0_eq (run_from_eq row12134Orientation.signs 32 77 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7 box12134_12_gram108_run32_eq (run_from_eq row12134Orientation.signs 32 45 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394 box12134_12_gram108_run64_eq (run_from_eq row12134Orientation.signs 32 13 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a3 box12134_12_gram108_run96_eq (box12134_12_gram108_run128_eq))))

private def box12134_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram108_run128 0 0 9 10 (140062413003900) false).map Grid.toRows)
private def box12134_12_gram108_left : Option (Grid 12) := box12134_12_gram108_leftRows.map Grid.ofRows
private theorem box12134_12_gram108_left_eq : splitChild? row12134Orientation.signs box12134_12_gram108_run128 0 0 9 10 (140062413003900) false = box12134_12_gram108_left := by decide +kernel

private def box12134_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram108_run128 0 0 9 10 (140062413003900) true).map Grid.toRows)
private def box12134_12_gram108_right : Option (Grid 12) := box12134_12_gram108_rightRows.map Grid.ofRows
private theorem box12134_12_gram108_right_eq : splitChild? row12134Orientation.signs box12134_12_gram108_run128 0 0 9 10 (140062413003900) true = box12134_12_gram108_right := by decide +kernel

private def box12134_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7a394))).map Grid.toRows)
private def box12134_12_gram109_run0 : Option (Grid 12) := box12134_12_gram109_run0Rows.map Grid.ofRows
private theorem box12134_12_gram109_run0_eq : (box12134_12_gram108_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7a394)) = box12134_12_gram109_run0 := by decide +kernel

private theorem box12134_12_gram109_run : box12134_12_gram108_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3a7a394) = box12134_12_gram109_run0 :=
  box12134_12_gram109_run0_eq

def box12134_12_gram109 : Tree 12 := .close 4 0xa3b9b3a9b3a7a394
private theorem box12134_12_gram109_checked : box12134_12_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram109_run (by decide +kernel)

private def box12134_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram108_right.bind (run row12134Orientation.signs 8 0x90a5a094a9b390a3a073403195804310))).map Grid.toRows)
private def box12134_12_gram110_run0 : Option (Grid 12) := box12134_12_gram110_run0Rows.map Grid.ofRows
private theorem box12134_12_gram110_run0_eq : (box12134_12_gram108_right.bind (run row12134Orientation.signs 8 0x90a5a094a9b390a3a073403195804310)) = box12134_12_gram110_run0 := by decide +kernel

private theorem box12134_12_gram110_run : box12134_12_gram108_right.bind (run row12134Orientation.signs 8 0x90a5a094a9b390a3a073403195804310) = box12134_12_gram110_run0 :=
  box12134_12_gram110_run0_eq

def box12134_12_gram110 : Tree 12 := .close 8 0x90a5a094a9b390a3a073403195804310
private theorem box12134_12_gram110_checked : box12134_12_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram110_run (by decide +kernel)

def box12134_12_gram108 : Tree 12 := .split 141 0xb3a9b3a7b76590a4a39475a3a073439170814031431043bab3a9539891a4a39495a3819340319580a130431043bab3a9539890a4a394a094917490a39783a07340319580431097ba43bab3a9b3a7b76590a4a394708487a375a380a3a8938493a093a07340318490431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a073403184909580431043bab3a95398b3a7b76590a4a394708487a375a3a8938493a0734031849095805340431043bab3a95098b3a7b76590a4a394708487a375a3a8938493a093a07340315340431043bab3a95098b3a7b765a394708487a375a3a8938493904340315340431043bab3a9b3a7b765b394a39475a34031534043105098a3949043403143104031431043a9903140314310 9 10 (140062413003900) box12134_12_gram109 box12134_12_gram110
private theorem box12134_12_gram108_checked : box12134_12_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram108_run box12134_12_gram108_left_eq box12134_12_gram108_right_eq box12134_12_gram109_checked box12134_12_gram110_checked

def box12134_12_gram106 : Tree 12 := .split 11 0x403143104031431040314310403143104031b4a943a9 3 9 (94839057151026) box12134_12_gram107 box12134_12_gram108
private theorem box12134_12_gram106_checked : box12134_12_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram106_run box12134_12_gram106_left_eq box12134_12_gram106_right_eq box12134_12_gram107_checked box12134_12_gram108_checked

private def box12134_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram105_right.bind (run row12134Orientation.signs 9 0xa09595809031917497a597ba95ba91a4a194))).map Grid.toRows)
private def box12134_12_gram111_run0 : Option (Grid 12) := box12134_12_gram111_run0Rows.map Grid.ofRows
private theorem box12134_12_gram111_run0_eq : (box12134_12_gram105_right.bind (run row12134Orientation.signs 9 0xa09595809031917497a597ba95ba91a4a194)) = box12134_12_gram111_run0 := by decide +kernel

private theorem box12134_12_gram111_run : box12134_12_gram105_right.bind (run row12134Orientation.signs 9 0xa09595809031917497a597ba95ba91a4a194) = box12134_12_gram111_run0 :=
  box12134_12_gram111_run0_eq

def box12134_12_gram111 : Tree 12 := .close 9 0xa09595809031917497a597ba95ba91a4a194
private theorem box12134_12_gram111_checked : box12134_12_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram111_run (by decide +kernel)

def box12134_12_gram105 : Tree 12 := .split 0 0x0 9 10 (162535470301252) box12134_12_gram106 box12134_12_gram111
private theorem box12134_12_gram105_checked : box12134_12_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram105_run box12134_12_gram105_left_eq box12134_12_gram105_right_eq box12134_12_gram106_checked box12134_12_gram111_checked

def box12134_12_gram91 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12134_12_gram92 box12134_12_gram105
private theorem box12134_12_gram91_checked : box12134_12_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram91_run box12134_12_gram91_left_eq box12134_12_gram91_right_eq box12134_12_gram92_checked box12134_12_gram105_checked

def box12134_12_gram79 : Tree 12 := .split 4 0xb398539895ba91a4 3 9 (72088758595503) box12134_12_gram80 box12134_12_gram91
theorem box12134_12_gram79_checked : box12134_12_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram79_run box12134_12_gram79_left_eq box12134_12_gram79_right_eq box12134_12_gram80_checked box12134_12_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
