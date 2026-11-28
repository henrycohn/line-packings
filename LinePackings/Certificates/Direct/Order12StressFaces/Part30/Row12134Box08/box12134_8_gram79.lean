module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram43_right.bind (run row12134Orientation.signs 3 0x539895ba91a4))).map Grid.toRows)
private def box12134_8_gram79_run0 : Option (Grid 12) := box12134_8_gram79_run0Rows.map Grid.ofRows
private theorem box12134_8_gram79_run0_eq : (box12134_8_gram43_right.bind (run row12134Orientation.signs 3 0x539895ba91a4)) = box12134_8_gram79_run0 := by decide +kernel

private theorem box12134_8_gram79_run : box12134_8_gram43_right.bind (run row12134Orientation.signs 3 0x539895ba91a4) = box12134_8_gram79_run0 :=
  box12134_8_gram79_run0_eq

private def box12134_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram79_run0 0 0 3 9 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram79_left : Option (Grid 12) := box12134_8_gram79_leftRows.map Grid.ofRows
private theorem box12134_8_gram79_left_eq : splitChild? row12134Orientation.signs box12134_8_gram79_run0 0 0 3 9 (68451477373796) false = box12134_8_gram79_left := by decide +kernel

private def box12134_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram79_run0 0 0 3 9 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram79_right : Option (Grid 12) := box12134_8_gram79_rightRows.map Grid.ofRows
private theorem box12134_8_gram79_right_eq : splitChild? row12134Orientation.signs box12134_8_gram79_run0 0 0 3 9 (68451477373796) true = box12134_8_gram79_right := by decide +kernel

private def box12134_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram79_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_8_gram80_run0 : Option (Grid 12) := box12134_8_gram80_run0Rows.map Grid.ofRows
private theorem box12134_8_gram80_run0_eq : (box12134_8_gram79_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_8_gram80_run0 := by decide +kernel

private theorem box12134_8_gram80_run : box12134_8_gram79_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_8_gram80_run0 :=
  box12134_8_gram80_run0_eq

private def box12134_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram80_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram80_left : Option (Grid 12) := box12134_8_gram80_leftRows.map Grid.ofRows
private theorem box12134_8_gram80_left_eq : splitChild? row12134Orientation.signs box12134_8_gram80_run0 0 0 3 10 (-68451477373796) false = box12134_8_gram80_left := by decide +kernel

private def box12134_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram80_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram80_right : Option (Grid 12) := box12134_8_gram80_rightRows.map Grid.ofRows
private theorem box12134_8_gram80_right_eq : splitChild? row12134Orientation.signs box12134_8_gram80_run0 0 0 3 10 (-68451477373796) true = box12134_8_gram80_right := by decide +kernel

private def box12134_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_8_gram81_run0 : Option (Grid 12) := box12134_8_gram81_run0Rows.map Grid.ofRows
private theorem box12134_8_gram81_run0_eq : (box12134_8_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_8_gram81_run0 := by decide +kernel

private theorem box12134_8_gram81_run : box12134_8_gram80_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_8_gram81_run0 :=
  box12134_8_gram81_run0_eq

private def box12134_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram81_run0 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram81_left : Option (Grid 12) := box12134_8_gram81_leftRows.map Grid.ofRows
private theorem box12134_8_gram81_left_eq : splitChild? row12134Orientation.signs box12134_8_gram81_run0 0 0 9 10 (160892363325204) false = box12134_8_gram81_left := by decide +kernel

private def box12134_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram81_run0 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram81_right : Option (Grid 12) := box12134_8_gram81_rightRows.map Grid.ofRows
private theorem box12134_8_gram81_right_eq : splitChild? row12134Orientation.signs box12134_8_gram81_run0 0 0 9 10 (160892363325204) true = box12134_8_gram81_right := by decide +kernel

private def box12134_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram81_left.bind (run row12134Orientation.signs 14 0x43bab39443bab39443bab39443bab39443bab39443bab39497bab4a9))).map Grid.toRows)
private def box12134_8_gram82_run0 : Option (Grid 12) := box12134_8_gram82_run0Rows.map Grid.ofRows
private theorem box12134_8_gram82_run0_eq : (box12134_8_gram81_left.bind (run row12134Orientation.signs 14 0x43bab39443bab39443bab39443bab39443bab39443bab39497bab4a9)) = box12134_8_gram82_run0 := by decide +kernel

private theorem box12134_8_gram82_run : box12134_8_gram81_left.bind (run row12134Orientation.signs 14 0x43bab39443bab39443bab39443bab39443bab39443bab39497bab4a9) = box12134_8_gram82_run0 :=
  box12134_8_gram82_run0_eq

private def box12134_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram82_run0 0 0 3 9 (45341255885944) false).map Grid.toRows)
private def box12134_8_gram82_left : Option (Grid 12) := box12134_8_gram82_leftRows.map Grid.ofRows
private theorem box12134_8_gram82_left_eq : splitChild? row12134Orientation.signs box12134_8_gram82_run0 0 0 3 9 (45341255885944) false = box12134_8_gram82_left := by decide +kernel

private def box12134_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram82_run0 0 0 3 9 (45341255885944) true).map Grid.toRows)
private def box12134_8_gram82_right : Option (Grid 12) := box12134_8_gram82_rightRows.map Grid.ofRows
private theorem box12134_8_gram82_right_eq : splitChild? row12134Orientation.signs box12134_8_gram82_run0 0 0 3 9 (45341255885944) true = box12134_8_gram82_right := by decide +kernel

private def box12134_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram82_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893))).map Grid.toRows)
private def box12134_8_gram83_run0 : Option (Grid 12) := box12134_8_gram83_run0Rows.map Grid.ofRows
private theorem box12134_8_gram83_run0_eq : (box12134_8_gram82_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893)) = box12134_8_gram83_run0 := by decide +kernel

private theorem box12134_8_gram83_run : box12134_8_gram82_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893) = box12134_8_gram83_run0 :=
  box12134_8_gram83_run0_eq

def box12134_8_gram83 : Tree 12 := .close 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893
private theorem box12134_8_gram83_checked : box12134_8_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram83_run (by decide +kernel)

private theorem box12134_8_gram84_run : box12134_8_gram82_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram82_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram82_right

private def box12134_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram82_right 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram84_left : Option (Grid 12) := box12134_8_gram84_leftRows.map Grid.ofRows
private theorem box12134_8_gram84_left_eq : splitChild? row12134Orientation.signs box12134_8_gram82_right 0 0 3 10 (-91561698861648) false = box12134_8_gram84_left := by decide +kernel

private def box12134_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram82_right 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram84_right : Option (Grid 12) := box12134_8_gram84_rightRows.map Grid.ofRows
private theorem box12134_8_gram84_right_eq : splitChild? row12134Orientation.signs box12134_8_gram82_right 0 0 3 10 (-91561698861648) true = box12134_8_gram84_right := by decide +kernel

private def box12134_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram84_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893))).map Grid.toRows)
private def box12134_8_gram85_run0 : Option (Grid 12) := box12134_8_gram85_run0Rows.map Grid.ofRows
private theorem box12134_8_gram85_run0_eq : (box12134_8_gram84_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893)) = box12134_8_gram85_run0 := by decide +kernel

private theorem box12134_8_gram85_run : box12134_8_gram84_left.bind (run row12134Orientation.signs 8 0xa39797a3a97393a797a3978387a3a893) = box12134_8_gram85_run0 :=
  box12134_8_gram85_run0_eq

def box12134_8_gram85 : Tree 12 := .close 8 0xa39797a3a97393a797a3978387a3a893
private theorem box12134_8_gram85_checked : box12134_8_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram85_run (by decide +kernel)

private def box12134_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_8_gram86_run0 : Option (Grid 12) := box12134_8_gram86_run0Rows.map Grid.ofRows
private theorem box12134_8_gram86_run0_eq : (box12134_8_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_8_gram86_run0 := by decide +kernel

private theorem box12134_8_gram86_run : box12134_8_gram84_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_8_gram86_run0 :=
  box12134_8_gram86_run0_eq

def box12134_8_gram86 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_8_gram86_checked : box12134_8_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram86_run (by decide +kernel)

def box12134_8_gram84 : Tree 12 := .split 0 0x0 3 10 (-91561698861648) box12134_8_gram85 box12134_8_gram86
private theorem box12134_8_gram84_checked : box12134_8_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram84_run box12134_8_gram84_left_eq box12134_8_gram84_right_eq box12134_8_gram85_checked box12134_8_gram86_checked

def box12134_8_gram82 : Tree 12 := .split 14 0x43bab39443bab39443bab39443bab39443bab39443bab39497bab4a9 3 9 (45341255885944) box12134_8_gram83 box12134_8_gram84
private theorem box12134_8_gram82_checked : box12134_8_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram82_run box12134_8_gram82_left_eq box12134_8_gram82_right_eq box12134_8_gram83_checked box12134_8_gram84_checked

private def box12134_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram81_right.bind (run row12134Orientation.signs 10 0xa095958090319174978397ba91a4a19487a3a893))).map Grid.toRows)
private def box12134_8_gram87_run0 : Option (Grid 12) := box12134_8_gram87_run0Rows.map Grid.ofRows
private theorem box12134_8_gram87_run0_eq : (box12134_8_gram81_right.bind (run row12134Orientation.signs 10 0xa095958090319174978397ba91a4a19487a3a893)) = box12134_8_gram87_run0 := by decide +kernel

private theorem box12134_8_gram87_run : box12134_8_gram81_right.bind (run row12134Orientation.signs 10 0xa095958090319174978397ba91a4a19487a3a893) = box12134_8_gram87_run0 :=
  box12134_8_gram87_run0_eq

def box12134_8_gram87 : Tree 12 := .close 10 0xa095958090319174978397ba91a4a19487a3a893
private theorem box12134_8_gram87_checked : box12134_8_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram87_run (by decide +kernel)

def box12134_8_gram81 : Tree 12 := .split 1 0xb3a7 9 10 (160892363325204) box12134_8_gram82 box12134_8_gram87
private theorem box12134_8_gram81_checked : box12134_8_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram81_run box12134_8_gram81_left_eq box12134_8_gram81_right_eq box12134_8_gram82_checked box12134_8_gram87_checked

private def box12134_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram80_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_8_gram88_run0 : Option (Grid 12) := box12134_8_gram88_run0Rows.map Grid.ofRows
private theorem box12134_8_gram88_run0_eq : (box12134_8_gram80_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_8_gram88_run0 := by decide +kernel

private theorem box12134_8_gram88_run : box12134_8_gram80_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_8_gram88_run0 :=
  box12134_8_gram88_run0_eq

private def box12134_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram88_run0 0 0 9 10 (150440574351000) false).map Grid.toRows)
private def box12134_8_gram88_left : Option (Grid 12) := box12134_8_gram88_leftRows.map Grid.ofRows
private theorem box12134_8_gram88_left_eq : splitChild? row12134Orientation.signs box12134_8_gram88_run0 0 0 9 10 (150440574351000) false = box12134_8_gram88_left := by decide +kernel

private def box12134_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram88_run0 0 0 9 10 (150440574351000) true).map Grid.toRows)
private def box12134_8_gram88_right : Option (Grid 12) := box12134_8_gram88_rightRows.map Grid.ofRows
private theorem box12134_8_gram88_right_eq : splitChild? row12134Orientation.signs box12134_8_gram88_run0 0 0 9 10 (150440574351000) true = box12134_8_gram88_right := by decide +kernel

private def box12134_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram88_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7a3944310403143bab3a9b39443104031b4a943a9))).map Grid.toRows)
private def box12134_8_gram89_run0 : Option (Grid 12) := box12134_8_gram89_run0Rows.map Grid.ofRows
private theorem box12134_8_gram89_run0_eq : (box12134_8_gram88_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7a3944310403143bab3a9b39443104031b4a943a9)) = box12134_8_gram89_run0 := by decide +kernel

private theorem box12134_8_gram89_run : box12134_8_gram88_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7a3944310403143bab3a9b39443104031b4a943a9) = box12134_8_gram89_run0 :=
  box12134_8_gram89_run0_eq

def box12134_8_gram89 : Tree 12 := .close 12 0xa3b9b3a7a3944310403143bab3a9b39443104031b4a943a9
private theorem box12134_8_gram89_checked : box12134_8_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram89_run (by decide +kernel)

private def box12134_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram88_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a98395a8a398a893))).map Grid.toRows)
private def box12134_8_gram90_run0 : Option (Grid 12) := box12134_8_gram90_run0Rows.map Grid.ofRows
private theorem box12134_8_gram90_run0_eq : (box12134_8_gram88_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a98395a8a398a893)) = box12134_8_gram90_run0 := by decide +kernel

private theorem box12134_8_gram90_run : box12134_8_gram88_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a98395a8a398a893) = box12134_8_gram90_run0 :=
  box12134_8_gram90_run0_eq

def box12134_8_gram90 : Tree 12 := .close 11 0xb3a993a8b398b3a7b895b76575a3a98395a8a398a893
private theorem box12134_8_gram90_checked : box12134_8_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram90_run (by decide +kernel)

def box12134_8_gram88 : Tree 12 := .split 1 0xb3a7 9 10 (150440574351000) box12134_8_gram89 box12134_8_gram90
private theorem box12134_8_gram88_checked : box12134_8_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram88_run box12134_8_gram88_left_eq box12134_8_gram88_right_eq box12134_8_gram89_checked box12134_8_gram90_checked

def box12134_8_gram80 : Tree 12 := .split 1 0x5398 3 10 (-68451477373796) box12134_8_gram81 box12134_8_gram88
private theorem box12134_8_gram80_checked : box12134_8_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram80_run box12134_8_gram80_left_eq box12134_8_gram80_right_eq box12134_8_gram81_checked box12134_8_gram88_checked

private theorem box12134_8_gram91_run : box12134_8_gram79_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram79_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram79_right

private def box12134_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram79_right 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram91_left : Option (Grid 12) := box12134_8_gram91_leftRows.map Grid.ofRows
private theorem box12134_8_gram91_left_eq : splitChild? row12134Orientation.signs box12134_8_gram79_right 0 0 3 10 (-68451477373796) false = box12134_8_gram91_left := by decide +kernel

private def box12134_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram79_right 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram91_right : Option (Grid 12) := box12134_8_gram91_rightRows.map Grid.ofRows
private theorem box12134_8_gram91_right_eq : splitChild? row12134Orientation.signs box12134_8_gram79_right 0 0 3 10 (-68451477373796) true = box12134_8_gram91_right := by decide +kernel

private theorem box12134_8_gram92_run : box12134_8_gram91_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram91_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram91_left

private def box12134_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram91_left 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram92_left : Option (Grid 12) := box12134_8_gram92_leftRows.map Grid.ofRows
private theorem box12134_8_gram92_left_eq : splitChild? row12134Orientation.signs box12134_8_gram91_left 0 0 9 10 (160892363325204) false = box12134_8_gram92_left := by decide +kernel

private def box12134_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram91_left 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram92_right : Option (Grid 12) := box12134_8_gram92_rightRows.map Grid.ofRows
private theorem box12134_8_gram92_right_eq : splitChild? row12134Orientation.signs box12134_8_gram91_left 0 0 9 10 (160892363325204) true = box12134_8_gram92_right := by decide +kernel

private def box12134_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram92_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram93_run0 : Option (Grid 12) := box12134_8_gram93_run0Rows.map Grid.ofRows
private theorem box12134_8_gram93_run0_eq : (box12134_8_gram92_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram93_run0 := by decide +kernel

private theorem box12134_8_gram93_run : box12134_8_gram92_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram93_run0 :=
  box12134_8_gram93_run0_eq

private def box12134_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram93_run0 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram93_left : Option (Grid 12) := box12134_8_gram93_leftRows.map Grid.ofRows
private theorem box12134_8_gram93_left_eq : splitChild? row12134Orientation.signs box12134_8_gram93_run0 0 0 3 9 (91561698861648) false = box12134_8_gram93_left := by decide +kernel

private def box12134_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram93_run0 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram93_right : Option (Grid 12) := box12134_8_gram93_rightRows.map Grid.ofRows
private theorem box12134_8_gram93_right_eq : splitChild? row12134Orientation.signs box12134_8_gram93_run0 0 0 3 9 (91561698861648) true = box12134_8_gram93_right := by decide +kernel

private theorem box12134_8_gram94_run : box12134_8_gram93_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram93_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram93_left

private def box12134_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram93_left 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram94_left : Option (Grid 12) := box12134_8_gram94_leftRows.map Grid.ofRows
private theorem box12134_8_gram94_left_eq : splitChild? row12134Orientation.signs box12134_8_gram93_left 0 0 3 10 (-91561698861648) false = box12134_8_gram94_left := by decide +kernel

private def box12134_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram93_left 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram94_right : Option (Grid 12) := box12134_8_gram94_rightRows.map Grid.ofRows
private theorem box12134_8_gram94_right_eq : splitChild? row12134Orientation.signs box12134_8_gram93_left 0 0 3 10 (-91561698861648) true = box12134_8_gram94_right := by decide +kernel

private def box12134_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram94_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_8_gram95_run0 : Option (Grid 12) := box12134_8_gram95_run0Rows.map Grid.ofRows
private theorem box12134_8_gram95_run0_eq : (box12134_8_gram94_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_8_gram95_run0 := by decide +kernel

private theorem box12134_8_gram95_run : box12134_8_gram94_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_8_gram95_run0 :=
  box12134_8_gram95_run0_eq

private def box12134_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram95_run0 0 0 9 10 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram95_left : Option (Grid 12) := box12134_8_gram95_leftRows.map Grid.ofRows
private theorem box12134_8_gram95_left_eq : splitChild? row12134Orientation.signs box12134_8_gram95_run0 0 0 9 10 (137782141837352) false = box12134_8_gram95_left := by decide +kernel

private def box12134_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram95_run0 0 0 9 10 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram95_right : Option (Grid 12) := box12134_8_gram95_rightRows.map Grid.ofRows
private theorem box12134_8_gram95_right_eq : splitChild? row12134Orientation.signs box12134_8_gram95_run0 0 0 9 10 (137782141837352) true = box12134_8_gram95_right := by decide +kernel

private def box12134_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram95_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394))).map Grid.toRows)
private def box12134_8_gram96_run0 : Option (Grid 12) := box12134_8_gram96_run0Rows.map Grid.ofRows
private theorem box12134_8_gram96_run0_eq : (box12134_8_gram95_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394)) = box12134_8_gram96_run0 := by decide +kernel

private theorem box12134_8_gram96_run : box12134_8_gram95_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394) = box12134_8_gram96_run0 :=
  box12134_8_gram96_run0_eq

def box12134_8_gram96 : Tree 12 := .close 5 0x304143b9b4a943a9b394
private theorem box12134_8_gram96_checked : box12134_8_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram95_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram96_run (by decide +kernel)

private def box12134_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram95_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893))).map Grid.toRows)
private def box12134_8_gram97_run0 : Option (Grid 12) := box12134_8_gram97_run0Rows.map Grid.ofRows
private theorem box12134_8_gram97_run0_eq : (box12134_8_gram95_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893)) = box12134_8_gram97_run0 := by decide +kernel

private theorem box12134_8_gram97_run : box12134_8_gram95_right.bind (run row12134Orientation.signs 10 0x7194917497a397839183817397ba91a487a3a893) = box12134_8_gram97_run0 :=
  box12134_8_gram97_run0_eq

def box12134_8_gram97 : Tree 12 := .close 10 0x7194917497a397839183817397ba91a487a3a893
private theorem box12134_8_gram97_checked : box12134_8_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram95_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram97_run (by decide +kernel)

def box12134_8_gram95 : Tree 12 := .split 1 0xb3a7 9 10 (137782141837352) box12134_8_gram96 box12134_8_gram97
private theorem box12134_8_gram95_checked : box12134_8_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram95_run box12134_8_gram95_left_eq box12134_8_gram95_right_eq box12134_8_gram96_checked box12134_8_gram97_checked

private def box12134_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram94_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b394431043988471403143108193403191a4a183817343a9b3a787a3a893))).map Grid.toRows)
private def box12134_8_gram98_run0 : Option (Grid 12) := box12134_8_gram98_run0Rows.map Grid.ofRows
private theorem box12134_8_gram98_run0_eq : (box12134_8_gram94_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b394431043988471403143108193403191a4a183817343a9b3a787a3a893)) = box12134_8_gram98_run0 := by decide +kernel

private theorem box12134_8_gram98_run : box12134_8_gram94_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b394431043988471403143108193403191a4a183817343a9b3a787a3a893) = box12134_8_gram98_run0 :=
  box12134_8_gram98_run0_eq

def box12134_8_gram98 : Tree 12 := .close 17 0xa3b9b3a9b394431043988471403143108193403191a4a183817343a9b3a787a3a893
private theorem box12134_8_gram98_checked : box12134_8_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram98_run (by decide +kernel)

def box12134_8_gram94 : Tree 12 := .split 0 0x0 3 10 (-91561698861648) box12134_8_gram95 box12134_8_gram98
private theorem box12134_8_gram94_checked : box12134_8_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram94_run box12134_8_gram94_left_eq box12134_8_gram94_right_eq box12134_8_gram95_checked box12134_8_gram98_checked

private def box12134_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram93_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_8_gram99_run0 : Option (Grid 12) := box12134_8_gram99_run0Rows.map Grid.ofRows
private theorem box12134_8_gram99_run0_eq : (box12134_8_gram93_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_8_gram99_run0 := by decide +kernel

private theorem box12134_8_gram99_run : box12134_8_gram93_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_8_gram99_run0 :=
  box12134_8_gram99_run0_eq

private def box12134_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram99_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram99_left : Option (Grid 12) := box12134_8_gram99_leftRows.map Grid.ofRows
private theorem box12134_8_gram99_left_eq : splitChild? row12134Orientation.signs box12134_8_gram99_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram99_left := by decide +kernel

private def box12134_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram99_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram99_right : Option (Grid 12) := box12134_8_gram99_rightRows.map Grid.ofRows
private theorem box12134_8_gram99_right_eq : splitChild? row12134Orientation.signs box12134_8_gram99_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram99_right := by decide +kernel

private def box12134_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram99_left.bind (run row12134Orientation.signs 20 0xa183a871874181a0a89090a490a38493a0314031a093a07343a19031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_8_gram100_run0 : Option (Grid 12) := box12134_8_gram100_run0Rows.map Grid.ofRows
private theorem box12134_8_gram100_run0_eq : (box12134_8_gram99_left.bind (run row12134Orientation.signs 20 0xa183a871874181a0a89090a490a38493a0314031a093a07343a19031a19491837083817387a3a893)) = box12134_8_gram100_run0 := by decide +kernel

private theorem box12134_8_gram100_run : box12134_8_gram99_left.bind (run row12134Orientation.signs 20 0xa183a871874181a0a89090a490a38493a0314031a093a07343a19031a19491837083817387a3a893) = box12134_8_gram100_run0 :=
  box12134_8_gram100_run0_eq

def box12134_8_gram100 : Tree 12 := .close 20 0xa183a871874181a0a89090a490a38493a0314031a093a07343a19031a19491837083817387a3a893
private theorem box12134_8_gram100_checked : box12134_8_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram100_run (by decide +kernel)

private def box12134_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram99_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_8_gram101_run0 : Option (Grid 12) := box12134_8_gram101_run0Rows.map Grid.ofRows
private theorem box12134_8_gram101_run0_eq : (box12134_8_gram99_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_8_gram101_run0 := by decide +kernel

private theorem box12134_8_gram101_run : box12134_8_gram99_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_8_gram101_run0 :=
  box12134_8_gram101_run0_eq

private def box12134_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram101_run0 0 0 9 10 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram101_left : Option (Grid 12) := box12134_8_gram101_leftRows.map Grid.ofRows
private theorem box12134_8_gram101_left_eq : splitChild? row12134Orientation.signs box12134_8_gram101_run0 0 0 9 10 (137782141837352) false = box12134_8_gram101_left := by decide +kernel

private def box12134_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram101_run0 0 0 9 10 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram101_right : Option (Grid 12) := box12134_8_gram101_rightRows.map Grid.ofRows
private theorem box12134_8_gram101_right_eq : splitChild? row12134Orientation.signs box12134_8_gram101_run0 0 0 9 10 (137782141837352) true = box12134_8_gram101_right := by decide +kernel

private def box12134_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram101_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497bab4a943a9))).map Grid.toRows)
private def box12134_8_gram102_run0 : Option (Grid 12) := box12134_8_gram102_run0Rows.map Grid.ofRows
private theorem box12134_8_gram102_run0_eq : (box12134_8_gram101_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497bab4a943a9)) = box12134_8_gram102_run0 := by decide +kernel

private theorem box12134_8_gram102_run : box12134_8_gram101_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497bab4a943a9) = box12134_8_gram102_run0 :=
  box12134_8_gram102_run0_eq

def box12134_8_gram102 : Tree 12 := .close 7 0xb3a9b3a7b794b39497bab4a943a9
private theorem box12134_8_gram102_checked : box12134_8_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram102_run (by decide +kernel)

private def box12134_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a1949174819397839183817397ba91a487a3a893))).map Grid.toRows)
private def box12134_8_gram103_run0 : Option (Grid 12) := box12134_8_gram103_run0Rows.map Grid.ofRows
private theorem box12134_8_gram103_run0_eq : (box12134_8_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a1949174819397839183817397ba91a487a3a893)) = box12134_8_gram103_run0 := by decide +kernel

private theorem box12134_8_gram103_run : box12134_8_gram101_right.bind (run row12134Orientation.signs 12 0x319881a7a1949174819397839183817397ba91a487a3a893) = box12134_8_gram103_run0 :=
  box12134_8_gram103_run0_eq

def box12134_8_gram103 : Tree 12 := .close 12 0x319881a7a1949174819397839183817397ba91a487a3a893
private theorem box12134_8_gram103_checked : box12134_8_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram103_run (by decide +kernel)

def box12134_8_gram101 : Tree 12 := .split 3 0x978387a3a893 9 10 (137782141837352) box12134_8_gram102 box12134_8_gram103
private theorem box12134_8_gram101_checked : box12134_8_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram101_run box12134_8_gram101_left_eq box12134_8_gram101_right_eq box12134_8_gram102_checked box12134_8_gram103_checked

def box12134_8_gram99 : Tree 12 := .split 1 0x8193 3 10 (-91561698861648) box12134_8_gram100 box12134_8_gram101
private theorem box12134_8_gram99_checked : box12134_8_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram99_run box12134_8_gram99_left_eq box12134_8_gram99_right_eq box12134_8_gram100_checked box12134_8_gram101_checked

def box12134_8_gram93 : Tree 12 := .split 1 0xb4a9 3 9 (91561698861648) box12134_8_gram94 box12134_8_gram99
private theorem box12134_8_gram93_checked : box12134_8_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram93_run box12134_8_gram93_left_eq box12134_8_gram93_right_eq box12134_8_gram94_checked box12134_8_gram99_checked

private def box12134_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram92_right.bind (run row12134Orientation.signs 32 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a09391838173a0739781847190318490917487a3819370838173903197ba97a8b3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_8_gram104_run0 : Option (Grid 12) := box12134_8_gram104_run0Rows.map Grid.ofRows
private theorem box12134_8_gram104_run0_eq : (box12134_8_gram92_right.bind (run row12134Orientation.signs 32 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a09391838173a0739781847190318490917487a3819370838173903197ba97a8b3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893)) = box12134_8_gram104_run0 := by decide +kernel

private def box12134_8_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram104_run0.bind (run row12134Orientation.signs 32 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a0939183))).map Grid.toRows)
private def box12134_8_gram104_run32 : Option (Grid 12) := box12134_8_gram104_run32Rows.map Grid.ofRows
private theorem box12134_8_gram104_run32_eq : (box12134_8_gram104_run0.bind (run row12134Orientation.signs 32 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a0939183)) = box12134_8_gram104_run32 := by decide +kernel

private theorem box12134_8_gram104_run : box12134_8_gram92_right.bind (run row12134Orientation.signs 64 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a09391838173a0739781847190318490917487a3819370838173903197ba97a8b3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893) = box12134_8_gram104_run32 :=
  run_from_eq row12134Orientation.signs 32 32 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a09391838173a0739781847190318490917487a3819370838173903197ba97a8b3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893 box12134_8_gram104_run0_eq (box12134_8_gram104_run32_eq)

def box12134_8_gram104 : Tree 12 := .close 64 0xa094a073a3914031a980a180a850431090a870a84398a09891a490a4a894817487a3a073a0818471403143bab4a870a84398a187a894a19491748193a09391838173a0739781847190318490917487a3819370838173903197ba97a8b3a7a895b76575b4917487a3978397ba95ba84ba54baa8b954b9b4a991a4a19487a3a893
private theorem box12134_8_gram104_checked : box12134_8_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram104_run (by decide +kernel)

def box12134_8_gram92 : Tree 12 := .split 0 0x0 9 10 (160892363325204) box12134_8_gram93 box12134_8_gram104
private theorem box12134_8_gram92_checked : box12134_8_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram91_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram92_run box12134_8_gram92_left_eq box12134_8_gram92_right_eq box12134_8_gram93_checked box12134_8_gram104_checked

private theorem box12134_8_gram105_run : box12134_8_gram91_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram91_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram91_right

private def box12134_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram91_right 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram105_left : Option (Grid 12) := box12134_8_gram105_leftRows.map Grid.ofRows
private theorem box12134_8_gram105_left_eq : splitChild? row12134Orientation.signs box12134_8_gram91_right 0 0 9 10 (160892363325204) false = box12134_8_gram105_left := by decide +kernel

private def box12134_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram91_right 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram105_right : Option (Grid 12) := box12134_8_gram105_rightRows.map Grid.ofRows
private theorem box12134_8_gram105_right_eq : splitChild? row12134Orientation.signs box12134_8_gram91_right 0 0 9 10 (160892363325204) true = box12134_8_gram105_right := by decide +kernel

private def box12134_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_8_gram106_run0 : Option (Grid 12) := box12134_8_gram106_run0Rows.map Grid.ofRows
private theorem box12134_8_gram106_run0_eq : (box12134_8_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9)) = box12134_8_gram106_run0 := by decide +kernel

private theorem box12134_8_gram106_run : box12134_8_gram105_left.bind (run row12134Orientation.signs 11 0x403143104031431040314310403143104031b4a943a9) = box12134_8_gram106_run0 :=
  box12134_8_gram106_run0_eq

private def box12134_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram106_run0 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram106_left : Option (Grid 12) := box12134_8_gram106_leftRows.map Grid.ofRows
private theorem box12134_8_gram106_left_eq : splitChild? row12134Orientation.signs box12134_8_gram106_run0 0 0 3 9 (91561698861648) false = box12134_8_gram106_left := by decide +kernel

private def box12134_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram106_run0 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram106_right : Option (Grid 12) := box12134_8_gram106_rightRows.map Grid.ofRows
private theorem box12134_8_gram106_right_eq : splitChild? row12134Orientation.signs box12134_8_gram106_run0 0 0 3 9 (91561698861648) true = box12134_8_gram106_right := by decide +kernel

private def box12134_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram106_left.bind (run row12134Orientation.signs 14 0xb3a9b3a7a394a9b3b7a343baa3b9b3a9b3a7b765b394a39475a34310))).map Grid.toRows)
private def box12134_8_gram107_run0 : Option (Grid 12) := box12134_8_gram107_run0Rows.map Grid.ofRows
private theorem box12134_8_gram107_run0_eq : (box12134_8_gram106_left.bind (run row12134Orientation.signs 14 0xb3a9b3a7a394a9b3b7a343baa3b9b3a9b3a7b765b394a39475a34310)) = box12134_8_gram107_run0 := by decide +kernel

private theorem box12134_8_gram107_run : box12134_8_gram106_left.bind (run row12134Orientation.signs 14 0xb3a9b3a7a394a9b3b7a343baa3b9b3a9b3a7b765b394a39475a34310) = box12134_8_gram107_run0 :=
  box12134_8_gram107_run0_eq

def box12134_8_gram107 : Tree 12 := .close 14 0xb3a9b3a7a394a9b3b7a343baa3b9b3a9b3a7b765b394a39475a34310
private theorem box12134_8_gram107_checked : box12134_8_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram107_run (by decide +kernel)

private def box12134_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram106_right.bind (run row12134Orientation.signs 19 0xa9b393baa3b9b3a9b3a7a394b7a34310b3a9b3a7a394b7a340314310b3a943a9b3a7b394a394))).map Grid.toRows)
private def box12134_8_gram108_run0 : Option (Grid 12) := box12134_8_gram108_run0Rows.map Grid.ofRows
private theorem box12134_8_gram108_run0_eq : (box12134_8_gram106_right.bind (run row12134Orientation.signs 19 0xa9b393baa3b9b3a9b3a7a394b7a34310b3a9b3a7a394b7a340314310b3a943a9b3a7b394a394)) = box12134_8_gram108_run0 := by decide +kernel

private theorem box12134_8_gram108_run : box12134_8_gram106_right.bind (run row12134Orientation.signs 19 0xa9b393baa3b9b3a9b3a7a394b7a34310b3a9b3a7a394b7a340314310b3a943a9b3a7b394a394) = box12134_8_gram108_run0 :=
  box12134_8_gram108_run0_eq

def box12134_8_gram108 : Tree 12 := .close 19 0xa9b393baa3b9b3a9b3a7a394b7a34310b3a9b3a7a394b7a340314310b3a943a9b3a7b394a394
private theorem box12134_8_gram108_checked : box12134_8_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram108_run (by decide +kernel)

def box12134_8_gram106 : Tree 12 := .split 11 0x403143104031431040314310403143104031b4a943a9 3 9 (91561698861648) box12134_8_gram107 box12134_8_gram108
private theorem box12134_8_gram106_checked : box12134_8_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram106_run box12134_8_gram106_left_eq box12134_8_gram106_right_eq box12134_8_gram107_checked box12134_8_gram108_checked

private def box12134_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram105_right.bind (run row12134Orientation.signs 32 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a997a5b7654391903140319580917475a34391903153a897a5a8959174958097a5903195809174903197bab765917475a353a8539897a5a89597ba95ba91a4a194))).map Grid.toRows)
private def box12134_8_gram109_run0 : Option (Grid 12) := box12134_8_gram109_run0Rows.map Grid.ofRows
private theorem box12134_8_gram109_run0_eq : (box12134_8_gram105_right.bind (run row12134Orientation.signs 32 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a997a5b7654391903140319580917475a34391903153a897a5a8959174958097a5903195809174903197bab765917475a353a8539897a5a89597ba95ba91a4a194)) = box12134_8_gram109_run0 := by decide +kernel

private def box12134_8_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram109_run0.bind (run row12134Orientation.signs 32 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a9))).map Grid.toRows)
private def box12134_8_gram109_run32 : Option (Grid 12) := box12134_8_gram109_run32Rows.map Grid.ofRows
private theorem box12134_8_gram109_run32_eq : (box12134_8_gram109_run0.bind (run row12134Orientation.signs 32 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a9)) = box12134_8_gram109_run32 := by decide +kernel

private def box12134_8_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram109_run32.bind (run row12134Orientation.signs 6 0x97ba97a5a895b76591744391))).map Grid.toRows)
private def box12134_8_gram109_run64 : Option (Grid 12) := box12134_8_gram109_run64Rows.map Grid.ofRows
private theorem box12134_8_gram109_run64_eq : (box12134_8_gram109_run32.bind (run row12134Orientation.signs 6 0x97ba97a5a895b76591744391)) = box12134_8_gram109_run64 := by decide +kernel

private theorem box12134_8_gram109_run : box12134_8_gram105_right.bind (run row12134Orientation.signs 70 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a997a5b7654391903140319580917475a34391903153a897a5a8959174958097a5903195809174903197bab765917475a353a8539897a5a89597ba95ba91a4a194) = box12134_8_gram109_run64 :=
  run_from_eq row12134Orientation.signs 32 38 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a997a5b7654391903140319580917475a34391903153a897a5a8959174958097a5903195809174903197bab765917475a353a8539897a5a89597ba95ba91a4a194 box12134_8_gram109_run0_eq (run_from_eq row12134Orientation.signs 32 6 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a9 box12134_8_gram109_run32_eq (box12134_8_gram109_run64_eq))

private def box12134_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram109_run64 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram109_left : Option (Grid 12) := box12134_8_gram109_leftRows.map Grid.ofRows
private theorem box12134_8_gram109_left_eq : splitChild? row12134Orientation.signs box12134_8_gram109_run64 0 0 3 9 (91561698861648) false = box12134_8_gram109_left := by decide +kernel

private def box12134_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram109_run64 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram109_right : Option (Grid 12) := box12134_8_gram109_rightRows.map Grid.ofRows
private theorem box12134_8_gram109_right_eq : splitChild? row12134Orientation.signs box12134_8_gram109_run64 0 0 3 9 (91561698861648) true = box12134_8_gram109_right := by decide +kernel

private def box12134_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram109_left.bind (run row12134Orientation.signs 3 0xa09595809031))).map Grid.toRows)
private def box12134_8_gram110_run0 : Option (Grid 12) := box12134_8_gram110_run0Rows.map Grid.ofRows
private theorem box12134_8_gram110_run0_eq : (box12134_8_gram109_left.bind (run row12134Orientation.signs 3 0xa09595809031)) = box12134_8_gram110_run0 := by decide +kernel

private theorem box12134_8_gram110_run : box12134_8_gram109_left.bind (run row12134Orientation.signs 3 0xa09595809031) = box12134_8_gram110_run0 :=
  box12134_8_gram110_run0_eq

def box12134_8_gram110 : Tree 12 := .close 3 0xa09595809031
private theorem box12134_8_gram110_checked : box12134_8_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram109_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram110_run (by decide +kernel)

private def box12134_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram109_right.bind (run row12134Orientation.signs 17 0xa095958090a4a08140314310a098a895a085a19491748193a9834391403195804310))).map Grid.toRows)
private def box12134_8_gram111_run0 : Option (Grid 12) := box12134_8_gram111_run0Rows.map Grid.ofRows
private theorem box12134_8_gram111_run0_eq : (box12134_8_gram109_right.bind (run row12134Orientation.signs 17 0xa095958090a4a08140314310a098a895a085a19491748193a9834391403195804310)) = box12134_8_gram111_run0 := by decide +kernel

private theorem box12134_8_gram111_run : box12134_8_gram109_right.bind (run row12134Orientation.signs 17 0xa095958090a4a08140314310a098a895a085a19491748193a9834391403195804310) = box12134_8_gram111_run0 :=
  box12134_8_gram111_run0_eq

def box12134_8_gram111 : Tree 12 := .close 17 0xa095958090a4a08140314310a098a895a085a19491748193a9834391403195804310
private theorem box12134_8_gram111_checked : box12134_8_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram111_run (by decide +kernel)

def box12134_8_gram109 : Tree 12 := .split 70 0x97ba97a5a895b76591744391903140319580431097ba75a997a5b76591744391903140319580431097ba75a9b7659174439190314031431097ba75a997a5b765917440319580431097ba75a997a5b7654391903140319580917475a34391903153a897a5a8959174958097a5903195809174903197bab765917475a353a8539897a5a89597ba95ba91a4a194 3 9 (91561698861648) box12134_8_gram110 box12134_8_gram111
private theorem box12134_8_gram109_checked : box12134_8_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram105_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram109_run box12134_8_gram109_left_eq box12134_8_gram109_right_eq box12134_8_gram110_checked box12134_8_gram111_checked

def box12134_8_gram105 : Tree 12 := .split 0 0x0 9 10 (160892363325204) box12134_8_gram106 box12134_8_gram109
private theorem box12134_8_gram105_checked : box12134_8_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram105_run box12134_8_gram105_left_eq box12134_8_gram105_right_eq box12134_8_gram106_checked box12134_8_gram109_checked

def box12134_8_gram91 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box12134_8_gram92 box12134_8_gram105
private theorem box12134_8_gram91_checked : box12134_8_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram91_run box12134_8_gram91_left_eq box12134_8_gram91_right_eq box12134_8_gram92_checked box12134_8_gram105_checked

def box12134_8_gram79 : Tree 12 := .split 3 0x539895ba91a4 3 9 (68451477373796) box12134_8_gram80 box12134_8_gram91
theorem box12134_8_gram79_checked : box12134_8_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram79_run box12134_8_gram79_left_eq box12134_8_gram79_right_eq box12134_8_gram80_checked box12134_8_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
