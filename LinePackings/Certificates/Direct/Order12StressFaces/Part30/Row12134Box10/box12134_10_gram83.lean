module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram39_right.bind (run row12134Orientation.signs 3 0x539895ba91a4))).map Grid.toRows)
private def box12134_10_gram83_run0 : Option (Grid 12) := box12134_10_gram83_run0Rows.map Grid.ofRows
private theorem box12134_10_gram83_run0_eq : (box12134_10_gram39_right.bind (run row12134Orientation.signs 3 0x539895ba91a4)) = box12134_10_gram83_run0 := by decide +kernel

private theorem box12134_10_gram83_run : box12134_10_gram39_right.bind (run row12134Orientation.signs 3 0x539895ba91a4) = box12134_10_gram83_run0 :=
  box12134_10_gram83_run0_eq

private def box12134_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram83_run0 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram83_left : Option (Grid 12) := box12134_10_gram83_leftRows.map Grid.ofRows
private theorem box12134_10_gram83_left_eq : splitChild? row12134Orientation.signs box12134_10_gram83_run0 0 0 3 9 (70267208676881) false = box12134_10_gram83_left := by decide +kernel

private def box12134_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram83_run0 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram83_right : Option (Grid 12) := box12134_10_gram83_rightRows.map Grid.ofRows
private theorem box12134_10_gram83_right_eq : splitChild? row12134Orientation.signs box12134_10_gram83_run0 0 0 3 9 (70267208676881) true = box12134_10_gram83_right := by decide +kernel

private def box12134_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram83_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_10_gram84_run0 : Option (Grid 12) := box12134_10_gram84_run0Rows.map Grid.ofRows
private theorem box12134_10_gram84_run0_eq : (box12134_10_gram83_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_10_gram84_run0 := by decide +kernel

private theorem box12134_10_gram84_run : box12134_10_gram83_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_10_gram84_run0 :=
  box12134_10_gram84_run0_eq

private def box12134_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram84_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram84_left : Option (Grid 12) := box12134_10_gram84_leftRows.map Grid.ofRows
private theorem box12134_10_gram84_left_eq : splitChild? row12134Orientation.signs box12134_10_gram84_run0 0 0 3 10 (-70267208676881) false = box12134_10_gram84_left := by decide +kernel

private def box12134_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram84_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram84_right : Option (Grid 12) := box12134_10_gram84_rightRows.map Grid.ofRows
private theorem box12134_10_gram84_right_eq : splitChild? row12134Orientation.signs box12134_10_gram84_run0 0 0 3 10 (-70267208676881) true = box12134_10_gram84_right := by decide +kernel

private def box12134_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram84_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_10_gram85_run0 : Option (Grid 12) := box12134_10_gram85_run0Rows.map Grid.ofRows
private theorem box12134_10_gram85_run0_eq : (box12134_10_gram84_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_10_gram85_run0 := by decide +kernel

private theorem box12134_10_gram85_run : box12134_10_gram84_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_10_gram85_run0 :=
  box12134_10_gram85_run0_eq

private def box12134_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram85_run0 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram85_left : Option (Grid 12) := box12134_10_gram85_leftRows.map Grid.ofRows
private theorem box12134_10_gram85_left_eq : splitChild? row12134Orientation.signs box12134_10_gram85_run0 0 0 9 10 (161990188302143) false = box12134_10_gram85_left := by decide +kernel

private def box12134_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram85_run0 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram85_right : Option (Grid 12) := box12134_10_gram85_rightRows.map Grid.ofRows
private theorem box12134_10_gram85_right_eq : splitChild? row12134Orientation.signs box12134_10_gram85_run0 0 0 9 10 (161990188302143) true = box12134_10_gram85_right := by decide +kernel

private def box12134_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram85_left.bind (run row12134Orientation.signs 10 0x43bab39443bab39443bab39443bab39497bab4a9))).map Grid.toRows)
private def box12134_10_gram86_run0 : Option (Grid 12) := box12134_10_gram86_run0Rows.map Grid.ofRows
private theorem box12134_10_gram86_run0_eq : (box12134_10_gram85_left.bind (run row12134Orientation.signs 10 0x43bab39443bab39443bab39443bab39497bab4a9)) = box12134_10_gram86_run0 := by decide +kernel

private theorem box12134_10_gram86_run : box12134_10_gram85_left.bind (run row12134Orientation.signs 10 0x43bab39443bab39443bab39443bab39497bab4a9) = box12134_10_gram86_run0 :=
  box12134_10_gram86_run0_eq

private def box12134_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram86_run0 0 0 3 9 (47336463770565) false).map Grid.toRows)
private def box12134_10_gram86_left : Option (Grid 12) := box12134_10_gram86_leftRows.map Grid.ofRows
private theorem box12134_10_gram86_left_eq : splitChild? row12134Orientation.signs box12134_10_gram86_run0 0 0 3 9 (47336463770565) false = box12134_10_gram86_left := by decide +kernel

private def box12134_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram86_run0 0 0 3 9 (47336463770565) true).map Grid.toRows)
private def box12134_10_gram86_right : Option (Grid 12) := box12134_10_gram86_rightRows.map Grid.ofRows
private theorem box12134_10_gram86_right_eq : splitChild? row12134Orientation.signs box12134_10_gram86_run0 0 0 3 9 (47336463770565) true = box12134_10_gram86_right := by decide +kernel

private def box12134_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram86_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893))).map Grid.toRows)
private def box12134_10_gram87_run0 : Option (Grid 12) := box12134_10_gram87_run0Rows.map Grid.ofRows
private theorem box12134_10_gram87_run0_eq : (box12134_10_gram86_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893)) = box12134_10_gram87_run0 := by decide +kernel

private theorem box12134_10_gram87_run : box12134_10_gram86_left.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893) = box12134_10_gram87_run0 :=
  box12134_10_gram87_run0_eq

def box12134_10_gram87 : Tree 12 := .close 11 0x93baa3b9b3a7b765b39443ba43b975a8b39487a3a893
private theorem box12134_10_gram87_checked : box12134_10_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram87_run (by decide +kernel)

private theorem box12134_10_gram88_run : box12134_10_gram86_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram86_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram86_right

private def box12134_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram86_right 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram88_left : Option (Grid 12) := box12134_10_gram88_leftRows.map Grid.ofRows
private theorem box12134_10_gram88_left_eq : splitChild? row12134Orientation.signs box12134_10_gram86_right 0 0 3 10 (-93197953583197) false = box12134_10_gram88_left := by decide +kernel

private def box12134_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram86_right 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram88_right : Option (Grid 12) := box12134_10_gram88_rightRows.map Grid.ofRows
private theorem box12134_10_gram88_right_eq : splitChild? row12134Orientation.signs box12134_10_gram86_right 0 0 3 10 (-93197953583197) true = box12134_10_gram88_right := by decide +kernel

private def box12134_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram88_left.bind (run row12134Orientation.signs 7 0xa39797a3a97397a3978387a3a893))).map Grid.toRows)
private def box12134_10_gram89_run0 : Option (Grid 12) := box12134_10_gram89_run0Rows.map Grid.ofRows
private theorem box12134_10_gram89_run0_eq : (box12134_10_gram88_left.bind (run row12134Orientation.signs 7 0xa39797a3a97397a3978387a3a893)) = box12134_10_gram89_run0 := by decide +kernel

private theorem box12134_10_gram89_run : box12134_10_gram88_left.bind (run row12134Orientation.signs 7 0xa39797a3a97397a3978387a3a893) = box12134_10_gram89_run0 :=
  box12134_10_gram89_run0_eq

def box12134_10_gram89 : Tree 12 := .close 7 0xa39797a3a97397a3978387a3a893
private theorem box12134_10_gram89_checked : box12134_10_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram89_run (by decide +kernel)

private def box12134_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram88_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_10_gram90_run0 : Option (Grid 12) := box12134_10_gram90_run0Rows.map Grid.ofRows
private theorem box12134_10_gram90_run0_eq : (box12134_10_gram88_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_10_gram90_run0 := by decide +kernel

private theorem box12134_10_gram90_run : box12134_10_gram88_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_10_gram90_run0 :=
  box12134_10_gram90_run0_eq

def box12134_10_gram90 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_10_gram90_checked : box12134_10_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram90_run (by decide +kernel)

def box12134_10_gram88 : Tree 12 := .split 0 0x0 3 10 (-93197953583197) box12134_10_gram89 box12134_10_gram90
private theorem box12134_10_gram88_checked : box12134_10_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram88_run box12134_10_gram88_left_eq box12134_10_gram88_right_eq box12134_10_gram89_checked box12134_10_gram90_checked

def box12134_10_gram86 : Tree 12 := .split 10 0x43bab39443bab39443bab39443bab39497bab4a9 3 9 (47336463770565) box12134_10_gram87 box12134_10_gram88
private theorem box12134_10_gram86_checked : box12134_10_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram86_run box12134_10_gram86_left_eq box12134_10_gram86_right_eq box12134_10_gram87_checked box12134_10_gram88_checked

private def box12134_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram85_right.bind (run row12134Orientation.signs 32 0x70527591974197ba91a85198b76575b491748174b49384939783a1835183817397ba43bab3985398b3a7b895b76575b487a3a89395ba54ba54b9b4a984a9a39891a4a194))).map Grid.toRows)
private def box12134_10_gram91_run0 : Option (Grid 12) := box12134_10_gram91_run0Rows.map Grid.ofRows
private theorem box12134_10_gram91_run0_eq : (box12134_10_gram85_right.bind (run row12134Orientation.signs 32 0x70527591974197ba91a85198b76575b491748174b49384939783a1835183817397ba43bab3985398b3a7b895b76575b487a3a89395ba54ba54b9b4a984a9a39891a4a194)) = box12134_10_gram91_run0 := by decide +kernel

private def box12134_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram91_run0.bind (run row12134Orientation.signs 2 0x70527591))).map Grid.toRows)
private def box12134_10_gram91_run32 : Option (Grid 12) := box12134_10_gram91_run32Rows.map Grid.ofRows
private theorem box12134_10_gram91_run32_eq : (box12134_10_gram91_run0.bind (run row12134Orientation.signs 2 0x70527591)) = box12134_10_gram91_run32 := by decide +kernel

private theorem box12134_10_gram91_run : box12134_10_gram85_right.bind (run row12134Orientation.signs 34 0x70527591974197ba91a85198b76575b491748174b49384939783a1835183817397ba43bab3985398b3a7b895b76575b487a3a89395ba54ba54b9b4a984a9a39891a4a194) = box12134_10_gram91_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0x70527591974197ba91a85198b76575b491748174b49384939783a1835183817397ba43bab3985398b3a7b895b76575b487a3a89395ba54ba54b9b4a984a9a39891a4a194 box12134_10_gram91_run0_eq (box12134_10_gram91_run32_eq)

def box12134_10_gram91 : Tree 12 := .close 34 0x70527591974197ba91a85198b76575b491748174b49384939783a1835183817397ba43bab3985398b3a7b895b76575b487a3a89395ba54ba54b9b4a984a9a39891a4a194
private theorem box12134_10_gram91_checked : box12134_10_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram91_run (by decide +kernel)

def box12134_10_gram85 : Tree 12 := .split 1 0xb3a7 9 10 (161990188302143) box12134_10_gram86 box12134_10_gram91
private theorem box12134_10_gram85_checked : box12134_10_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram85_run box12134_10_gram85_left_eq box12134_10_gram85_right_eq box12134_10_gram86_checked box12134_10_gram91_checked

private def box12134_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram84_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_10_gram92_run0 : Option (Grid 12) := box12134_10_gram92_run0Rows.map Grid.ofRows
private theorem box12134_10_gram92_run0_eq : (box12134_10_gram84_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_10_gram92_run0 := by decide +kernel

private theorem box12134_10_gram92_run : box12134_10_gram84_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_10_gram92_run0 :=
  box12134_10_gram92_run0_eq

private def box12134_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram92_run0 0 0 9 10 (150246165961569) false).map Grid.toRows)
private def box12134_10_gram92_left : Option (Grid 12) := box12134_10_gram92_leftRows.map Grid.ofRows
private theorem box12134_10_gram92_left_eq : splitChild? row12134Orientation.signs box12134_10_gram92_run0 0 0 9 10 (150246165961569) false = box12134_10_gram92_left := by decide +kernel

private def box12134_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram92_run0 0 0 9 10 (150246165961569) true).map Grid.toRows)
private def box12134_10_gram92_right : Option (Grid 12) := box12134_10_gram92_rightRows.map Grid.ofRows
private theorem box12134_10_gram92_right_eq : splitChild? row12134Orientation.signs box12134_10_gram92_run0 0 0 9 10 (150246165961569) true = box12134_10_gram92_right := by decide +kernel

private def box12134_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram92_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_10_gram93_run0 : Option (Grid 12) := box12134_10_gram93_run0Rows.map Grid.ofRows
private theorem box12134_10_gram93_run0_eq : (box12134_10_gram92_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9)) = box12134_10_gram93_run0 := by decide +kernel

private theorem box12134_10_gram93_run : box12134_10_gram92_left.bind (run row12134Orientation.signs 14 0xa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9) = box12134_10_gram93_run0 :=
  box12134_10_gram93_run0_eq

def box12134_10_gram93 : Tree 12 := .close 14 0xa3b9b3a7a39443104031431043bab3a9b394403143104031b4a943a9
private theorem box12134_10_gram93_checked : box12134_10_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram93_run (by decide +kernel)

private def box12134_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram92_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a893a983a39895a4))).map Grid.toRows)
private def box12134_10_gram94_run0 : Option (Grid 12) := box12134_10_gram94_run0Rows.map Grid.ofRows
private theorem box12134_10_gram94_run0_eq : (box12134_10_gram92_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a893a983a39895a4)) = box12134_10_gram94_run0 := by decide +kernel

private theorem box12134_10_gram94_run : box12134_10_gram92_right.bind (run row12134Orientation.signs 11 0xb3a993a8b398b3a7b895b76575a3a893a983a39895a4) = box12134_10_gram94_run0 :=
  box12134_10_gram94_run0_eq

def box12134_10_gram94 : Tree 12 := .close 11 0xb3a993a8b398b3a7b895b76575a3a893a983a39895a4
private theorem box12134_10_gram94_checked : box12134_10_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram94_run (by decide +kernel)

def box12134_10_gram92 : Tree 12 := .split 1 0xb3a7 9 10 (150246165961569) box12134_10_gram93 box12134_10_gram94
private theorem box12134_10_gram92_checked : box12134_10_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram92_run box12134_10_gram92_left_eq box12134_10_gram92_right_eq box12134_10_gram93_checked box12134_10_gram94_checked

def box12134_10_gram84 : Tree 12 := .split 1 0x5398 3 10 (-70267208676881) box12134_10_gram85 box12134_10_gram92
private theorem box12134_10_gram84_checked : box12134_10_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram84_run box12134_10_gram84_left_eq box12134_10_gram84_right_eq box12134_10_gram85_checked box12134_10_gram92_checked

private theorem box12134_10_gram95_run : box12134_10_gram83_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram83_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram83_right

private def box12134_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram83_right 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram95_left : Option (Grid 12) := box12134_10_gram95_leftRows.map Grid.ofRows
private theorem box12134_10_gram95_left_eq : splitChild? row12134Orientation.signs box12134_10_gram83_right 0 0 3 10 (-70267208676881) false = box12134_10_gram95_left := by decide +kernel

private def box12134_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram83_right 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram95_right : Option (Grid 12) := box12134_10_gram95_rightRows.map Grid.ofRows
private theorem box12134_10_gram95_right_eq : splitChild? row12134Orientation.signs box12134_10_gram83_right 0 0 3 10 (-70267208676881) true = box12134_10_gram95_right := by decide +kernel

private theorem box12134_10_gram96_run : box12134_10_gram95_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram95_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram95_left

private def box12134_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram95_left 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram96_left : Option (Grid 12) := box12134_10_gram96_leftRows.map Grid.ofRows
private theorem box12134_10_gram96_left_eq : splitChild? row12134Orientation.signs box12134_10_gram95_left 0 0 9 10 (161990188302143) false = box12134_10_gram96_left := by decide +kernel

private def box12134_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram95_left 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram96_right : Option (Grid 12) := box12134_10_gram96_rightRows.map Grid.ofRows
private theorem box12134_10_gram96_right_eq : splitChild? row12134Orientation.signs box12134_10_gram95_left 0 0 9 10 (161990188302143) true = box12134_10_gram96_right := by decide +kernel

private def box12134_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram96_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_10_gram97_run0 : Option (Grid 12) := box12134_10_gram97_run0Rows.map Grid.ofRows
private theorem box12134_10_gram97_run0_eq : (box12134_10_gram96_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_10_gram97_run0 := by decide +kernel

private theorem box12134_10_gram97_run : box12134_10_gram96_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_10_gram97_run0 :=
  box12134_10_gram97_run0_eq

private def box12134_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram97_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram97_left : Option (Grid 12) := box12134_10_gram97_leftRows.map Grid.ofRows
private theorem box12134_10_gram97_left_eq : splitChild? row12134Orientation.signs box12134_10_gram97_run0 0 0 3 9 (93197953583196) false = box12134_10_gram97_left := by decide +kernel

private def box12134_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram97_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram97_right : Option (Grid 12) := box12134_10_gram97_rightRows.map Grid.ofRows
private theorem box12134_10_gram97_right_eq : splitChild? row12134Orientation.signs box12134_10_gram97_run0 0 0 3 9 (93197953583196) true = box12134_10_gram97_right := by decide +kernel

private theorem box12134_10_gram98_run : box12134_10_gram97_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram97_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram97_left

private def box12134_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram97_left 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram98_left : Option (Grid 12) := box12134_10_gram98_leftRows.map Grid.ofRows
private theorem box12134_10_gram98_left_eq : splitChild? row12134Orientation.signs box12134_10_gram97_left 0 0 3 10 (-93197953583197) false = box12134_10_gram98_left := by decide +kernel

private def box12134_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram97_left 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram98_right : Option (Grid 12) := box12134_10_gram98_rightRows.map Grid.ofRows
private theorem box12134_10_gram98_right_eq : splitChild? row12134Orientation.signs box12134_10_gram97_left 0 0 3 10 (-93197953583197) true = box12134_10_gram98_right := by decide +kernel

private def box12134_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram98_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_10_gram99_run0 : Option (Grid 12) := box12134_10_gram99_run0Rows.map Grid.ofRows
private theorem box12134_10_gram99_run0_eq : (box12134_10_gram98_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_10_gram99_run0 := by decide +kernel

private theorem box12134_10_gram99_run : box12134_10_gram98_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_10_gram99_run0 :=
  box12134_10_gram99_run0_eq

private def box12134_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram99_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram99_left : Option (Grid 12) := box12134_10_gram99_leftRows.map Grid.ofRows
private theorem box12134_10_gram99_left_eq : splitChild? row12134Orientation.signs box12134_10_gram99_run0 0 0 9 10 (139059443395827) false = box12134_10_gram99_left := by decide +kernel

private def box12134_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram99_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram99_right : Option (Grid 12) := box12134_10_gram99_rightRows.map Grid.ofRows
private theorem box12134_10_gram99_right_eq : splitChild? row12134Orientation.signs box12134_10_gram99_run0 0 0 9 10 (139059443395827) true = box12134_10_gram99_right := by decide +kernel

private def box12134_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram99_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3))).map Grid.toRows)
private def box12134_10_gram100_run0 : Option (Grid 12) := box12134_10_gram100_run0Rows.map Grid.ofRows
private theorem box12134_10_gram100_run0_eq : (box12134_10_gram99_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3)) = box12134_10_gram100_run0 := by decide +kernel

private theorem box12134_10_gram100_run : box12134_10_gram99_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3) = box12134_10_gram100_run0 :=
  box12134_10_gram100_run0_eq

def box12134_10_gram100 : Tree 12 := .close 3 0x74b9b4a997a3
private theorem box12134_10_gram100_checked : box12134_10_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram100_run (by decide +kernel)

private def box12134_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram99_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893))).map Grid.toRows)
private def box12134_10_gram101_run0 : Option (Grid 12) := box12134_10_gram101_run0Rows.map Grid.ofRows
private theorem box12134_10_gram101_run0_eq : (box12134_10_gram99_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893)) = box12134_10_gram101_run0 := by decide +kernel

private theorem box12134_10_gram101_run : box12134_10_gram99_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893) = box12134_10_gram101_run0 :=
  box12134_10_gram101_run0_eq

def box12134_10_gram101 : Tree 12 := .close 9 0x7194917497a397839183817391a487a3a893
private theorem box12134_10_gram101_checked : box12134_10_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram99_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram101_run (by decide +kernel)

def box12134_10_gram99 : Tree 12 := .split 3 0x978387a3a893 9 10 (139059443395827) box12134_10_gram100 box12134_10_gram101
private theorem box12134_10_gram99_checked : box12134_10_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram98_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram99_run box12134_10_gram99_left_eq box12134_10_gram99_right_eq box12134_10_gram100_checked box12134_10_gram101_checked

private def box12134_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram98_right.bind (run row12134Orientation.signs 27 0xa3b9b3a9b3a7b765b39475a3431053a853984398a89484714031958043108193439190314031917491a49783a183817343a987a3a893))).map Grid.toRows)
private def box12134_10_gram102_run0 : Option (Grid 12) := box12134_10_gram102_run0Rows.map Grid.ofRows
private theorem box12134_10_gram102_run0_eq : (box12134_10_gram98_right.bind (run row12134Orientation.signs 27 0xa3b9b3a9b3a7b765b39475a3431053a853984398a89484714031958043108193439190314031917491a49783a183817343a987a3a893)) = box12134_10_gram102_run0 := by decide +kernel

private theorem box12134_10_gram102_run : box12134_10_gram98_right.bind (run row12134Orientation.signs 27 0xa3b9b3a9b3a7b765b39475a3431053a853984398a89484714031958043108193439190314031917491a49783a183817343a987a3a893) = box12134_10_gram102_run0 :=
  box12134_10_gram102_run0_eq

def box12134_10_gram102 : Tree 12 := .close 27 0xa3b9b3a9b3a7b765b39475a3431053a853984398a89484714031958043108193439190314031917491a49783a183817343a987a3a893
private theorem box12134_10_gram102_checked : box12134_10_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram102_run (by decide +kernel)

def box12134_10_gram98 : Tree 12 := .split 0 0x0 3 10 (-93197953583197) box12134_10_gram99 box12134_10_gram102
private theorem box12134_10_gram98_checked : box12134_10_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram98_run box12134_10_gram98_left_eq box12134_10_gram98_right_eq box12134_10_gram99_checked box12134_10_gram102_checked

private def box12134_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram97_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_10_gram103_run0 : Option (Grid 12) := box12134_10_gram103_run0Rows.map Grid.ofRows
private theorem box12134_10_gram103_run0_eq : (box12134_10_gram97_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_10_gram103_run0 := by decide +kernel

private theorem box12134_10_gram103_run : box12134_10_gram97_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_10_gram103_run0 :=
  box12134_10_gram103_run0_eq

private def box12134_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram103_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram103_left : Option (Grid 12) := box12134_10_gram103_leftRows.map Grid.ofRows
private theorem box12134_10_gram103_left_eq : splitChild? row12134Orientation.signs box12134_10_gram103_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram103_left := by decide +kernel

private def box12134_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram103_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram103_right : Option (Grid 12) := box12134_10_gram103_rightRows.map Grid.ofRows
private theorem box12134_10_gram103_right_eq : splitChild? row12134Orientation.signs box12134_10_gram103_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram103_right := by decide +kernel

private def box12134_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_10_gram104_run0 : Option (Grid 12) := box12134_10_gram104_run0Rows.map Grid.ofRows
private theorem box12134_10_gram104_run0_eq : (box12134_10_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893)) = box12134_10_gram104_run0 := by decide +kernel

private theorem box12134_10_gram104_run : box12134_10_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893) = box12134_10_gram104_run0 :=
  box12134_10_gram104_run0_eq

private def box12134_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram104_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram104_left : Option (Grid 12) := box12134_10_gram104_leftRows.map Grid.ofRows
private theorem box12134_10_gram104_left_eq : splitChild? row12134Orientation.signs box12134_10_gram104_run0 0 0 9 10 (139059443395827) false = box12134_10_gram104_left := by decide +kernel

private def box12134_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram104_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram104_right : Option (Grid 12) := box12134_10_gram104_rightRows.map Grid.ofRows
private theorem box12134_10_gram104_right_eq : splitChild? row12134Orientation.signs box12134_10_gram104_run0 0 0 9 10 (139059443395827) true = box12134_10_gram104_right := by decide +kernel

private def box12134_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram104_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794978343bab4a9))).map Grid.toRows)
private def box12134_10_gram105_run0 : Option (Grid 12) := box12134_10_gram105_run0Rows.map Grid.ofRows
private theorem box12134_10_gram105_run0_eq : (box12134_10_gram104_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794978343bab4a9)) = box12134_10_gram105_run0 := by decide +kernel

private theorem box12134_10_gram105_run : box12134_10_gram104_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b794978343bab4a9) = box12134_10_gram105_run0 :=
  box12134_10_gram105_run0_eq

def box12134_10_gram105 : Tree 12 := .close 6 0x43b9b3a7b794978343bab4a9
private theorem box12134_10_gram105_checked : box12134_10_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram104_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram105_run (by decide +kernel)

private def box12134_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram104_right.bind (run row12134Orientation.signs 6 0xa031a1949183a08181a0a890))).map Grid.toRows)
private def box12134_10_gram106_run0 : Option (Grid 12) := box12134_10_gram106_run0Rows.map Grid.ofRows
private theorem box12134_10_gram106_run0_eq : (box12134_10_gram104_right.bind (run row12134Orientation.signs 6 0xa031a1949183a08181a0a890)) = box12134_10_gram106_run0 := by decide +kernel

private theorem box12134_10_gram106_run : box12134_10_gram104_right.bind (run row12134Orientation.signs 6 0xa031a1949183a08181a0a890) = box12134_10_gram106_run0 :=
  box12134_10_gram106_run0_eq

def box12134_10_gram106 : Tree 12 := .close 6 0xa031a1949183a08181a0a890
private theorem box12134_10_gram106_checked : box12134_10_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram106_run (by decide +kernel)

def box12134_10_gram104 : Tree 12 := .split 10 0x90a3a093a0739031a19491837083817387a3a893 9 10 (139059443395827) box12134_10_gram105 box12134_10_gram106
private theorem box12134_10_gram104_checked : box12134_10_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram104_run box12134_10_gram104_left_eq box12134_10_gram104_right_eq box12134_10_gram105_checked box12134_10_gram106_checked

private def box12134_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram103_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893))).map Grid.toRows)
private def box12134_10_gram107_run0 : Option (Grid 12) := box12134_10_gram107_run0Rows.map Grid.ofRows
private theorem box12134_10_gram107_run0_eq : (box12134_10_gram103_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893)) = box12134_10_gram107_run0 := by decide +kernel

private theorem box12134_10_gram107_run : box12134_10_gram103_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893) = box12134_10_gram107_run0 :=
  box12134_10_gram107_run0_eq

private def box12134_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram107_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram107_left : Option (Grid 12) := box12134_10_gram107_leftRows.map Grid.ofRows
private theorem box12134_10_gram107_left_eq : splitChild? row12134Orientation.signs box12134_10_gram107_run0 0 0 9 10 (139059443395827) false = box12134_10_gram107_left := by decide +kernel

private def box12134_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram107_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram107_right : Option (Grid 12) := box12134_10_gram107_rightRows.map Grid.ofRows
private theorem box12134_10_gram107_right_eq : splitChild? row12134Orientation.signs box12134_10_gram107_run0 0 0 9 10 (139059443395827) true = box12134_10_gram107_right := by decide +kernel

private def box12134_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram107_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_10_gram108_run0 : Option (Grid 12) := box12134_10_gram108_run0Rows.map Grid.ofRows
private theorem box12134_10_gram108_run0_eq : (box12134_10_gram107_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9)) = box12134_10_gram108_run0 := by decide +kernel

private theorem box12134_10_gram108_run : box12134_10_gram107_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9) = box12134_10_gram108_run0 :=
  box12134_10_gram108_run0_eq

def box12134_10_gram108 : Tree 12 := .close 7 0x43b9b3a7b794b39497ba43bab4a9
private theorem box12134_10_gram108_checked : box12134_10_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram107_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram108_run (by decide +kernel)

private def box12134_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram107_right.bind (run row12134Orientation.signs 13 0x319891a781a7a1949174819397839183817397ba91a487a3a893))).map Grid.toRows)
private def box12134_10_gram109_run0 : Option (Grid 12) := box12134_10_gram109_run0Rows.map Grid.ofRows
private theorem box12134_10_gram109_run0_eq : (box12134_10_gram107_right.bind (run row12134Orientation.signs 13 0x319891a781a7a1949174819397839183817397ba91a487a3a893)) = box12134_10_gram109_run0 := by decide +kernel

private theorem box12134_10_gram109_run : box12134_10_gram107_right.bind (run row12134Orientation.signs 13 0x319891a781a7a1949174819397839183817397ba91a487a3a893) = box12134_10_gram109_run0 :=
  box12134_10_gram109_run0_eq

def box12134_10_gram109 : Tree 12 := .close 13 0x319891a781a7a1949174819397839183817397ba91a487a3a893
private theorem box12134_10_gram109_checked : box12134_10_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram107_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram109_run (by decide +kernel)

def box12134_10_gram107 : Tree 12 := .split 4 0x9783b3a787a3a893 9 10 (139059443395827) box12134_10_gram108 box12134_10_gram109
private theorem box12134_10_gram107_checked : box12134_10_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram107_run box12134_10_gram107_left_eq box12134_10_gram107_right_eq box12134_10_gram108_checked box12134_10_gram109_checked

def box12134_10_gram103 : Tree 12 := .split 1 0x8193 3 10 (-93197953583197) box12134_10_gram104 box12134_10_gram107
private theorem box12134_10_gram103_checked : box12134_10_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram103_run box12134_10_gram103_left_eq box12134_10_gram103_right_eq box12134_10_gram104_checked box12134_10_gram107_checked

def box12134_10_gram97 : Tree 12 := .split 2 0x97bab4a9 3 9 (93197953583196) box12134_10_gram98 box12134_10_gram103
private theorem box12134_10_gram97_checked : box12134_10_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram97_run box12134_10_gram97_left_eq box12134_10_gram97_right_eq box12134_10_gram98_checked box12134_10_gram103_checked

private def box12134_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram96_right.bind (run row12134Orientation.signs 32 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba75a970a85098b3a7917487a38193a0938173a073903197ba97a8a895b76575b4917487a3708397ba95ba54ba54b9b4a984a997a8a89595a491a4a19487a3a893))).map Grid.toRows)
private def box12134_10_gram110_run0 : Option (Grid 12) := box12134_10_gram110_run0Rows.map Grid.ofRows
private theorem box12134_10_gram110_run0_eq : (box12134_10_gram96_right.bind (run row12134Orientation.signs 32 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba75a970a85098b3a7917487a38193a0938173a073903197ba97a8a895b76575b4917487a3708397ba95ba54ba54b9b4a984a997a8a89595a491a4a19487a3a893)) = box12134_10_gram110_run0 := by decide +kernel

private def box12134_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram110_run0.bind (run row12134Orientation.signs 32 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba))).map Grid.toRows)
private def box12134_10_gram110_run32 : Option (Grid 12) := box12134_10_gram110_run32Rows.map Grid.ofRows
private theorem box12134_10_gram110_run32_eq : (box12134_10_gram110_run0.bind (run row12134Orientation.signs 32 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba)) = box12134_10_gram110_run32 := by decide +kernel

private def box12134_10_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram110_run32.bind (run row12134Orientation.signs 23 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a081))).map Grid.toRows)
private def box12134_10_gram110_run64 : Option (Grid 12) := box12134_10_gram110_run64Rows.map Grid.ofRows
private theorem box12134_10_gram110_run64_eq : (box12134_10_gram110_run32.bind (run row12134Orientation.signs 23 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a081)) = box12134_10_gram110_run64 := by decide +kernel

private theorem box12134_10_gram110_run : box12134_10_gram96_right.bind (run row12134Orientation.signs 87 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba75a970a85098b3a7917487a38193a0938173a073903197ba97a8a895b76575b4917487a3708397ba95ba54ba54b9b4a984a997a8a89595a491a4a19487a3a893) = box12134_10_gram110_run64 :=
  run_from_eq row12134Orientation.signs 32 55 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba75a970a85098b3a7917487a38193a0938173a073903197ba97a8a895b76575b4917487a3708397ba95ba54ba54b9b4a984a997a8a89595a491a4a19487a3a893 box12134_10_gram110_run0_eq (run_from_eq row12134Orientation.signs 32 23 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba box12134_10_gram110_run32_eq (box12134_10_gram110_run64_eq))

def box12134_10_gram110 : Tree 12 := .close 87 0x951090ba51a995a850a85198a09881a7a187b0766095a085b76591a490a4a894a19491748174b05487a3a073a0818471874140319580965043ba97a895a875a8b4a890a870a843985098b3a7a187b765b0a4a894a1948193a09391838173a07360524081847190314031849043ba75a970a85098b3a7917487a38193a0938173a073903197ba97a8a895b76575b4917487a3708397ba95ba54ba54b9b4a984a997a8a89595a491a4a19487a3a893
private theorem box12134_10_gram110_checked : box12134_10_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram110_run (by decide +kernel)

def box12134_10_gram96 : Tree 12 := .split 0 0x0 9 10 (161990188302143) box12134_10_gram97 box12134_10_gram110
private theorem box12134_10_gram96_checked : box12134_10_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram96_run box12134_10_gram96_left_eq box12134_10_gram96_right_eq box12134_10_gram97_checked box12134_10_gram110_checked

private theorem box12134_10_gram111_run : box12134_10_gram95_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram95_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram95_right

private def box12134_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram95_right 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram111_left : Option (Grid 12) := box12134_10_gram111_leftRows.map Grid.ofRows
private theorem box12134_10_gram111_left_eq : splitChild? row12134Orientation.signs box12134_10_gram95_right 0 0 9 10 (161990188302143) false = box12134_10_gram111_left := by decide +kernel

private def box12134_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram95_right 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram111_right : Option (Grid 12) := box12134_10_gram111_rightRows.map Grid.ofRows
private theorem box12134_10_gram111_right_eq : splitChild? row12134Orientation.signs box12134_10_gram95_right 0 0 9 10 (161990188302143) true = box12134_10_gram111_right := by decide +kernel

private def box12134_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram111_left.bind (run row12134Orientation.signs 9 0x4031431040314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_10_gram112_run0 : Option (Grid 12) := box12134_10_gram112_run0Rows.map Grid.ofRows
private theorem box12134_10_gram112_run0_eq : (box12134_10_gram111_left.bind (run row12134Orientation.signs 9 0x4031431040314310403143104031b4a943a9)) = box12134_10_gram112_run0 := by decide +kernel

private theorem box12134_10_gram112_run : box12134_10_gram111_left.bind (run row12134Orientation.signs 9 0x4031431040314310403143104031b4a943a9) = box12134_10_gram112_run0 :=
  box12134_10_gram112_run0_eq

private def box12134_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram112_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram112_left : Option (Grid 12) := box12134_10_gram112_leftRows.map Grid.ofRows
private theorem box12134_10_gram112_left_eq : splitChild? row12134Orientation.signs box12134_10_gram112_run0 0 0 3 9 (93197953583196) false = box12134_10_gram112_left := by decide +kernel

private def box12134_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram112_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram112_right : Option (Grid 12) := box12134_10_gram112_rightRows.map Grid.ofRows
private theorem box12134_10_gram112_right_eq : splitChild? row12134Orientation.signs box12134_10_gram112_run0 0 0 3 9 (93197953583196) true = box12134_10_gram112_right := by decide +kernel

private def box12134_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram112_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7a3944310b76575a3403143a9b394))).map Grid.toRows)
private def box12134_10_gram113_run0 : Option (Grid 12) := box12134_10_gram113_run0Rows.map Grid.ofRows
private theorem box12134_10_gram113_run0_eq : (box12134_10_gram112_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7a3944310b76575a3403143a9b394)) = box12134_10_gram113_run0 := by decide +kernel

private theorem box12134_10_gram113_run : box12134_10_gram112_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7a3944310b76575a3403143a9b394) = box12134_10_gram113_run0 :=
  box12134_10_gram113_run0_eq

def box12134_10_gram113 : Tree 12 := .close 10 0xa3b9b3a9b3a7a3944310b76575a3403143a9b394
private theorem box12134_10_gram113_checked : box12134_10_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram113_run (by decide +kernel)

private def box12134_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram112_right.bind (run row12134Orientation.signs 32 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a073904340318740431097ba43bab3a9b3a7b765a394708487a375a3a893849340315340431043bab3a9b3a7b765b394a39475a34031534043104031431043a9903140314310))).map Grid.toRows)
private def box12134_10_gram114_run0 : Option (Grid 12) := box12134_10_gram114_run0Rows.map Grid.ofRows
private theorem box12134_10_gram114_run0_eq : (box12134_10_gram112_right.bind (run row12134Orientation.signs 32 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a073904340318740431097ba43bab3a9b3a7b765a394708487a375a3a893849340315340431043bab3a9b3a7b765b394a39475a34031534043104031431043a9903140314310)) = box12134_10_gram114_run0 := by decide +kernel

private def box12134_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram114_run0.bind (run row12134Orientation.signs 16 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a07390434031))).map Grid.toRows)
private def box12134_10_gram114_run32 : Option (Grid 12) := box12134_10_gram114_run32Rows.map Grid.ofRows
private theorem box12134_10_gram114_run32_eq : (box12134_10_gram114_run0.bind (run row12134Orientation.signs 16 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a07390434031)) = box12134_10_gram114_run32 := by decide +kernel

private theorem box12134_10_gram114_run : box12134_10_gram112_right.bind (run row12134Orientation.signs 48 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a073904340318740431097ba43bab3a9b3a7b765a394708487a375a3a893849340315340431043bab3a9b3a7b765b394a39475a34031534043104031431043a9903140314310) = box12134_10_gram114_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a073904340318740431097ba43bab3a9b3a7b765a394708487a375a3a893849340315340431043bab3a9b3a7b765b394a39475a34031534043104031431043a9903140314310 box12134_10_gram114_run0_eq (box12134_10_gram114_run32_eq)

def box12134_10_gram114 : Tree 12 := .close 48 0xa093a07393baa3b9b3a9b3a790a4b794a394708487a3a0939783a073904340318740431097ba43bab3a9b3a7b765a394708487a375a3a893849340315340431043bab3a9b3a7b765b394a39475a34031534043104031431043a9903140314310
private theorem box12134_10_gram114_checked : box12134_10_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram114_run (by decide +kernel)

def box12134_10_gram112 : Tree 12 := .split 9 0x4031431040314310403143104031b4a943a9 3 9 (93197953583196) box12134_10_gram113 box12134_10_gram114
private theorem box12134_10_gram112_checked : box12134_10_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram112_run box12134_10_gram112_left_eq box12134_10_gram112_right_eq box12134_10_gram113_checked box12134_10_gram114_checked

private def box12134_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram111_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba97a595809031b765917475a397ba539897a595ba91a4a194))).map Grid.toRows)
private def box12134_10_gram115_run0 : Option (Grid 12) := box12134_10_gram115_run0Rows.map Grid.ofRows
private theorem box12134_10_gram115_run0_eq : (box12134_10_gram111_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba97a595809031b765917475a397ba539897a595ba91a4a194)) = box12134_10_gram115_run0 := by decide +kernel

private theorem box12134_10_gram115_run : box12134_10_gram111_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba97a595809031b765917475a397ba539897a595ba91a4a194) = box12134_10_gram115_run0 :=
  box12134_10_gram115_run0_eq

def box12134_10_gram115 : Tree 12 := .close 17 0xa09595809031917497ba97a595809031b765917475a397ba539897a595ba91a4a194
private theorem box12134_10_gram115_checked : box12134_10_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram115_run (by decide +kernel)

def box12134_10_gram111 : Tree 12 := .split 0 0x0 9 10 (161990188302143) box12134_10_gram112 box12134_10_gram115
private theorem box12134_10_gram111_checked : box12134_10_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram111_run box12134_10_gram111_left_eq box12134_10_gram111_right_eq box12134_10_gram112_checked box12134_10_gram115_checked

def box12134_10_gram95 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12134_10_gram96 box12134_10_gram111
private theorem box12134_10_gram95_checked : box12134_10_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram95_run box12134_10_gram95_left_eq box12134_10_gram95_right_eq box12134_10_gram96_checked box12134_10_gram111_checked

def box12134_10_gram83 : Tree 12 := .split 3 0x539895ba91a4 3 9 (70267208676881) box12134_10_gram84 box12134_10_gram95
theorem box12134_10_gram83_checked : box12134_10_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram83_run box12134_10_gram83_left_eq box12134_10_gram83_right_eq box12134_10_gram84_checked box12134_10_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
