module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_12_gram87_run : box8141_12_gram39_right.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram39_right :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram39_right

private def box8141_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram39_right 0 0 1 7 (47766640692494) false).map Grid.toRows)
private def box8141_12_gram87_left : Option (Grid 12) := box8141_12_gram87_leftRows.map Grid.ofRows
private theorem box8141_12_gram87_left_eq : splitChild? row8141Orientation.signs box8141_12_gram39_right 0 0 1 7 (47766640692494) false = box8141_12_gram87_left := by decide +kernel

private def box8141_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram39_right 0 0 1 7 (47766640692494) true).map Grid.toRows)
private def box8141_12_gram87_right : Option (Grid 12) := box8141_12_gram87_rightRows.map Grid.ofRows
private theorem box8141_12_gram87_right_eq : splitChild? row8141Orientation.signs box8141_12_gram39_right 0 0 1 7 (47766640692494) true = box8141_12_gram87_right := by decide +kernel

private theorem box8141_12_gram88_run : box8141_12_gram87_left.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram87_left :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram87_left

private def box8141_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram87_left 0 0 1 9 (183461331082483) false).map Grid.toRows)
private def box8141_12_gram88_left : Option (Grid 12) := box8141_12_gram88_leftRows.map Grid.ofRows
private theorem box8141_12_gram88_left_eq : splitChild? row8141Orientation.signs box8141_12_gram87_left 0 0 1 9 (183461331082483) false = box8141_12_gram88_left := by decide +kernel

private def box8141_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram87_left 0 0 1 9 (183461331082483) true).map Grid.toRows)
private def box8141_12_gram88_right : Option (Grid 12) := box8141_12_gram88_rightRows.map Grid.ofRows
private theorem box8141_12_gram88_right_eq : splitChild? row8141Orientation.signs box8141_12_gram87_left 0 0 1 9 (183461331082483) true = box8141_12_gram88_right := by decide +kernel

private theorem box8141_12_gram89_run : box8141_12_gram88_left.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram88_left :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram88_left

private def box8141_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram88_left 0 0 1 7 (37177401088476) false).map Grid.toRows)
private def box8141_12_gram89_left : Option (Grid 12) := box8141_12_gram89_leftRows.map Grid.ofRows
private theorem box8141_12_gram89_left_eq : splitChild? row8141Orientation.signs box8141_12_gram88_left 0 0 1 7 (37177401088476) false = box8141_12_gram89_left := by decide +kernel

private def box8141_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram88_left 0 0 1 7 (37177401088476) true).map Grid.toRows)
private def box8141_12_gram89_right : Option (Grid 12) := box8141_12_gram89_rightRows.map Grid.ofRows
private theorem box8141_12_gram89_right_eq : splitChild? row8141Orientation.signs box8141_12_gram88_left 0 0 1 7 (37177401088476) true = box8141_12_gram89_right := by decide +kernel

private def box8141_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram89_left.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031))).map Grid.toRows)
private def box8141_12_gram90_run0 : Option (Grid 12) := box8141_12_gram90_run0Rows.map Grid.ofRows
private theorem box8141_12_gram90_run0_eq : (box8141_12_gram89_left.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031)) = box8141_12_gram90_run0 := by decide +kernel

private theorem box8141_12_gram90_run : box8141_12_gram89_left.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031) = box8141_12_gram90_run0 :=
  box8141_12_gram90_run0_eq

private def box8141_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram90_run0 0 0 1 9 (173351838213277) false).map Grid.toRows)
private def box8141_12_gram90_left : Option (Grid 12) := box8141_12_gram90_leftRows.map Grid.ofRows
private theorem box8141_12_gram90_left_eq : splitChild? row8141Orientation.signs box8141_12_gram90_run0 0 0 1 9 (173351838213277) false = box8141_12_gram90_left := by decide +kernel

private def box8141_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram90_run0 0 0 1 9 (173351838213277) true).map Grid.toRows)
private def box8141_12_gram90_right : Option (Grid 12) := box8141_12_gram90_rightRows.map Grid.ofRows
private theorem box8141_12_gram90_right_eq : splitChild? row8141Orientation.signs box8141_12_gram90_run0 0 0 1 9 (173351838213277) true = box8141_12_gram90_right := by decide +kernel

private def box8141_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram90_left.bind (run row8141Orientation.signs 32 0x64a8a671a1b88197a1b5617451b874a88764816476b174a8b1946174876476b1b471b194b471b496b19496b7b49676b196b7b19451946174b43276b13240b398b276b19476b14371b397b496b1949674617474919371))).map Grid.toRows)
private def box8141_12_gram91_run0 : Option (Grid 12) := box8141_12_gram91_run0Rows.map Grid.ofRows
private theorem box8141_12_gram91_run0_eq : (box8141_12_gram90_left.bind (run row8141Orientation.signs 32 0x64a8a671a1b88197a1b5617451b874a88764816476b174a8b1946174876476b1b471b194b471b496b19496b7b49676b196b7b19451946174b43276b13240b398b276b19476b14371b397b496b1949674617474919371)) = box8141_12_gram91_run0 := by decide +kernel

private def box8141_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram91_run0.bind (run row8141Orientation.signs 11 0x64a8a671a1b88197a1b5617451b874a88764816476b1))).map Grid.toRows)
private def box8141_12_gram91_run32 : Option (Grid 12) := box8141_12_gram91_run32Rows.map Grid.ofRows
private theorem box8141_12_gram91_run32_eq : (box8141_12_gram91_run0.bind (run row8141Orientation.signs 11 0x64a8a671a1b88197a1b5617451b874a88764816476b1)) = box8141_12_gram91_run32 := by decide +kernel

private theorem box8141_12_gram91_run : box8141_12_gram90_left.bind (run row8141Orientation.signs 43 0x64a8a671a1b88197a1b5617451b874a88764816476b174a8b1946174876476b1b471b194b471b496b19496b7b49676b196b7b19451946174b43276b13240b398b276b19476b14371b397b496b1949674617474919371) = box8141_12_gram91_run32 :=
  run_from_eq row8141Orientation.signs 32 11 0x64a8a671a1b88197a1b5617451b874a88764816476b174a8b1946174876476b1b471b194b471b496b19496b7b49676b196b7b19451946174b43276b13240b398b276b19476b14371b397b496b1949674617474919371 box8141_12_gram91_run0_eq (box8141_12_gram91_run32_eq)

def box8141_12_gram91 : Tree 12 := .close 43 0x64a8a671a1b88197a1b5617451b874a88764816476b174a8b1946174876476b1b471b194b471b496b19496b7b49676b196b7b19451946174b43276b13240b398b276b19476b14371b397b496b1949674617474919371
private theorem box8141_12_gram91_checked : box8141_12_gram91.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram91_run (by decide +kernel)

private def box8141_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram90_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_12_gram92_run0 : Option (Grid 12) := box8141_12_gram92_run0Rows.map Grid.ofRows
private theorem box8141_12_gram92_run0_eq : (box8141_12_gram90_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_12_gram92_run0 := by decide +kernel

private theorem box8141_12_gram92_run : box8141_12_gram90_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_12_gram92_run0 :=
  box8141_12_gram92_run0_eq

def box8141_12_gram92 : Tree 12 := .close 1 0x9031
private theorem box8141_12_gram92_checked : box8141_12_gram92.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram92_run (by decide +kernel)

def box8141_12_gram90 : Tree 12 := .split 10 0xb2a5a28596b782b6b27676b17240b19740717031 1 9 (173351838213277) box8141_12_gram91 box8141_12_gram92
private theorem box8141_12_gram90_checked : box8141_12_gram90.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram89_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram90_run box8141_12_gram90_left_eq box8141_12_gram90_right_eq box8141_12_gram91_checked box8141_12_gram92_checked

private def box8141_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram89_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram93_run0 : Option (Grid 12) := box8141_12_gram93_run0Rows.map Grid.ofRows
private theorem box8141_12_gram93_run0_eq : (box8141_12_gram89_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram93_run0 := by decide +kernel

private theorem box8141_12_gram93_run : box8141_12_gram89_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram93_run0 :=
  box8141_12_gram93_run0_eq

def box8141_12_gram93 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram93_checked : box8141_12_gram93.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram93_run (by decide +kernel)

def box8141_12_gram89 : Tree 12 := .split 0 0x0 1 7 (37177401088476) box8141_12_gram90 box8141_12_gram93
private theorem box8141_12_gram89_checked : box8141_12_gram89.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram89_run box8141_12_gram89_left_eq box8141_12_gram89_right_eq box8141_12_gram90_checked box8141_12_gram93_checked

private def box8141_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram88_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_12_gram94_run0 : Option (Grid 12) := box8141_12_gram94_run0Rows.map Grid.ofRows
private theorem box8141_12_gram94_run0_eq : (box8141_12_gram88_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_12_gram94_run0 := by decide +kernel

private theorem box8141_12_gram94_run : box8141_12_gram88_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_12_gram94_run0 :=
  box8141_12_gram94_run0_eq

def box8141_12_gram94 : Tree 12 := .close 1 0x9031
private theorem box8141_12_gram94_checked : box8141_12_gram94.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram94_run (by decide +kernel)

def box8141_12_gram88 : Tree 12 := .split 0 0x0 1 9 (183461331082483) box8141_12_gram89 box8141_12_gram94
private theorem box8141_12_gram88_checked : box8141_12_gram88.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram88_run box8141_12_gram88_left_eq box8141_12_gram88_right_eq box8141_12_gram89_checked box8141_12_gram94_checked

private def box8141_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram87_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram95_run0 : Option (Grid 12) := box8141_12_gram95_run0Rows.map Grid.ofRows
private theorem box8141_12_gram95_run0_eq : (box8141_12_gram87_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram95_run0 := by decide +kernel

private theorem box8141_12_gram95_run : box8141_12_gram87_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram95_run0 :=
  box8141_12_gram95_run0_eq

def box8141_12_gram95 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram95_checked : box8141_12_gram95.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram95_run (by decide +kernel)

def box8141_12_gram87 : Tree 12 := .split 0 0x0 1 7 (47766640692494) box8141_12_gram88 box8141_12_gram95
theorem box8141_12_gram87_checked : box8141_12_gram87.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram87_run box8141_12_gram87_left_eq box8141_12_gram87_right_eq box8141_12_gram88_checked box8141_12_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
