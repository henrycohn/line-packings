module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_9_gram81_run0 : Option (Grid 12) := box30129_9_gram81_run0Rows.map Grid.ofRows
private theorem box30129_9_gram81_run0_eq : (box30129_9_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_9_gram81_run0 := by decide +kernel

private theorem box30129_9_gram81_run : box30129_9_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_9_gram81_run0 :=
  box30129_9_gram81_run0_eq

private def box30129_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_run0 0 0 2 8 (-135268864366168) false).map Grid.toRows)
private def box30129_9_gram81_left : Option (Grid 12) := box30129_9_gram81_leftRows.map Grid.ofRows
private theorem box30129_9_gram81_left_eq : splitChild? row30129Orientation.signs box30129_9_gram81_run0 0 0 2 8 (-135268864366168) false = box30129_9_gram81_left := by decide +kernel

private def box30129_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_run0 0 0 2 8 (-135268864366168) true).map Grid.toRows)
private def box30129_9_gram81_right : Option (Grid 12) := box30129_9_gram81_rightRows.map Grid.ofRows
private theorem box30129_9_gram81_right_eq : splitChild? row30129Orientation.signs box30129_9_gram81_run0 0 0 2 8 (-135268864366168) true = box30129_9_gram81_right := by decide +kernel

private theorem box30129_9_gram82_run : box30129_9_gram81_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram81_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram81_left

private def box30129_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_left 0 0 5 8 (-84206047216767) false).map Grid.toRows)
private def box30129_9_gram82_left : Option (Grid 12) := box30129_9_gram82_leftRows.map Grid.ofRows
private theorem box30129_9_gram82_left_eq : splitChild? row30129Orientation.signs box30129_9_gram81_left 0 0 5 8 (-84206047216767) false = box30129_9_gram82_left := by decide +kernel

private def box30129_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_left 0 0 5 8 (-84206047216767) true).map Grid.toRows)
private def box30129_9_gram82_right : Option (Grid 12) := box30129_9_gram82_rightRows.map Grid.ofRows
private theorem box30129_9_gram82_right_eq : splitChild? row30129Orientation.signs box30129_9_gram81_left 0 0 5 8 (-84206047216767) true = box30129_9_gram82_right := by decide +kernel

private def box30129_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram82_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_9_gram83_run0 : Option (Grid 12) := box30129_9_gram83_run0Rows.map Grid.ofRows
private theorem box30129_9_gram83_run0_eq : (box30129_9_gram82_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_9_gram83_run0 := by decide +kernel

private theorem box30129_9_gram83_run : box30129_9_gram82_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_9_gram83_run0 :=
  box30129_9_gram83_run0_eq

private def box30129_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_run0 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram83_left : Option (Grid 12) := box30129_9_gram83_leftRows.map Grid.ofRows
private theorem box30129_9_gram83_left_eq : splitChild? row30129Orientation.signs box30129_9_gram83_run0 0 0 2 8 (-171375553287005) false = box30129_9_gram83_left := by decide +kernel

private def box30129_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_run0 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram83_right : Option (Grid 12) := box30129_9_gram83_rightRows.map Grid.ofRows
private theorem box30129_9_gram83_right_eq : splitChild? row30129Orientation.signs box30129_9_gram83_run0 0 0 2 8 (-171375553287005) true = box30129_9_gram83_right := by decide +kernel

private theorem box30129_9_gram84_run : box30129_9_gram83_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram83_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram83_left

private def box30129_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_left 0 0 5 8 (-109081245175505) false).map Grid.toRows)
private def box30129_9_gram84_left : Option (Grid 12) := box30129_9_gram84_leftRows.map Grid.ofRows
private theorem box30129_9_gram84_left_eq : splitChild? row30129Orientation.signs box30129_9_gram83_left 0 0 5 8 (-109081245175505) false = box30129_9_gram84_left := by decide +kernel

private def box30129_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_left 0 0 5 8 (-109081245175505) true).map Grid.toRows)
private def box30129_9_gram84_right : Option (Grid 12) := box30129_9_gram84_rightRows.map Grid.ofRows
private theorem box30129_9_gram84_right_eq : splitChild? row30129Orientation.signs box30129_9_gram83_left 0 0 5 8 (-109081245175505) true = box30129_9_gram84_right := by decide +kernel

private def box30129_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram84_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram85_run0 : Option (Grid 12) := box30129_9_gram85_run0Rows.map Grid.ofRows
private theorem box30129_9_gram85_run0_eq : (box30129_9_gram84_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram85_run0 := by decide +kernel

private theorem box30129_9_gram85_run : box30129_9_gram84_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram85_run0 :=
  box30129_9_gram85_run0_eq

def box30129_9_gram85 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram85_checked : box30129_9_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram85_run (by decide +kernel)

private def box30129_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram84_right.bind (run row30129Orientation.signs 26 0x61baa6b8a6856582865286b561b4b594b1949154658264b854b8a6b586b5ba85b594658254b886b5b5946582865254b865828652))).map Grid.toRows)
private def box30129_9_gram86_run0 : Option (Grid 12) := box30129_9_gram86_run0Rows.map Grid.ofRows
private theorem box30129_9_gram86_run0_eq : (box30129_9_gram84_right.bind (run row30129Orientation.signs 26 0x61baa6b8a6856582865286b561b4b594b1949154658264b854b8a6b586b5ba85b594658254b886b5b5946582865254b865828652)) = box30129_9_gram86_run0 := by decide +kernel

private theorem box30129_9_gram86_run : box30129_9_gram84_right.bind (run row30129Orientation.signs 26 0x61baa6b8a6856582865286b561b4b594b1949154658264b854b8a6b586b5ba85b594658254b886b5b5946582865254b865828652) = box30129_9_gram86_run0 :=
  box30129_9_gram86_run0_eq

private def box30129_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram86_run0 0 0 4 5 (135717081132308) false).map Grid.toRows)
private def box30129_9_gram86_left : Option (Grid 12) := box30129_9_gram86_leftRows.map Grid.ofRows
private theorem box30129_9_gram86_left_eq : splitChild? row30129Orientation.signs box30129_9_gram86_run0 0 0 4 5 (135717081132308) false = box30129_9_gram86_left := by decide +kernel

private def box30129_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram86_run0 0 0 4 5 (135717081132308) true).map Grid.toRows)
private def box30129_9_gram86_right : Option (Grid 12) := box30129_9_gram86_rightRows.map Grid.ofRows
private theorem box30129_9_gram86_right_eq : splitChild? row30129Orientation.signs box30129_9_gram86_run0 0 0 4 5 (135717081132308) true = box30129_9_gram86_right := by decide +kernel

private def box30129_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram86_left.bind (run row30129Orientation.signs 12 0x61b881b6b1a6a6b586b581b561b5ba85b594b19491546152))).map Grid.toRows)
private def box30129_9_gram87_run0 : Option (Grid 12) := box30129_9_gram87_run0Rows.map Grid.ofRows
private theorem box30129_9_gram87_run0_eq : (box30129_9_gram86_left.bind (run row30129Orientation.signs 12 0x61b881b6b1a6a6b586b581b561b5ba85b594b19491546152)) = box30129_9_gram87_run0 := by decide +kernel

private theorem box30129_9_gram87_run : box30129_9_gram86_left.bind (run row30129Orientation.signs 12 0x61b881b6b1a6a6b586b581b561b5ba85b594b19491546152) = box30129_9_gram87_run0 :=
  box30129_9_gram87_run0_eq

def box30129_9_gram87 : Tree 12 := .close 12 0x61b881b6b1a6a6b586b581b561b5ba85b594b19491546152
private theorem box30129_9_gram87_checked : box30129_9_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram87_run (by decide +kernel)

private def box30129_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram86_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram88_run0 : Option (Grid 12) := box30129_9_gram88_run0Rows.map Grid.ofRows
private theorem box30129_9_gram88_run0_eq : (box30129_9_gram86_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram88_run0 := by decide +kernel

private theorem box30129_9_gram88_run : box30129_9_gram86_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram88_run0 :=
  box30129_9_gram88_run0_eq

def box30129_9_gram88 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram88_checked : box30129_9_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram88_run (by decide +kernel)

def box30129_9_gram86 : Tree 12 := .split 26 0x61baa6b8a6856582865286b561b4b594b1949154658264b854b8a6b586b5ba85b594658254b886b5b5946582865254b865828652 4 5 (135717081132308) box30129_9_gram87 box30129_9_gram88
private theorem box30129_9_gram86_checked : box30129_9_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram86_run box30129_9_gram86_left_eq box30129_9_gram86_right_eq box30129_9_gram87_checked box30129_9_gram88_checked

def box30129_9_gram84 : Tree 12 := .split 0 0x0 5 8 (-109081245175505) box30129_9_gram85 box30129_9_gram86
private theorem box30129_9_gram84_checked : box30129_9_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram84_run box30129_9_gram84_left_eq box30129_9_gram84_right_eq box30129_9_gram85_checked box30129_9_gram86_checked

private theorem box30129_9_gram89_run : box30129_9_gram83_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram83_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram83_right

private def box30129_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_right 0 0 5 8 (-109081245175505) false).map Grid.toRows)
private def box30129_9_gram89_left : Option (Grid 12) := box30129_9_gram89_leftRows.map Grid.ofRows
private theorem box30129_9_gram89_left_eq : splitChild? row30129Orientation.signs box30129_9_gram83_right 0 0 5 8 (-109081245175505) false = box30129_9_gram89_left := by decide +kernel

private def box30129_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram83_right 0 0 5 8 (-109081245175505) true).map Grid.toRows)
private def box30129_9_gram89_right : Option (Grid 12) := box30129_9_gram89_rightRows.map Grid.ofRows
private theorem box30129_9_gram89_right_eq : splitChild? row30129Orientation.signs box30129_9_gram83_right 0 0 5 8 (-109081245175505) true = box30129_9_gram89_right := by decide +kernel

private def box30129_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram89_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram90_run0 : Option (Grid 12) := box30129_9_gram90_run0Rows.map Grid.ofRows
private theorem box30129_9_gram90_run0_eq : (box30129_9_gram89_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram90_run0 := by decide +kernel

private theorem box30129_9_gram90_run : box30129_9_gram89_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram90_run0 :=
  box30129_9_gram90_run0_eq

def box30129_9_gram90 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram90_checked : box30129_9_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram90_run (by decide +kernel)

private def box30129_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram89_right.bind (run row30129Orientation.signs 17 0x658286b5b594658254b886b5b594658264b854b886b5b594658254b886b565828652))).map Grid.toRows)
private def box30129_9_gram91_run0 : Option (Grid 12) := box30129_9_gram91_run0Rows.map Grid.ofRows
private theorem box30129_9_gram91_run0_eq : (box30129_9_gram89_right.bind (run row30129Orientation.signs 17 0x658286b5b594658254b886b5b594658264b854b886b5b594658254b886b565828652)) = box30129_9_gram91_run0 := by decide +kernel

private theorem box30129_9_gram91_run : box30129_9_gram89_right.bind (run row30129Orientation.signs 17 0x658286b5b594658254b886b5b594658264b854b886b5b594658254b886b565828652) = box30129_9_gram91_run0 :=
  box30129_9_gram91_run0_eq

private def box30129_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram91_run0 0 0 4 5 (135717081132308) false).map Grid.toRows)
private def box30129_9_gram91_left : Option (Grid 12) := box30129_9_gram91_leftRows.map Grid.ofRows
private theorem box30129_9_gram91_left_eq : splitChild? row30129Orientation.signs box30129_9_gram91_run0 0 0 4 5 (135717081132308) false = box30129_9_gram91_left := by decide +kernel

private def box30129_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram91_run0 0 0 4 5 (135717081132308) true).map Grid.toRows)
private def box30129_9_gram91_right : Option (Grid 12) := box30129_9_gram91_rightRows.map Grid.ofRows
private theorem box30129_9_gram91_right_eq : splitChild? row30129Orientation.signs box30129_9_gram91_run0 0 0 4 5 (135717081132308) true = box30129_9_gram91_right := by decide +kernel

private def box30129_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram91_left.bind (run row30129Orientation.signs 9 0xb56161b886b581b561b4b594b19491546152))).map Grid.toRows)
private def box30129_9_gram92_run0 : Option (Grid 12) := box30129_9_gram92_run0Rows.map Grid.ofRows
private theorem box30129_9_gram92_run0_eq : (box30129_9_gram91_left.bind (run row30129Orientation.signs 9 0xb56161b886b581b561b4b594b19491546152)) = box30129_9_gram92_run0 := by decide +kernel

private theorem box30129_9_gram92_run : box30129_9_gram91_left.bind (run row30129Orientation.signs 9 0xb56161b886b581b561b4b594b19491546152) = box30129_9_gram92_run0 :=
  box30129_9_gram92_run0_eq

def box30129_9_gram92 : Tree 12 := .close 9 0xb56161b886b581b561b4b594b19491546152
private theorem box30129_9_gram92_checked : box30129_9_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram92_run (by decide +kernel)

private def box30129_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram91_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram93_run0 : Option (Grid 12) := box30129_9_gram93_run0Rows.map Grid.ofRows
private theorem box30129_9_gram93_run0_eq : (box30129_9_gram91_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram93_run0 := by decide +kernel

private theorem box30129_9_gram93_run : box30129_9_gram91_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram93_run0 :=
  box30129_9_gram93_run0_eq

def box30129_9_gram93 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram93_checked : box30129_9_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram93_run (by decide +kernel)

def box30129_9_gram91 : Tree 12 := .split 17 0x658286b5b594658254b886b5b594658264b854b886b5b594658254b886b565828652 4 5 (135717081132308) box30129_9_gram92 box30129_9_gram93
private theorem box30129_9_gram91_checked : box30129_9_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram91_run box30129_9_gram91_left_eq box30129_9_gram91_right_eq box30129_9_gram92_checked box30129_9_gram93_checked

def box30129_9_gram89 : Tree 12 := .split 0 0x0 5 8 (-109081245175505) box30129_9_gram90 box30129_9_gram91
private theorem box30129_9_gram89_checked : box30129_9_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram89_run box30129_9_gram89_left_eq box30129_9_gram89_right_eq box30129_9_gram90_checked box30129_9_gram91_checked

def box30129_9_gram83 : Tree 12 := .split 1 0xb485 2 8 (-171375553287005) box30129_9_gram84 box30129_9_gram89
private theorem box30129_9_gram83_checked : box30129_9_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram83_run box30129_9_gram83_left_eq box30129_9_gram83_right_eq box30129_9_gram84_checked box30129_9_gram89_checked

private theorem box30129_9_gram94_run : box30129_9_gram82_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram82_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram82_right

private def box30129_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram82_right 0 0 4 5 (161714204899518) false).map Grid.toRows)
private def box30129_9_gram94_left : Option (Grid 12) := box30129_9_gram94_leftRows.map Grid.ofRows
private theorem box30129_9_gram94_left_eq : splitChild? row30129Orientation.signs box30129_9_gram82_right 0 0 4 5 (161714204899518) false = box30129_9_gram94_left := by decide +kernel

private def box30129_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram82_right 0 0 4 5 (161714204899518) true).map Grid.toRows)
private def box30129_9_gram94_right : Option (Grid 12) := box30129_9_gram94_rightRows.map Grid.ofRows
private theorem box30129_9_gram94_right_eq : splitChild? row30129Orientation.signs box30129_9_gram82_right 0 0 4 5 (161714204899518) true = box30129_9_gram94_right := by decide +kernel

private def box30129_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram94_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_9_gram95_run0 : Option (Grid 12) := box30129_9_gram95_run0Rows.map Grid.ofRows
private theorem box30129_9_gram95_run0_eq : (box30129_9_gram94_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_9_gram95_run0 := by decide +kernel

private theorem box30129_9_gram95_run : box30129_9_gram94_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_9_gram95_run0 :=
  box30129_9_gram95_run0_eq

private def box30129_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram95_run0 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram95_left : Option (Grid 12) := box30129_9_gram95_leftRows.map Grid.ofRows
private theorem box30129_9_gram95_left_eq : splitChild? row30129Orientation.signs box30129_9_gram95_run0 0 0 2 8 (-171375553287005) false = box30129_9_gram95_left := by decide +kernel

private def box30129_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram95_run0 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram95_right : Option (Grid 12) := box30129_9_gram95_rightRows.map Grid.ofRows
private theorem box30129_9_gram95_right_eq : splitChild? row30129Orientation.signs box30129_9_gram95_run0 0 0 2 8 (-171375553287005) true = box30129_9_gram95_right := by decide +kernel

private def box30129_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562))).map Grid.toRows)
private def box30129_9_gram96_run0 : Option (Grid 12) := box30129_9_gram96_run0Rows.map Grid.ofRows
private theorem box30129_9_gram96_run0_eq : (box30129_9_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562)) = box30129_9_gram96_run0 := by decide +kernel

private theorem box30129_9_gram96_run : box30129_9_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562) = box30129_9_gram96_run0 :=
  box30129_9_gram96_run0_eq

private def box30129_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_run0 0 0 4 5 (139357653408281) false).map Grid.toRows)
private def box30129_9_gram96_left : Option (Grid 12) := box30129_9_gram96_leftRows.map Grid.ofRows
private theorem box30129_9_gram96_left_eq : splitChild? row30129Orientation.signs box30129_9_gram96_run0 0 0 4 5 (139357653408281) false = box30129_9_gram96_left := by decide +kernel

private def box30129_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_run0 0 0 4 5 (139357653408281) true).map Grid.toRows)
private def box30129_9_gram96_right : Option (Grid 12) := box30129_9_gram96_rightRows.map Grid.ofRows
private theorem box30129_9_gram96_right_eq : splitChild? row30129Orientation.signs box30129_9_gram96_run0 0 0 4 5 (139357653408281) true = box30129_9_gram96_right := by decide +kernel

private theorem box30129_9_gram97_run : box30129_9_gram96_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram96_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram96_left

private def box30129_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_left 0 0 5 8 (-64117643302412) false).map Grid.toRows)
private def box30129_9_gram97_left : Option (Grid 12) := box30129_9_gram97_leftRows.map Grid.ofRows
private theorem box30129_9_gram97_left_eq : splitChild? row30129Orientation.signs box30129_9_gram96_left 0 0 5 8 (-64117643302412) false = box30129_9_gram97_left := by decide +kernel

private def box30129_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_left 0 0 5 8 (-64117643302412) true).map Grid.toRows)
private def box30129_9_gram97_right : Option (Grid 12) := box30129_9_gram97_rightRows.map Grid.ofRows
private theorem box30129_9_gram97_right_eq : splitChild? row30129Orientation.signs box30129_9_gram96_left 0 0 5 8 (-64117643302412) true = box30129_9_gram97_right := by decide +kernel

private def box30129_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_9_gram98_run0 : Option (Grid 12) := box30129_9_gram98_run0Rows.map Grid.ofRows
private theorem box30129_9_gram98_run0_eq : (box30129_9_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_9_gram98_run0 := by decide +kernel

private theorem box30129_9_gram98_run : box30129_9_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_9_gram98_run0 :=
  box30129_9_gram98_run0_eq

def box30129_9_gram98 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_9_gram98_checked : box30129_9_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram98_run (by decide +kernel)

private def box30129_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_9_gram99_run0 : Option (Grid 12) := box30129_9_gram99_run0Rows.map Grid.ofRows
private theorem box30129_9_gram99_run0_eq : (box30129_9_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_9_gram99_run0 := by decide +kernel

private theorem box30129_9_gram99_run : box30129_9_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_9_gram99_run0 :=
  box30129_9_gram99_run0_eq

def box30129_9_gram99 : Tree 12 := .close 2 0x856265b8
private theorem box30129_9_gram99_checked : box30129_9_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram99_run (by decide +kernel)

def box30129_9_gram97 : Tree 12 := .split 0 0x0 5 8 (-64117643302412) box30129_9_gram98 box30129_9_gram99
private theorem box30129_9_gram97_checked : box30129_9_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram97_run box30129_9_gram97_left_eq box30129_9_gram97_right_eq box30129_9_gram98_checked box30129_9_gram99_checked

private theorem box30129_9_gram100_run : box30129_9_gram96_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram96_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram96_right

private def box30129_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_right 0 0 5 8 (-64117643302412) false).map Grid.toRows)
private def box30129_9_gram100_left : Option (Grid 12) := box30129_9_gram100_leftRows.map Grid.ofRows
private theorem box30129_9_gram100_left_eq : splitChild? row30129Orientation.signs box30129_9_gram96_right 0 0 5 8 (-64117643302412) false = box30129_9_gram100_left := by decide +kernel

private def box30129_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram96_right 0 0 5 8 (-64117643302412) true).map Grid.toRows)
private def box30129_9_gram100_right : Option (Grid 12) := box30129_9_gram100_rightRows.map Grid.ofRows
private theorem box30129_9_gram100_right_eq : splitChild? row30129Orientation.signs box30129_9_gram96_right 0 0 5 8 (-64117643302412) true = box30129_9_gram100_right := by decide +kernel

private def box30129_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram100_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram101_run0 : Option (Grid 12) := box30129_9_gram101_run0Rows.map Grid.ofRows
private theorem box30129_9_gram101_run0_eq : (box30129_9_gram100_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram101_run0 := by decide +kernel

private theorem box30129_9_gram101_run : box30129_9_gram100_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram101_run0 :=
  box30129_9_gram101_run0_eq

def box30129_9_gram101 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram101_checked : box30129_9_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram101_run (by decide +kernel)

private def box30129_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_9_gram102_run0 : Option (Grid 12) := box30129_9_gram102_run0Rows.map Grid.ofRows
private theorem box30129_9_gram102_run0_eq : (box30129_9_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_9_gram102_run0 := by decide +kernel

private theorem box30129_9_gram102_run : box30129_9_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_9_gram102_run0 :=
  box30129_9_gram102_run0_eq

def box30129_9_gram102 : Tree 12 := .close 2 0x856265b8
private theorem box30129_9_gram102_checked : box30129_9_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram102_run (by decide +kernel)

def box30129_9_gram100 : Tree 12 := .split 0 0x0 5 8 (-64117643302412) box30129_9_gram101 box30129_9_gram102
private theorem box30129_9_gram100_checked : box30129_9_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram100_run box30129_9_gram100_left_eq box30129_9_gram100_right_eq box30129_9_gram101_checked box30129_9_gram102_checked

def box30129_9_gram96 : Tree 12 := .split 4 0x8652658286528562 4 5 (139357653408281) box30129_9_gram97 box30129_9_gram100
private theorem box30129_9_gram96_checked : box30129_9_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram96_run box30129_9_gram96_left_eq box30129_9_gram96_right_eq box30129_9_gram97_checked box30129_9_gram100_checked

private def box30129_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram95_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_9_gram103_run0 : Option (Grid 12) := box30129_9_gram103_run0Rows.map Grid.ofRows
private theorem box30129_9_gram103_run0_eq : (box30129_9_gram95_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_9_gram103_run0 := by decide +kernel

private theorem box30129_9_gram103_run : box30129_9_gram95_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_9_gram103_run0 :=
  box30129_9_gram103_run0_eq

private def box30129_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram103_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram103_left : Option (Grid 12) := box30129_9_gram103_leftRows.map Grid.ofRows
private theorem box30129_9_gram103_left_eq : splitChild? row30129Orientation.signs box30129_9_gram103_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram103_left := by decide +kernel

private def box30129_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram103_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram103_right : Option (Grid 12) := box30129_9_gram103_rightRows.map Grid.ofRows
private theorem box30129_9_gram103_right_eq : splitChild? row30129Orientation.signs box30129_9_gram103_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram103_right := by decide +kernel

private def box30129_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram103_left.bind (run row30129Orientation.signs 20 0x865242b886b5b26521946582865242b886b56582865286b5b2656582865286b5b485b285a2856582))).map Grid.toRows)
private def box30129_9_gram104_run0 : Option (Grid 12) := box30129_9_gram104_run0Rows.map Grid.ofRows
private theorem box30129_9_gram104_run0_eq : (box30129_9_gram103_left.bind (run row30129Orientation.signs 20 0x865242b886b5b26521946582865242b886b56582865286b5b2656582865286b5b485b285a2856582)) = box30129_9_gram104_run0 := by decide +kernel

private theorem box30129_9_gram104_run : box30129_9_gram103_left.bind (run row30129Orientation.signs 20 0x865242b886b5b26521946582865242b886b56582865286b5b2656582865286b5b485b285a2856582) = box30129_9_gram104_run0 :=
  box30129_9_gram104_run0_eq

private def box30129_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram104_run0 0 0 4 5 (139357653408281) false).map Grid.toRows)
private def box30129_9_gram104_left : Option (Grid 12) := box30129_9_gram104_leftRows.map Grid.ofRows
private theorem box30129_9_gram104_left_eq : splitChild? row30129Orientation.signs box30129_9_gram104_run0 0 0 4 5 (139357653408281) false = box30129_9_gram104_left := by decide +kernel

private def box30129_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram104_run0 0 0 4 5 (139357653408281) true).map Grid.toRows)
private def box30129_9_gram104_right : Option (Grid 12) := box30129_9_gram104_rightRows.map Grid.ofRows
private theorem box30129_9_gram104_right_eq : splitChild? row30129Orientation.signs box30129_9_gram104_run0 0 0 4 5 (139357653408281) true = box30129_9_gram104_right := by decide +kernel

private def box30129_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram104_left.bind (run row30129Orientation.signs 15 0x50644052504250414062605440515042425164b886b56485219491546582))).map Grid.toRows)
private def box30129_9_gram105_run0 : Option (Grid 12) := box30129_9_gram105_run0Rows.map Grid.ofRows
private theorem box30129_9_gram105_run0_eq : (box30129_9_gram104_left.bind (run row30129Orientation.signs 15 0x50644052504250414062605440515042425164b886b56485219491546582)) = box30129_9_gram105_run0 := by decide +kernel

private theorem box30129_9_gram105_run : box30129_9_gram104_left.bind (run row30129Orientation.signs 15 0x50644052504250414062605440515042425164b886b56485219491546582) = box30129_9_gram105_run0 :=
  box30129_9_gram105_run0_eq

def box30129_9_gram105 : Tree 12 := .close 15 0x50644052504250414062605440515042425164b886b56485219491546582
private theorem box30129_9_gram105_checked : box30129_9_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram105_run (by decide +kernel)

private def box30129_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram104_right.bind (run row30129Orientation.signs 32 0x70a5a0858065a074506470547063a052805260524052764250425041726440627642425164b886b572a5a4856485608575a421949154658280628052605242515041))).map Grid.toRows)
private def box30129_9_gram106_run0 : Option (Grid 12) := box30129_9_gram106_run0Rows.map Grid.ofRows
private theorem box30129_9_gram106_run0_eq : (box30129_9_gram104_right.bind (run row30129Orientation.signs 32 0x70a5a0858065a074506470547063a052805260524052764250425041726440627642425164b886b572a5a4856485608575a421949154658280628052605242515041)) = box30129_9_gram106_run0 := by decide +kernel

private def box30129_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram106_run0.bind (run row30129Orientation.signs 1 0x70a5))).map Grid.toRows)
private def box30129_9_gram106_run32 : Option (Grid 12) := box30129_9_gram106_run32Rows.map Grid.ofRows
private theorem box30129_9_gram106_run32_eq : (box30129_9_gram106_run0.bind (run row30129Orientation.signs 1 0x70a5)) = box30129_9_gram106_run32 := by decide +kernel

private theorem box30129_9_gram106_run : box30129_9_gram104_right.bind (run row30129Orientation.signs 33 0x70a5a0858065a074506470547063a052805260524052764250425041726440627642425164b886b572a5a4856485608575a421949154658280628052605242515041) = box30129_9_gram106_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x70a5a0858065a074506470547063a052805260524052764250425041726440627642425164b886b572a5a4856485608575a421949154658280628052605242515041 box30129_9_gram106_run0_eq (box30129_9_gram106_run32_eq)

def box30129_9_gram106 : Tree 12 := .close 33 0x70a5a0858065a074506470547063a052805260524052764250425041726440627642425164b886b572a5a4856485608575a421949154658280628052605242515041
private theorem box30129_9_gram106_checked : box30129_9_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram106_run (by decide +kernel)

def box30129_9_gram104 : Tree 12 := .split 20 0x865242b886b5b26521946582865242b886b56582865286b5b2656582865286b5b485b285a2856582 4 5 (139357653408281) box30129_9_gram105 box30129_9_gram106
private theorem box30129_9_gram104_checked : box30129_9_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram104_run box30129_9_gram104_left_eq box30129_9_gram104_right_eq box30129_9_gram105_checked box30129_9_gram106_checked

private def box30129_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram103_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_9_gram107_run0 : Option (Grid 12) := box30129_9_gram107_run0Rows.map Grid.ofRows
private theorem box30129_9_gram107_run0_eq : (box30129_9_gram103_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_9_gram107_run0 := by decide +kernel

private theorem box30129_9_gram107_run : box30129_9_gram103_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_9_gram107_run0 :=
  box30129_9_gram107_run0_eq

def box30129_9_gram107 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_9_gram107_checked : box30129_9_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram107_run (by decide +kernel)

def box30129_9_gram103 : Tree 12 := .split 2 0x65828652 5 8 (-53761727039341) box30129_9_gram104 box30129_9_gram107
private theorem box30129_9_gram103_checked : box30129_9_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram103_run box30129_9_gram103_left_eq box30129_9_gram103_right_eq box30129_9_gram104_checked box30129_9_gram107_checked

def box30129_9_gram95 : Tree 12 := .split 1 0x9154 2 8 (-171375553287005) box30129_9_gram96 box30129_9_gram103
private theorem box30129_9_gram95_checked : box30129_9_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram95_run box30129_9_gram95_left_eq box30129_9_gram95_right_eq box30129_9_gram96_checked box30129_9_gram103_checked

private theorem box30129_9_gram108_run : box30129_9_gram94_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram94_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram94_right

private def box30129_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram94_right 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram108_left : Option (Grid 12) := box30129_9_gram108_leftRows.map Grid.ofRows
private theorem box30129_9_gram108_left_eq : splitChild? row30129Orientation.signs box30129_9_gram94_right 0 0 2 8 (-171375553287005) false = box30129_9_gram108_left := by decide +kernel

private def box30129_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram94_right 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram108_right : Option (Grid 12) := box30129_9_gram108_rightRows.map Grid.ofRows
private theorem box30129_9_gram108_right_eq : splitChild? row30129Orientation.signs box30129_9_gram94_right 0 0 2 8 (-171375553287005) true = box30129_9_gram108_right := by decide +kernel

private def box30129_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram108_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_9_gram109_run0 : Option (Grid 12) := box30129_9_gram109_run0Rows.map Grid.ofRows
private theorem box30129_9_gram109_run0_eq : (box30129_9_gram108_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_9_gram109_run0 := by decide +kernel

private theorem box30129_9_gram109_run : box30129_9_gram108_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_9_gram109_run0 :=
  box30129_9_gram109_run0_eq

def box30129_9_gram109 : Tree 12 := .close 2 0x80548562
private theorem box30129_9_gram109_checked : box30129_9_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram109_run (by decide +kernel)

private def box30129_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram108_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_9_gram110_run0 : Option (Grid 12) := box30129_9_gram110_run0Rows.map Grid.ofRows
private theorem box30129_9_gram110_run0_eq : (box30129_9_gram108_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_9_gram110_run0 := by decide +kernel

private theorem box30129_9_gram110_run : box30129_9_gram108_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_9_gram110_run0 :=
  box30129_9_gram110_run0_eq

private def box30129_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram110_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram110_left : Option (Grid 12) := box30129_9_gram110_leftRows.map Grid.ofRows
private theorem box30129_9_gram110_left_eq : splitChild? row30129Orientation.signs box30129_9_gram110_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram110_left := by decide +kernel

private def box30129_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram110_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram110_right : Option (Grid 12) := box30129_9_gram110_rightRows.map Grid.ofRows
private theorem box30129_9_gram110_right_eq : splitChild? row30129Orientation.signs box30129_9_gram110_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram110_right := by decide +kernel

private def box30129_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram110_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram111_run0 : Option (Grid 12) := box30129_9_gram111_run0Rows.map Grid.ofRows
private theorem box30129_9_gram111_run0_eq : (box30129_9_gram110_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram111_run0 := by decide +kernel

private theorem box30129_9_gram111_run : box30129_9_gram110_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram111_run0 :=
  box30129_9_gram111_run0_eq

def box30129_9_gram111 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram111_checked : box30129_9_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram111_run (by decide +kernel)

private def box30129_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram110_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_9_gram112_run0 : Option (Grid 12) := box30129_9_gram112_run0Rows.map Grid.ofRows
private theorem box30129_9_gram112_run0_eq : (box30129_9_gram110_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_9_gram112_run0 := by decide +kernel

private theorem box30129_9_gram112_run : box30129_9_gram110_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_9_gram112_run0 :=
  box30129_9_gram112_run0_eq

def box30129_9_gram112 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_9_gram112_checked : box30129_9_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram112_run (by decide +kernel)

def box30129_9_gram110 : Tree 12 := .split 2 0x65828652 5 8 (-53761727039341) box30129_9_gram111 box30129_9_gram112
private theorem box30129_9_gram110_checked : box30129_9_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram110_run box30129_9_gram110_left_eq box30129_9_gram110_right_eq box30129_9_gram111_checked box30129_9_gram112_checked

def box30129_9_gram108 : Tree 12 := .split 0 0x0 2 8 (-171375553287005) box30129_9_gram109 box30129_9_gram110
private theorem box30129_9_gram108_checked : box30129_9_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram108_run box30129_9_gram108_left_eq box30129_9_gram108_right_eq box30129_9_gram109_checked box30129_9_gram110_checked

def box30129_9_gram94 : Tree 12 := .split 0 0x0 4 5 (161714204899518) box30129_9_gram95 box30129_9_gram108
private theorem box30129_9_gram94_checked : box30129_9_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram94_run box30129_9_gram94_left_eq box30129_9_gram94_right_eq box30129_9_gram95_checked box30129_9_gram108_checked

def box30129_9_gram82 : Tree 12 := .split 0 0x0 5 8 (-84206047216767) box30129_9_gram83 box30129_9_gram94
private theorem box30129_9_gram82_checked : box30129_9_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram82_run box30129_9_gram82_left_eq box30129_9_gram82_right_eq box30129_9_gram83_checked box30129_9_gram94_checked

private theorem box30129_9_gram113_run : box30129_9_gram81_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram81_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram81_right

private def box30129_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_right 0 0 5 8 (-84206047216767) false).map Grid.toRows)
private def box30129_9_gram113_left : Option (Grid 12) := box30129_9_gram113_leftRows.map Grid.ofRows
private theorem box30129_9_gram113_left_eq : splitChild? row30129Orientation.signs box30129_9_gram81_right 0 0 5 8 (-84206047216767) false = box30129_9_gram113_left := by decide +kernel

private def box30129_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram81_right 0 0 5 8 (-84206047216767) true).map Grid.toRows)
private def box30129_9_gram113_right : Option (Grid 12) := box30129_9_gram113_rightRows.map Grid.ofRows
private theorem box30129_9_gram113_right_eq : splitChild? row30129Orientation.signs box30129_9_gram81_right 0 0 5 8 (-84206047216767) true = box30129_9_gram113_right := by decide +kernel

private def box30129_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram113_left.bind (run row30129Orientation.signs 12 0x4251219881b5b194915454b89185859498b486b5b4854285))).map Grid.toRows)
private def box30129_9_gram114_run0 : Option (Grid 12) := box30129_9_gram114_run0Rows.map Grid.ofRows
private theorem box30129_9_gram114_run0_eq : (box30129_9_gram113_left.bind (run row30129Orientation.signs 12 0x4251219881b5b194915454b89185859498b486b5b4854285)) = box30129_9_gram114_run0 := by decide +kernel

private theorem box30129_9_gram114_run : box30129_9_gram113_left.bind (run row30129Orientation.signs 12 0x4251219881b5b194915454b89185859498b486b5b4854285) = box30129_9_gram114_run0 :=
  box30129_9_gram114_run0_eq

private def box30129_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram114_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram114_left : Option (Grid 12) := box30129_9_gram114_leftRows.map Grid.ofRows
private theorem box30129_9_gram114_left_eq : splitChild? row30129Orientation.signs box30129_9_gram114_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram114_left := by decide +kernel

private def box30129_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram114_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram114_right : Option (Grid 12) := box30129_9_gram114_rightRows.map Grid.ofRows
private theorem box30129_9_gram114_right_eq : splitChild? row30129Orientation.signs box30129_9_gram114_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram114_right := by decide +kernel

private theorem box30129_9_gram115_run : box30129_9_gram114_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram114_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram114_left

private def box30129_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram114_left 0 0 5 8 (-109081245175505) false).map Grid.toRows)
private def box30129_9_gram115_left : Option (Grid 12) := box30129_9_gram115_leftRows.map Grid.ofRows
private theorem box30129_9_gram115_left_eq : splitChild? row30129Orientation.signs box30129_9_gram114_left 0 0 5 8 (-109081245175505) false = box30129_9_gram115_left := by decide +kernel

private def box30129_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram114_left 0 0 5 8 (-109081245175505) true).map Grid.toRows)
private def box30129_9_gram115_right : Option (Grid 12) := box30129_9_gram115_rightRows.map Grid.ofRows
private theorem box30129_9_gram115_right_eq : splitChild? row30129Orientation.signs box30129_9_gram114_left 0 0 5 8 (-109081245175505) true = box30129_9_gram115_right := by decide +kernel

private def box30129_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram115_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram116_run0 : Option (Grid 12) := box30129_9_gram116_run0Rows.map Grid.ofRows
private theorem box30129_9_gram116_run0_eq : (box30129_9_gram115_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram116_run0 := by decide +kernel

private theorem box30129_9_gram116_run : box30129_9_gram115_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram116_run0 :=
  box30129_9_gram116_run0_eq

def box30129_9_gram116 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram116_checked : box30129_9_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram115_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram116_run (by decide +kernel)

private def box30129_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram115_right.bind (run row30129Orientation.signs 32 0x42b8b26586b26582b26586b26582b594b29486b2425164b854b842b8b265b594b294658286b2425121ba54b8b594b294425121ba54b8ba85b594b294b194915454b8b59454b842b8b2a572a5a2859185))).map Grid.toRows)
private def box30129_9_gram117_run0 : Option (Grid 12) := box30129_9_gram117_run0Rows.map Grid.ofRows
private theorem box30129_9_gram117_run0_eq : (box30129_9_gram115_right.bind (run row30129Orientation.signs 32 0x42b8b26586b26582b26586b26582b594b29486b2425164b854b842b8b265b594b294658286b2425121ba54b8b594b294425121ba54b8ba85b594b294b194915454b8b59454b842b8b2a572a5a2859185)) = box30129_9_gram117_run0 := by decide +kernel

private def box30129_9_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram117_run0.bind (run row30129Orientation.signs 8 0x42b8b26586b26582b26586b26582b594))).map Grid.toRows)
private def box30129_9_gram117_run32 : Option (Grid 12) := box30129_9_gram117_run32Rows.map Grid.ofRows
private theorem box30129_9_gram117_run32_eq : (box30129_9_gram117_run0.bind (run row30129Orientation.signs 8 0x42b8b26586b26582b26586b26582b594)) = box30129_9_gram117_run32 := by decide +kernel

private theorem box30129_9_gram117_run : box30129_9_gram115_right.bind (run row30129Orientation.signs 40 0x42b8b26586b26582b26586b26582b594b29486b2425164b854b842b8b265b594b294658286b2425121ba54b8b594b294425121ba54b8ba85b594b294b194915454b8b59454b842b8b2a572a5a2859185) = box30129_9_gram117_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x42b8b26586b26582b26586b26582b594b29486b2425164b854b842b8b265b594b294658286b2425121ba54b8b594b294425121ba54b8ba85b594b294b194915454b8b59454b842b8b2a572a5a2859185 box30129_9_gram117_run0_eq (box30129_9_gram117_run32_eq)

private def box30129_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram117_run32 0 0 4 5 (135717081132308) false).map Grid.toRows)
private def box30129_9_gram117_left : Option (Grid 12) := box30129_9_gram117_leftRows.map Grid.ofRows
private theorem box30129_9_gram117_left_eq : splitChild? row30129Orientation.signs box30129_9_gram117_run32 0 0 4 5 (135717081132308) false = box30129_9_gram117_left := by decide +kernel

private def box30129_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram117_run32 0 0 4 5 (135717081132308) true).map Grid.toRows)
private def box30129_9_gram117_right : Option (Grid 12) := box30129_9_gram117_rightRows.map Grid.ofRows
private theorem box30129_9_gram117_right_eq : splitChild? row30129Orientation.signs box30129_9_gram117_run32 0 0 4 5 (135717081132308) true = box30129_9_gram117_right := by decide +kernel

private def box30129_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram117_left.bind (run row30129Orientation.signs 32 0x6541612061b8619864b56054607386b265827642614270425042405142b821b8729896b586b564b581b5b26572a4b594b194b284985491546582a45250424251))).map Grid.toRows)
private def box30129_9_gram118_run0 : Option (Grid 12) := box30129_9_gram118_run0Rows.map Grid.ofRows
private theorem box30129_9_gram118_run0_eq : (box30129_9_gram117_left.bind (run row30129Orientation.signs 32 0x6541612061b8619864b56054607386b265827642614270425042405142b821b8729896b586b564b581b5b26572a4b594b194b284985491546582a45250424251)) = box30129_9_gram118_run0 := by decide +kernel

private theorem box30129_9_gram118_run : box30129_9_gram117_left.bind (run row30129Orientation.signs 32 0x6541612061b8619864b56054607386b265827642614270425042405142b821b8729896b586b564b581b5b26572a4b594b194b284985491546582a45250424251) = box30129_9_gram118_run0 :=
  box30129_9_gram118_run0_eq

def box30129_9_gram118 : Tree 12 := .close 32 0x6541612061b8619864b56054607386b265827642614270425042405142b821b8729896b586b564b581b5b26572a4b594b194b284985491546582a45250424251
private theorem box30129_9_gram118_checked : box30129_9_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram118_run (by decide +kernel)

private def box30129_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram117_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram119_run0 : Option (Grid 12) := box30129_9_gram119_run0Rows.map Grid.ofRows
private theorem box30129_9_gram119_run0_eq : (box30129_9_gram117_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram119_run0 := by decide +kernel

private theorem box30129_9_gram119_run : box30129_9_gram117_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram119_run0 :=
  box30129_9_gram119_run0_eq

def box30129_9_gram119 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram119_checked : box30129_9_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram117_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram119_run (by decide +kernel)

def box30129_9_gram117 : Tree 12 := .split 40 0x42b8b26586b26582b26586b26582b594b29486b2425164b854b842b8b265b594b294658286b2425121ba54b8b594b294425121ba54b8ba85b594b294b194915454b8b59454b842b8b2a572a5a2859185 4 5 (135717081132308) box30129_9_gram118 box30129_9_gram119
private theorem box30129_9_gram117_checked : box30129_9_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram117_run box30129_9_gram117_left_eq box30129_9_gram117_right_eq box30129_9_gram118_checked box30129_9_gram119_checked

def box30129_9_gram115 : Tree 12 := .split 0 0x0 5 8 (-109081245175505) box30129_9_gram116 box30129_9_gram117
private theorem box30129_9_gram115_checked : box30129_9_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram115_run box30129_9_gram115_left_eq box30129_9_gram115_right_eq box30129_9_gram116_checked box30129_9_gram117_checked

private def box30129_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram114_right.bind (run row30129Orientation.signs 32 0x4251542142b821b882b581b5b285b194b2849154b1a2ba82b58254828542425142b8a2b582b5b2a5a2852194b284825454828542425142b82198b2a5a285b284))).map Grid.toRows)
private def box30129_9_gram120_run0 : Option (Grid 12) := box30129_9_gram120_run0Rows.map Grid.ofRows
private theorem box30129_9_gram120_run0_eq : (box30129_9_gram114_right.bind (run row30129Orientation.signs 32 0x4251542142b821b882b581b5b285b194b2849154b1a2ba82b58254828542425142b8a2b582b5b2a5a2852194b284825454828542425142b82198b2a5a285b284)) = box30129_9_gram120_run0 := by decide +kernel

private theorem box30129_9_gram120_run : box30129_9_gram114_right.bind (run row30129Orientation.signs 32 0x4251542142b821b882b581b5b285b194b2849154b1a2ba82b58254828542425142b8a2b582b5b2a5a2852194b284825454828542425142b82198b2a5a285b284) = box30129_9_gram120_run0 :=
  box30129_9_gram120_run0_eq

def box30129_9_gram120 : Tree 12 := .close 32 0x4251542142b821b882b581b5b285b194b2849154b1a2ba82b58254828542425142b8a2b582b5b2a5a2852194b284825454828542425142b82198b2a5a285b284
private theorem box30129_9_gram120_checked : box30129_9_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram120_run (by decide +kernel)

def box30129_9_gram114 : Tree 12 := .split 12 0x4251219881b5b194915454b89185859498b486b5b4854285 2 8 (-99162175445332) box30129_9_gram115 box30129_9_gram120
private theorem box30129_9_gram114_checked : box30129_9_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram113_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram114_run box30129_9_gram114_left_eq box30129_9_gram114_right_eq box30129_9_gram115_checked box30129_9_gram120_checked

private theorem box30129_9_gram121_run : box30129_9_gram113_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram113_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram113_right

private def box30129_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram113_right 0 0 4 5 (161714204899518) false).map Grid.toRows)
private def box30129_9_gram121_left : Option (Grid 12) := box30129_9_gram121_leftRows.map Grid.ofRows
private theorem box30129_9_gram121_left_eq : splitChild? row30129Orientation.signs box30129_9_gram113_right 0 0 4 5 (161714204899518) false = box30129_9_gram121_left := by decide +kernel

private def box30129_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram113_right 0 0 4 5 (161714204899518) true).map Grid.toRows)
private def box30129_9_gram121_right : Option (Grid 12) := box30129_9_gram121_rightRows.map Grid.ofRows
private theorem box30129_9_gram121_right_eq : splitChild? row30129Orientation.signs box30129_9_gram113_right 0 0 4 5 (161714204899518) true = box30129_9_gram121_right := by decide +kernel

private def box30129_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram121_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_9_gram122_run0 : Option (Grid 12) := box30129_9_gram122_run0Rows.map Grid.ofRows
private theorem box30129_9_gram122_run0_eq : (box30129_9_gram121_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_9_gram122_run0 := by decide +kernel

private theorem box30129_9_gram122_run : box30129_9_gram121_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_9_gram122_run0 :=
  box30129_9_gram122_run0_eq

private def box30129_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram122_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram122_left : Option (Grid 12) := box30129_9_gram122_leftRows.map Grid.ofRows
private theorem box30129_9_gram122_left_eq : splitChild? row30129Orientation.signs box30129_9_gram122_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram122_left := by decide +kernel

private def box30129_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram122_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram122_right : Option (Grid 12) := box30129_9_gram122_rightRows.map Grid.ofRows
private theorem box30129_9_gram122_right_eq : splitChild? row30129Orientation.signs box30129_9_gram122_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram122_right := by decide +kernel

private def box30129_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram122_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_9_gram123_run0 : Option (Grid 12) := box30129_9_gram123_run0Rows.map Grid.ofRows
private theorem box30129_9_gram123_run0_eq : (box30129_9_gram122_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652)) = box30129_9_gram123_run0 := by decide +kernel

private theorem box30129_9_gram123_run : box30129_9_gram122_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652) = box30129_9_gram123_run0 :=
  box30129_9_gram123_run0_eq

private def box30129_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram123_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram123_left : Option (Grid 12) := box30129_9_gram123_leftRows.map Grid.ofRows
private theorem box30129_9_gram123_left_eq : splitChild? row30129Orientation.signs box30129_9_gram123_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram123_left := by decide +kernel

private def box30129_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram123_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram123_right : Option (Grid 12) := box30129_9_gram123_rightRows.map Grid.ofRows
private theorem box30129_9_gram123_right_eq : splitChild? row30129Orientation.signs box30129_9_gram123_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram123_right := by decide +kernel

private def box30129_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram123_left.bind (run row30129Orientation.signs 18 0x64b8b2942194425142b886b5b2652194658242b886b5b265658286b5b485b285a2856582))).map Grid.toRows)
private def box30129_9_gram124_run0 : Option (Grid 12) := box30129_9_gram124_run0Rows.map Grid.ofRows
private theorem box30129_9_gram124_run0_eq : (box30129_9_gram123_left.bind (run row30129Orientation.signs 18 0x64b8b2942194425142b886b5b2652194658242b886b5b265658286b5b485b285a2856582)) = box30129_9_gram124_run0 := by decide +kernel

private theorem box30129_9_gram124_run : box30129_9_gram123_left.bind (run row30129Orientation.signs 18 0x64b8b2942194425142b886b5b2652194658242b886b5b265658286b5b485b285a2856582) = box30129_9_gram124_run0 :=
  box30129_9_gram124_run0_eq

private def box30129_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram124_run0 0 0 4 5 (139357653408281) false).map Grid.toRows)
private def box30129_9_gram124_left : Option (Grid 12) := box30129_9_gram124_leftRows.map Grid.ofRows
private theorem box30129_9_gram124_left_eq : splitChild? row30129Orientation.signs box30129_9_gram124_run0 0 0 4 5 (139357653408281) false = box30129_9_gram124_left := by decide +kernel

private def box30129_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram124_run0 0 0 4 5 (139357653408281) true).map Grid.toRows)
private def box30129_9_gram124_right : Option (Grid 12) := box30129_9_gram124_rightRows.map Grid.ofRows
private theorem box30129_9_gram124_right_eq : splitChild? row30129Orientation.signs box30129_9_gram124_run0 0 0 4 5 (139357653408281) true = box30129_9_gram124_right := by decide +kernel

private def box30129_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram124_left.bind (run row30129Orientation.signs 23 0x64516541612064b886b564b560b52154b054b482b562b06240626452b05260525042405142b864b5b28450424251))).map Grid.toRows)
private def box30129_9_gram125_run0 : Option (Grid 12) := box30129_9_gram125_run0Rows.map Grid.ofRows
private theorem box30129_9_gram125_run0_eq : (box30129_9_gram124_left.bind (run row30129Orientation.signs 23 0x64516541612064b886b564b560b52154b054b482b562b06240626452b05260525042405142b864b5b28450424251)) = box30129_9_gram125_run0 := by decide +kernel

private theorem box30129_9_gram125_run : box30129_9_gram124_left.bind (run row30129Orientation.signs 23 0x64516541612064b886b564b560b52154b054b482b562b06240626452b05260525042405142b864b5b28450424251) = box30129_9_gram125_run0 :=
  box30129_9_gram125_run0_eq

def box30129_9_gram125 : Tree 12 := .close 23 0x64516541612064b886b564b560b52154b054b482b562b06240626452b05260525042405142b864b5b28450424251
private theorem box30129_9_gram125_checked : box30129_9_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram125_run (by decide +kernel)

private def box30129_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram124_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054a452504242514051648575a4215450424251))).map Grid.toRows)
private def box30129_9_gram126_run0 : Option (Grid 12) := box30129_9_gram126_run0Rows.map Grid.ofRows
private theorem box30129_9_gram126_run0_eq : (box30129_9_gram124_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054a452504242514051648575a4215450424251)) = box30129_9_gram126_run0 := by decide +kernel

private theorem box30129_9_gram126_run : box30129_9_gram124_right.bind (run row30129Orientation.signs 19 0x607376427042604264514051612072a5a2546054a452504242514051648575a4215450424251) = box30129_9_gram126_run0 :=
  box30129_9_gram126_run0_eq

def box30129_9_gram126 : Tree 12 := .close 19 0x607376427042604264514051612072a5a2546054a452504242514051648575a4215450424251
private theorem box30129_9_gram126_checked : box30129_9_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram124_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram126_run (by decide +kernel)

def box30129_9_gram124 : Tree 12 := .split 18 0x64b8b2942194425142b886b5b2652194658242b886b5b265658286b5b485b285a2856582 4 5 (139357653408281) box30129_9_gram125 box30129_9_gram126
private theorem box30129_9_gram124_checked : box30129_9_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram124_run box30129_9_gram124_left_eq box30129_9_gram124_right_eq box30129_9_gram125_checked box30129_9_gram126_checked

private def box30129_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram123_right.bind (run row30129Orientation.signs 32 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b842b8b586b28686b5b4856085219465828562806286528052425121ba42b8b586b28686b5ba85b485a285658285628652b15286b5b2656582865286b565828652))).map Grid.toRows)
private def box30129_9_gram127_run0 : Option (Grid 12) := box30129_9_gram127_run0Rows.map Grid.ofRows
private theorem box30129_9_gram127_run0_eq : (box30129_9_gram123_right.bind (run row30129Orientation.signs 32 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b842b8b586b28686b5b4856085219465828562806286528052425121ba42b8b586b28686b5ba85b485a285658285628652b15286b5b2656582865286b565828652)) = box30129_9_gram127_run0 := by decide +kernel

private def box30129_9_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram127_run0.bind (run row30129Orientation.signs 20 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b8))).map Grid.toRows)
private def box30129_9_gram127_run32 : Option (Grid 12) := box30129_9_gram127_run32Rows.map Grid.ofRows
private theorem box30129_9_gram127_run32_eq : (box30129_9_gram127_run0.bind (run row30129Orientation.signs 20 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b8)) = box30129_9_gram127_run32 := by decide +kernel

private theorem box30129_9_gram127_run : box30129_9_gram123_right.bind (run row30129Orientation.signs 52 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b842b8b586b28686b5b4856085219465828562806286528052425121ba42b8b586b28686b5ba85b485a285658285628652b15286b5b2656582865286b565828652) = box30129_9_gram127_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b842b8b586b28686b5b4856085219465828562806286528052425121ba42b8b586b28686b5ba85b485a285658285628652b15286b5b2656582865286b565828652 box30129_9_gram127_run0_eq (box30129_9_gram127_run32_eq)

def box30129_9_gram127 : Tree 12 := .close 52 0x5041508280624062645260524052504164b842b8b28686b5b48565828562406286526452425164b842b8b586b28686b5b4856085219465828562806286528052425121ba42b8b586b28686b5ba85b485a285658285628652b15286b5b2656582865286b565828652
private theorem box30129_9_gram127_checked : box30129_9_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram123_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram127_run (by decide +kernel)

def box30129_9_gram123 : Tree 12 := .split 7 0x86b5658286b5658286b565828652 5 8 (-53761727039341) box30129_9_gram124 box30129_9_gram127
private theorem box30129_9_gram123_checked : box30129_9_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram122_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram123_run box30129_9_gram123_left_eq box30129_9_gram123_right_eq box30129_9_gram124_checked box30129_9_gram127_checked

private theorem box30129_9_gram128_run : box30129_9_gram122_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram122_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram122_right

private def box30129_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram122_right 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram128_left : Option (Grid 12) := box30129_9_gram128_leftRows.map Grid.ofRows
private theorem box30129_9_gram128_left_eq : splitChild? row30129Orientation.signs box30129_9_gram122_right 0 0 5 8 (-53761727039341) false = box30129_9_gram128_left := by decide +kernel

private def box30129_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram122_right 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram128_right : Option (Grid 12) := box30129_9_gram128_rightRows.map Grid.ofRows
private theorem box30129_9_gram128_right_eq : splitChild? row30129Orientation.signs box30129_9_gram122_right 0 0 5 8 (-53761727039341) true = box30129_9_gram128_right := by decide +kernel

private def box30129_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram128_left.bind (run row30129Orientation.signs 32 0xb842425142b8b498b26598b4b28421546582b5629842425142b8b498b265b284215486b2b5629842425142b8b2652194b2846582425142b886b22194b284425142b8b2942194425121ba42b8ba85b485b285a285b1859852))).map Grid.toRows)
private def box30129_9_gram129_run0 : Option (Grid 12) := box30129_9_gram129_run0Rows.map Grid.ofRows
private theorem box30129_9_gram129_run0_eq : (box30129_9_gram128_left.bind (run row30129Orientation.signs 32 0xb842425142b8b498b26598b4b28421546582b5629842425142b8b498b265b284215486b2b5629842425142b8b2652194b2846582425142b886b22194b284425142b8b2942194425121ba42b8ba85b485b285a285b1859852)) = box30129_9_gram129_run0 := by decide +kernel

private def box30129_9_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram129_run0.bind (run row30129Orientation.signs 12 0xb842425142b8b498b26598b4b28421546582b56298424251))).map Grid.toRows)
private def box30129_9_gram129_run32 : Option (Grid 12) := box30129_9_gram129_run32Rows.map Grid.ofRows
private theorem box30129_9_gram129_run32_eq : (box30129_9_gram129_run0.bind (run row30129Orientation.signs 12 0xb842425142b8b498b26598b4b28421546582b56298424251)) = box30129_9_gram129_run32 := by decide +kernel

private theorem box30129_9_gram129_run : box30129_9_gram128_left.bind (run row30129Orientation.signs 44 0xb842425142b8b498b26598b4b28421546582b5629842425142b8b498b265b284215486b2b5629842425142b8b2652194b2846582425142b886b22194b284425142b8b2942194425121ba42b8ba85b485b285a285b1859852) = box30129_9_gram129_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0xb842425142b8b498b26598b4b28421546582b5629842425142b8b498b265b284215486b2b5629842425142b8b2652194b2846582425142b886b22194b284425142b8b2942194425121ba42b8ba85b485b285a285b1859852 box30129_9_gram129_run0_eq (box30129_9_gram129_run32_eq)

def box30129_9_gram129 : Tree 12 := .close 44 0xb842425142b8b498b26598b4b28421546582b5629842425142b8b498b265b284215486b2b5629842425142b8b2652194b2846582425142b886b22194b284425142b8b2942194425121ba42b8ba85b485b285a285b1859852
private theorem box30129_9_gram129_checked : box30129_9_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram128_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram129_run (by decide +kernel)

private def box30129_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram128_right.bind (run row30129Orientation.signs 14 0x42b886b5b265658286b5658286b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_9_gram130_run0 : Option (Grid 12) := box30129_9_gram130_run0Rows.map Grid.ofRows
private theorem box30129_9_gram130_run0_eq : (box30129_9_gram128_right.bind (run row30129Orientation.signs 14 0x42b886b5b265658286b5658286b5658286b5658286b5b28565828652)) = box30129_9_gram130_run0 := by decide +kernel

private theorem box30129_9_gram130_run : box30129_9_gram128_right.bind (run row30129Orientation.signs 14 0x42b886b5b265658286b5658286b5658286b5658286b5b28565828652) = box30129_9_gram130_run0 :=
  box30129_9_gram130_run0_eq

private def box30129_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram130_run0 0 0 4 5 (139357653408281) false).map Grid.toRows)
private def box30129_9_gram130_left : Option (Grid 12) := box30129_9_gram130_leftRows.map Grid.ofRows
private theorem box30129_9_gram130_left_eq : splitChild? row30129Orientation.signs box30129_9_gram130_run0 0 0 4 5 (139357653408281) false = box30129_9_gram130_left := by decide +kernel

private def box30129_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram130_run0 0 0 4 5 (139357653408281) true).map Grid.toRows)
private def box30129_9_gram130_right : Option (Grid 12) := box30129_9_gram130_rightRows.map Grid.ofRows
private theorem box30129_9_gram130_right_eq : splitChild? row30129Orientation.signs box30129_9_gram130_run0 0 0 4 5 (139357653408281) true = box30129_9_gram130_right := by decide +kernel

private def box30129_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram130_left.bind (run row30129Orientation.signs 11 0x514242b8b4982194b284925498424251219491544251))).map Grid.toRows)
private def box30129_9_gram131_run0 : Option (Grid 12) := box30129_9_gram131_run0Rows.map Grid.ofRows
private theorem box30129_9_gram131_run0_eq : (box30129_9_gram130_left.bind (run row30129Orientation.signs 11 0x514242b8b4982194b284925498424251219491544251)) = box30129_9_gram131_run0 := by decide +kernel

private theorem box30129_9_gram131_run : box30129_9_gram130_left.bind (run row30129Orientation.signs 11 0x514242b8b4982194b284925498424251219491544251) = box30129_9_gram131_run0 :=
  box30129_9_gram131_run0_eq

def box30129_9_gram131 : Tree 12 := .close 11 0x514242b8b4982194b284925498424251219491544251
private theorem box30129_9_gram131_checked : box30129_9_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram131_run (by decide +kernel)

private def box30129_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram130_right.bind (run row30129Orientation.signs 21 0xb65161b5b165b594b1946184b4826482645281526152425164b842b8b485218581a421949154a4514251))).map Grid.toRows)
private def box30129_9_gram132_run0 : Option (Grid 12) := box30129_9_gram132_run0Rows.map Grid.ofRows
private theorem box30129_9_gram132_run0_eq : (box30129_9_gram130_right.bind (run row30129Orientation.signs 21 0xb65161b5b165b594b1946184b4826482645281526152425164b842b8b485218581a421949154a4514251)) = box30129_9_gram132_run0 := by decide +kernel

private theorem box30129_9_gram132_run : box30129_9_gram130_right.bind (run row30129Orientation.signs 21 0xb65161b5b165b594b1946184b4826482645281526152425164b842b8b485218581a421949154a4514251) = box30129_9_gram132_run0 :=
  box30129_9_gram132_run0_eq

def box30129_9_gram132 : Tree 12 := .close 21 0xb65161b5b165b594b1946184b4826482645281526152425164b842b8b485218581a421949154a4514251
private theorem box30129_9_gram132_checked : box30129_9_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram130_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram132_run (by decide +kernel)

def box30129_9_gram130 : Tree 12 := .split 14 0x42b886b5b265658286b5658286b5658286b5658286b5b28565828652 4 5 (139357653408281) box30129_9_gram131 box30129_9_gram132
private theorem box30129_9_gram130_checked : box30129_9_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram130_run box30129_9_gram130_left_eq box30129_9_gram130_right_eq box30129_9_gram131_checked box30129_9_gram132_checked

def box30129_9_gram128 : Tree 12 := .split 0 0x0 5 8 (-53761727039341) box30129_9_gram129 box30129_9_gram130
private theorem box30129_9_gram128_checked : box30129_9_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram122_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram128_run box30129_9_gram128_left_eq box30129_9_gram128_right_eq box30129_9_gram129_checked box30129_9_gram130_checked

def box30129_9_gram122 : Tree 12 := .split 2 0xb1949154 2 8 (-99162175445332) box30129_9_gram123 box30129_9_gram128
private theorem box30129_9_gram122_checked : box30129_9_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram121_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram122_run box30129_9_gram122_left_eq box30129_9_gram122_right_eq box30129_9_gram123_checked box30129_9_gram128_checked

private def box30129_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram121_right.bind (run row30129Orientation.signs 12 0x50414051504121504051504140515041b48581a4a4514051))).map Grid.toRows)
private def box30129_9_gram133_run0 : Option (Grid 12) := box30129_9_gram133_run0Rows.map Grid.ofRows
private theorem box30129_9_gram133_run0_eq : (box30129_9_gram121_right.bind (run row30129Orientation.signs 12 0x50414051504121504051504140515041b48581a4a4514051)) = box30129_9_gram133_run0 := by decide +kernel

private theorem box30129_9_gram133_run : box30129_9_gram121_right.bind (run row30129Orientation.signs 12 0x50414051504121504051504140515041b48581a4a4514051) = box30129_9_gram133_run0 :=
  box30129_9_gram133_run0_eq

private def box30129_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram133_run0 0 0 2 8 (-99162175445332) false).map Grid.toRows)
private def box30129_9_gram133_left : Option (Grid 12) := box30129_9_gram133_leftRows.map Grid.ofRows
private theorem box30129_9_gram133_left_eq : splitChild? row30129Orientation.signs box30129_9_gram133_run0 0 0 2 8 (-99162175445332) false = box30129_9_gram133_left := by decide +kernel

private def box30129_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram133_run0 0 0 2 8 (-99162175445332) true).map Grid.toRows)
private def box30129_9_gram133_right : Option (Grid 12) := box30129_9_gram133_rightRows.map Grid.ofRows
private theorem box30129_9_gram133_right_eq : splitChild? row30129Orientation.signs box30129_9_gram133_run0 0 0 2 8 (-99162175445332) true = box30129_9_gram133_right := by decide +kernel

private def box30129_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram133_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_9_gram134_run0 : Option (Grid 12) := box30129_9_gram134_run0Rows.map Grid.ofRows
private theorem box30129_9_gram134_run0_eq : (box30129_9_gram133_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b5658286b565828652)) = box30129_9_gram134_run0 := by decide +kernel

private theorem box30129_9_gram134_run : box30129_9_gram133_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b5658286b565828652) = box30129_9_gram134_run0 :=
  box30129_9_gram134_run0_eq

private def box30129_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram134_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram134_left : Option (Grid 12) := box30129_9_gram134_leftRows.map Grid.ofRows
private theorem box30129_9_gram134_left_eq : splitChild? row30129Orientation.signs box30129_9_gram134_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram134_left := by decide +kernel

private def box30129_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram134_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram134_right : Option (Grid 12) := box30129_9_gram134_rightRows.map Grid.ofRows
private theorem box30129_9_gram134_right_eq : splitChild? row30129Orientation.signs box30129_9_gram134_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram134_right := by decide +kernel

private def box30129_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram134_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram135_run0 : Option (Grid 12) := box30129_9_gram135_run0Rows.map Grid.ofRows
private theorem box30129_9_gram135_run0_eq : (box30129_9_gram134_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram135_run0 := by decide +kernel

private theorem box30129_9_gram135_run : box30129_9_gram134_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram135_run0 :=
  box30129_9_gram135_run0_eq

def box30129_9_gram135 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram135_checked : box30129_9_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram135_run (by decide +kernel)

private def box30129_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram134_right.bind (run row30129Orientation.signs 32 0x6420421064b842b8b28660b5b084b0624062865280524051504164b842b840b8b5865486b28686b5b4856485b2856085658250828562b0628062865264b8b28686b5b0856085b08465828062865286b5b28560856582806286528052))).map Grid.toRows)
private def box30129_9_gram136_run0 : Option (Grid 12) := box30129_9_gram136_run0Rows.map Grid.ofRows
private theorem box30129_9_gram136_run0_eq : (box30129_9_gram134_right.bind (run row30129Orientation.signs 32 0x6420421064b842b8b28660b5b084b0624062865280524051504164b842b840b8b5865486b28686b5b4856485b2856085658250828562b0628062865264b8b28686b5b0856085b08465828062865286b5b28560856582806286528052)) = box30129_9_gram136_run0 := by decide +kernel

private def box30129_9_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram136_run0.bind (run row30129Orientation.signs 14 0x6420421064b842b8b28660b5b084b0624062865280524051504164b8))).map Grid.toRows)
private def box30129_9_gram136_run32 : Option (Grid 12) := box30129_9_gram136_run32Rows.map Grid.ofRows
private theorem box30129_9_gram136_run32_eq : (box30129_9_gram136_run0.bind (run row30129Orientation.signs 14 0x6420421064b842b8b28660b5b084b0624062865280524051504164b8)) = box30129_9_gram136_run32 := by decide +kernel

private theorem box30129_9_gram136_run : box30129_9_gram134_right.bind (run row30129Orientation.signs 46 0x6420421064b842b8b28660b5b084b0624062865280524051504164b842b840b8b5865486b28686b5b4856485b2856085658250828562b0628062865264b8b28686b5b0856085b08465828062865286b5b28560856582806286528052) = box30129_9_gram136_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x6420421064b842b8b28660b5b084b0624062865280524051504164b842b840b8b5865486b28686b5b4856485b2856085658250828562b0628062865264b8b28686b5b0856085b08465828062865286b5b28560856582806286528052 box30129_9_gram136_run0_eq (box30129_9_gram136_run32_eq)

def box30129_9_gram136 : Tree 12 := .close 46 0x6420421064b842b8b28660b5b084b0624062865280524051504164b842b840b8b5865486b28686b5b4856485b2856085658250828562b0628062865264b8b28686b5b0856085b08465828062865286b5b28560856582806286528052
private theorem box30129_9_gram136_checked : box30129_9_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram134_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram136_run (by decide +kernel)

def box30129_9_gram134 : Tree 12 := .split 13 0x86b5658286b5658286b5658286b5658286b5658286b565828652 5 8 (-53761727039341) box30129_9_gram135 box30129_9_gram136
private theorem box30129_9_gram134_checked : box30129_9_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram133_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram134_run box30129_9_gram134_left_eq box30129_9_gram134_right_eq box30129_9_gram135_checked box30129_9_gram136_checked

private theorem box30129_9_gram137_run : box30129_9_gram133_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram133_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram133_right

private def box30129_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram133_right 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram137_left : Option (Grid 12) := box30129_9_gram137_leftRows.map Grid.ofRows
private theorem box30129_9_gram137_left_eq : splitChild? row30129Orientation.signs box30129_9_gram133_right 0 0 5 8 (-53761727039341) false = box30129_9_gram137_left := by decide +kernel

private def box30129_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram133_right 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram137_right : Option (Grid 12) := box30129_9_gram137_rightRows.map Grid.ofRows
private theorem box30129_9_gram137_right_eq : splitChild? row30129Orientation.signs box30129_9_gram133_right 0 0 5 8 (-53761727039341) true = box30129_9_gram137_right := by decide +kernel

private def box30129_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram137_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram138_run0 : Option (Grid 12) := box30129_9_gram138_run0Rows.map Grid.ofRows
private theorem box30129_9_gram138_run0_eq : (box30129_9_gram137_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram138_run0 := by decide +kernel

private theorem box30129_9_gram138_run : box30129_9_gram137_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram138_run0 :=
  box30129_9_gram138_run0_eq

def box30129_9_gram138 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram138_checked : box30129_9_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram138_run (by decide +kernel)

private def box30129_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram137_right.bind (run row30129Orientation.signs 17 0xb265658264b842b886b5658286b5b265658286b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_9_gram139_run0 : Option (Grid 12) := box30129_9_gram139_run0Rows.map Grid.ofRows
private theorem box30129_9_gram139_run0_eq : (box30129_9_gram137_right.bind (run row30129Orientation.signs 17 0xb265658264b842b886b5658286b5b265658286b5658286b5658286b5b28565828652)) = box30129_9_gram139_run0 := by decide +kernel

private theorem box30129_9_gram139_run : box30129_9_gram137_right.bind (run row30129Orientation.signs 17 0xb265658264b842b886b5658286b5b265658286b5658286b5658286b5b28565828652) = box30129_9_gram139_run0 :=
  box30129_9_gram139_run0_eq

private def box30129_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram139_run0 0 0 4 5 (184070756390755) false).map Grid.toRows)
private def box30129_9_gram139_left : Option (Grid 12) := box30129_9_gram139_leftRows.map Grid.ofRows
private theorem box30129_9_gram139_left_eq : splitChild? row30129Orientation.signs box30129_9_gram139_run0 0 0 4 5 (184070756390755) false = box30129_9_gram139_left := by decide +kernel

private def box30129_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram139_run0 0 0 4 5 (184070756390755) true).map Grid.toRows)
private def box30129_9_gram139_right : Option (Grid 12) := box30129_9_gram139_rightRows.map Grid.ofRows
private theorem box30129_9_gram139_right_eq : splitChild? row30129Orientation.signs box30129_9_gram139_run0 0 0 4 5 (184070756390755) true = box30129_9_gram139_right := by decide +kernel

private def box30129_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram139_left.bind (run row30129Orientation.signs 32 0xb651612061b56085b16561548052504250b1645142b86198b185b284b184b084b482b0628062645281526152805260525042425140515041218521949854915442514051))).map Grid.toRows)
private def box30129_9_gram140_run0 : Option (Grid 12) := box30129_9_gram140_run0Rows.map Grid.ofRows
private theorem box30129_9_gram140_run0_eq : (box30129_9_gram139_left.bind (run row30129Orientation.signs 32 0xb651612061b56085b16561548052504250b1645142b86198b185b284b184b084b482b0628062645281526152805260525042425140515041218521949854915442514051)) = box30129_9_gram140_run0 := by decide +kernel

private def box30129_9_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram140_run0.bind (run row30129Orientation.signs 2 0xb6516120))).map Grid.toRows)
private def box30129_9_gram140_run32 : Option (Grid 12) := box30129_9_gram140_run32Rows.map Grid.ofRows
private theorem box30129_9_gram140_run32_eq : (box30129_9_gram140_run0.bind (run row30129Orientation.signs 2 0xb6516120)) = box30129_9_gram140_run32 := by decide +kernel

private theorem box30129_9_gram140_run : box30129_9_gram139_left.bind (run row30129Orientation.signs 34 0xb651612061b56085b16561548052504250b1645142b86198b185b284b184b084b482b0628062645281526152805260525042425140515041218521949854915442514051) = box30129_9_gram140_run32 :=
  run_from_eq row30129Orientation.signs 32 2 0xb651612061b56085b16561548052504250b1645142b86198b185b284b184b084b482b0628062645281526152805260525042425140515041218521949854915442514051 box30129_9_gram140_run0_eq (box30129_9_gram140_run32_eq)

def box30129_9_gram140 : Tree 12 := .close 34 0xb651612061b56085b16561548052504250b1645142b86198b185b284b184b084b482b0628062645281526152805260525042425140515041218521949854915442514051
private theorem box30129_9_gram140_checked : box30129_9_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram139_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram140_run (by decide +kernel)

private def box30129_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram139_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram141_run0 : Option (Grid 12) := box30129_9_gram141_run0Rows.map Grid.ofRows
private theorem box30129_9_gram141_run0_eq : (box30129_9_gram139_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram141_run0 := by decide +kernel

private theorem box30129_9_gram141_run : box30129_9_gram139_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram141_run0 :=
  box30129_9_gram141_run0_eq

def box30129_9_gram141 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram141_checked : box30129_9_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram141_run (by decide +kernel)

def box30129_9_gram139 : Tree 12 := .split 17 0xb265658264b842b886b5658286b5b265658286b5658286b5658286b5b28565828652 4 5 (184070756390755) box30129_9_gram140 box30129_9_gram141
private theorem box30129_9_gram139_checked : box30129_9_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram139_run box30129_9_gram139_left_eq box30129_9_gram139_right_eq box30129_9_gram140_checked box30129_9_gram141_checked

def box30129_9_gram137 : Tree 12 := .split 0 0x0 5 8 (-53761727039341) box30129_9_gram138 box30129_9_gram139
private theorem box30129_9_gram137_checked : box30129_9_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram137_run box30129_9_gram137_left_eq box30129_9_gram137_right_eq box30129_9_gram138_checked box30129_9_gram139_checked

def box30129_9_gram133 : Tree 12 := .split 12 0x50414051504121504051504140515041b48581a4a4514051 2 8 (-99162175445332) box30129_9_gram134 box30129_9_gram137
private theorem box30129_9_gram133_checked : box30129_9_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram133_run box30129_9_gram133_left_eq box30129_9_gram133_right_eq box30129_9_gram134_checked box30129_9_gram137_checked

def box30129_9_gram121 : Tree 12 := .split 0 0x0 4 5 (161714204899518) box30129_9_gram122 box30129_9_gram133
private theorem box30129_9_gram121_checked : box30129_9_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram121_run box30129_9_gram121_left_eq box30129_9_gram121_right_eq box30129_9_gram122_checked box30129_9_gram133_checked

def box30129_9_gram113 : Tree 12 := .split 0 0x0 5 8 (-84206047216767) box30129_9_gram114 box30129_9_gram121
private theorem box30129_9_gram113_checked : box30129_9_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram113_run box30129_9_gram113_left_eq box30129_9_gram113_right_eq box30129_9_gram114_checked box30129_9_gram121_checked

def box30129_9_gram81 : Tree 12 := .split 2 0xb4855041 2 8 (-135268864366168) box30129_9_gram82 box30129_9_gram113
theorem box30129_9_gram81_checked : box30129_9_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram81_run box30129_9_gram81_left_eq box30129_9_gram81_right_eq box30129_9_gram82_checked box30129_9_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
