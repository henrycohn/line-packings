module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_2_gram16_run0 : Option (Grid 12) := box30129_2_gram16_run0Rows.map Grid.ofRows
private theorem box30129_2_gram16_run0_eq : (box30129_2_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_2_gram16_run0 := by decide +kernel

private theorem box30129_2_gram16_run : box30129_2_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_2_gram16_run0 :=
  box30129_2_gram16_run0_eq

private def box30129_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram16_run0 0 0 2 8 (-166224890194741) false).map Grid.toRows)
private def box30129_2_gram16_left : Option (Grid 12) := box30129_2_gram16_leftRows.map Grid.ofRows
private theorem box30129_2_gram16_left_eq : splitChild? row30129Orientation.signs box30129_2_gram16_run0 0 0 2 8 (-166224890194741) false = box30129_2_gram16_left := by decide +kernel

private def box30129_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram16_run0 0 0 2 8 (-166224890194741) true).map Grid.toRows)
private def box30129_2_gram16_right : Option (Grid 12) := box30129_2_gram16_rightRows.map Grid.ofRows
private theorem box30129_2_gram16_right_eq : splitChild? row30129Orientation.signs box30129_2_gram16_run0 0 0 2 8 (-166224890194741) true = box30129_2_gram16_right := by decide +kernel

private theorem box30129_2_gram17_run : box30129_2_gram16_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram16_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram16_left

private def box30129_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram16_left 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram17_left : Option (Grid 12) := box30129_2_gram17_leftRows.map Grid.ofRows
private theorem box30129_2_gram17_left_eq : splitChild? row30129Orientation.signs box30129_2_gram16_left 0 0 5 8 (-109520149020720) false = box30129_2_gram17_left := by decide +kernel

private def box30129_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram16_left 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram17_right : Option (Grid 12) := box30129_2_gram17_rightRows.map Grid.ofRows
private theorem box30129_2_gram17_right_eq : splitChild? row30129Orientation.signs box30129_2_gram16_left 0 0 5 8 (-109520149020720) true = box30129_2_gram17_right := by decide +kernel

private def box30129_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram17_left.bind (run row30129Orientation.signs 26 0x21baa6b864b8a2b842b8b2a886b5ba85a285b185b2656582865285baa6b586b5ba85658285ba86b5ba85b19465828652b5a8b485))).map Grid.toRows)
private def box30129_2_gram18_run0 : Option (Grid 12) := box30129_2_gram18_run0Rows.map Grid.ofRows
private theorem box30129_2_gram18_run0_eq : (box30129_2_gram17_left.bind (run row30129Orientation.signs 26 0x21baa6b864b8a2b842b8b2a886b5ba85a285b185b2656582865285baa6b586b5ba85658285ba86b5ba85b19465828652b5a8b485)) = box30129_2_gram18_run0 := by decide +kernel

private theorem box30129_2_gram18_run : box30129_2_gram17_left.bind (run row30129Orientation.signs 26 0x21baa6b864b8a2b842b8b2a886b5ba85a285b185b2656582865285baa6b586b5ba85658285ba86b5ba85b19465828652b5a8b485) = box30129_2_gram18_run0 :=
  box30129_2_gram18_run0_eq

private def box30129_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram18_run0 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box30129_2_gram18_left : Option (Grid 12) := box30129_2_gram18_leftRows.map Grid.ofRows
private theorem box30129_2_gram18_left_eq : splitChild? row30129Orientation.signs box30129_2_gram18_run0 0 0 4 5 (89639644920329) false = box30129_2_gram18_left := by decide +kernel

private def box30129_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram18_run0 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box30129_2_gram18_right : Option (Grid 12) := box30129_2_gram18_rightRows.map Grid.ofRows
private theorem box30129_2_gram18_right_eq : splitChild? row30129Orientation.signs box30129_2_gram18_run0 0 0 4 5 (89639644920329) true = box30129_2_gram18_right := by decide +kernel

private def box30129_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram18_left.bind (run row30129Orientation.signs 14 0x21baa1b57264645161bab1a672a5a685759476546582615261424251))).map Grid.toRows)
private def box30129_2_gram19_run0 : Option (Grid 12) := box30129_2_gram19_run0Rows.map Grid.ofRows
private theorem box30129_2_gram19_run0_eq : (box30129_2_gram18_left.bind (run row30129Orientation.signs 14 0x21baa1b57264645161bab1a672a5a685759476546582615261424251)) = box30129_2_gram19_run0 := by decide +kernel

private theorem box30129_2_gram19_run : box30129_2_gram18_left.bind (run row30129Orientation.signs 14 0x21baa1b57264645161bab1a672a5a685759476546582615261424251) = box30129_2_gram19_run0 :=
  box30129_2_gram19_run0_eq

private def box30129_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram19_run0 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram19_left : Option (Grid 12) := box30129_2_gram19_leftRows.map Grid.ofRows
private theorem box30129_2_gram19_left_eq : splitChild? row30129Orientation.signs box30129_2_gram19_run0 0 0 2 8 (-185560540527027) false = box30129_2_gram19_left := by decide +kernel

private def box30129_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram19_run0 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram19_right : Option (Grid 12) := box30129_2_gram19_rightRows.map Grid.ofRows
private theorem box30129_2_gram19_right_eq : splitChild? row30129Orientation.signs box30129_2_gram19_run0 0 0 2 8 (-185560540527027) true = box30129_2_gram19_right := by decide +kernel

private def box30129_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram19_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652))).map Grid.toRows)
private def box30129_2_gram20_run0 : Option (Grid 12) := box30129_2_gram20_run0Rows.map Grid.ofRows
private theorem box30129_2_gram20_run0_eq : (box30129_2_gram19_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652)) = box30129_2_gram20_run0 := by decide +kernel

private theorem box30129_2_gram20_run : box30129_2_gram19_left.bind (run row30129Orientation.signs 6 0x615261baa6b865b865828652) = box30129_2_gram20_run0 :=
  box30129_2_gram20_run0_eq

def box30129_2_gram20 : Tree 12 := .close 6 0x615261baa6b865b865828652
private theorem box30129_2_gram20_checked : box30129_2_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram20_run (by decide +kernel)

private def box30129_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram19_right.bind (run row30129Orientation.signs 22 0x506460546073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052))).map Grid.toRows)
private def box30129_2_gram21_run0 : Option (Grid 12) := box30129_2_gram21_run0Rows.map Grid.ofRows
private theorem box30129_2_gram21_run0_eq : (box30129_2_gram19_right.bind (run row30129Orientation.signs 22 0x506460546073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052)) = box30129_2_gram21_run0 := by decide +kernel

private theorem box30129_2_gram21_run : box30129_2_gram19_right.bind (run row30129Orientation.signs 22 0x506460546073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052) = box30129_2_gram21_run0 :=
  box30129_2_gram21_run0_eq

def box30129_2_gram21 : Tree 12 := .close 22 0x506460546073706340626052764240815061502142b864b561b521b572a5a285b265b1658165756465828052
private theorem box30129_2_gram21_checked : box30129_2_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram21_run (by decide +kernel)

def box30129_2_gram19 : Tree 12 := .split 14 0x21baa1b57264645161bab1a672a5a685759476546582615261424251 2 8 (-185560540527027) box30129_2_gram20 box30129_2_gram21
private theorem box30129_2_gram19_checked : box30129_2_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram19_run box30129_2_gram19_left_eq box30129_2_gram19_right_eq box30129_2_gram20_checked box30129_2_gram21_checked

private def box30129_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram18_right.bind (run row30129Orientation.signs 8 0x86b161b881b5b1949154615261424251))).map Grid.toRows)
private def box30129_2_gram22_run0 : Option (Grid 12) := box30129_2_gram22_run0Rows.map Grid.ofRows
private theorem box30129_2_gram22_run0_eq : (box30129_2_gram18_right.bind (run row30129Orientation.signs 8 0x86b161b881b5b1949154615261424251)) = box30129_2_gram22_run0 := by decide +kernel

private theorem box30129_2_gram22_run : box30129_2_gram18_right.bind (run row30129Orientation.signs 8 0x86b161b881b5b1949154615261424251) = box30129_2_gram22_run0 :=
  box30129_2_gram22_run0_eq

def box30129_2_gram22 : Tree 12 := .close 8 0x86b161b881b5b1949154615261424251
private theorem box30129_2_gram22_checked : box30129_2_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram22_run (by decide +kernel)

def box30129_2_gram18 : Tree 12 := .split 26 0x21baa6b864b8a2b842b8b2a886b5ba85a285b185b2656582865285baa6b586b5ba85658285ba86b5ba85b19465828652b5a8b485 4 5 (89639644920329) box30129_2_gram19 box30129_2_gram22
private theorem box30129_2_gram18_checked : box30129_2_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram18_run box30129_2_gram18_left_eq box30129_2_gram18_right_eq box30129_2_gram19_checked box30129_2_gram22_checked

private def box30129_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram17_right.bind (run row30129Orientation.signs 12 0x658286b56582865286b56582865286b5658286b565828652))).map Grid.toRows)
private def box30129_2_gram23_run0 : Option (Grid 12) := box30129_2_gram23_run0Rows.map Grid.ofRows
private theorem box30129_2_gram23_run0_eq : (box30129_2_gram17_right.bind (run row30129Orientation.signs 12 0x658286b56582865286b56582865286b5658286b565828652)) = box30129_2_gram23_run0 := by decide +kernel

private theorem box30129_2_gram23_run : box30129_2_gram17_right.bind (run row30129Orientation.signs 12 0x658286b56582865286b56582865286b5658286b565828652) = box30129_2_gram23_run0 :=
  box30129_2_gram23_run0_eq

private def box30129_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram23_run0 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box30129_2_gram23_left : Option (Grid 12) := box30129_2_gram23_leftRows.map Grid.ofRows
private theorem box30129_2_gram23_left_eq : splitChild? row30129Orientation.signs box30129_2_gram23_run0 0 0 4 5 (89639644920329) false = box30129_2_gram23_left := by decide +kernel

private def box30129_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram23_run0 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box30129_2_gram23_right : Option (Grid 12) := box30129_2_gram23_rightRows.map Grid.ofRows
private theorem box30129_2_gram23_right_eq : splitChild? row30129Orientation.signs box30129_2_gram23_run0 0 0 4 5 (89639644920329) true = box30129_2_gram23_right := by decide +kernel

private def box30129_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram23_left.bind (run row30129Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box30129_2_gram24_run0 : Option (Grid 12) := box30129_2_gram24_run0Rows.map Grid.ofRows
private theorem box30129_2_gram24_run0_eq : (box30129_2_gram23_left.bind (run row30129Orientation.signs 1 0xa6b8)) = box30129_2_gram24_run0 := by decide +kernel

private theorem box30129_2_gram24_run : box30129_2_gram23_left.bind (run row30129Orientation.signs 1 0xa6b8) = box30129_2_gram24_run0 :=
  box30129_2_gram24_run0_eq

private def box30129_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram24_run0 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram24_left : Option (Grid 12) := box30129_2_gram24_leftRows.map Grid.ofRows
private theorem box30129_2_gram24_left_eq : splitChild? row30129Orientation.signs box30129_2_gram24_run0 0 0 2 8 (-185560540527027) false = box30129_2_gram24_left := by decide +kernel

private def box30129_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram24_run0 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram24_right : Option (Grid 12) := box30129_2_gram24_rightRows.map Grid.ofRows
private theorem box30129_2_gram24_right_eq : splitChild? row30129Orientation.signs box30129_2_gram24_run0 0 0 2 8 (-185560540527027) true = box30129_2_gram24_right := by decide +kernel

private def box30129_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram24_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_2_gram25_run0 : Option (Grid 12) := box30129_2_gram25_run0Rows.map Grid.ofRows
private theorem box30129_2_gram25_run0_eq : (box30129_2_gram24_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_2_gram25_run0 := by decide +kernel

private theorem box30129_2_gram25_run : box30129_2_gram24_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_2_gram25_run0 :=
  box30129_2_gram25_run0_eq

def box30129_2_gram25 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_2_gram25_checked : box30129_2_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram25_run (by decide +kernel)

private def box30129_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram24_right.bind (run row30129Orientation.signs 10 0xb2a8a285ba65a68265828562a2b8b28686b56582))).map Grid.toRows)
private def box30129_2_gram26_run0 : Option (Grid 12) := box30129_2_gram26_run0Rows.map Grid.ofRows
private theorem box30129_2_gram26_run0_eq : (box30129_2_gram24_right.bind (run row30129Orientation.signs 10 0xb2a8a285ba65a68265828562a2b8b28686b56582)) = box30129_2_gram26_run0 := by decide +kernel

private theorem box30129_2_gram26_run : box30129_2_gram24_right.bind (run row30129Orientation.signs 10 0xb2a8a285ba65a68265828562a2b8b28686b56582) = box30129_2_gram26_run0 :=
  box30129_2_gram26_run0_eq

def box30129_2_gram26 : Tree 12 := .close 10 0xb2a8a285ba65a68265828562a2b8b28686b56582
private theorem box30129_2_gram26_checked : box30129_2_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram26_run (by decide +kernel)

def box30129_2_gram24 : Tree 12 := .split 1 0xa6b8 2 8 (-185560540527027) box30129_2_gram25 box30129_2_gram26
private theorem box30129_2_gram24_checked : box30129_2_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram24_run box30129_2_gram24_left_eq box30129_2_gram24_right_eq box30129_2_gram25_checked box30129_2_gram26_checked

private def box30129_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram23_right.bind (run row30129Orientation.signs 4 0x65b886b565828652))).map Grid.toRows)
private def box30129_2_gram27_run0 : Option (Grid 12) := box30129_2_gram27_run0Rows.map Grid.ofRows
private theorem box30129_2_gram27_run0_eq : (box30129_2_gram23_right.bind (run row30129Orientation.signs 4 0x65b886b565828652)) = box30129_2_gram27_run0 := by decide +kernel

private theorem box30129_2_gram27_run : box30129_2_gram23_right.bind (run row30129Orientation.signs 4 0x65b886b565828652) = box30129_2_gram27_run0 :=
  box30129_2_gram27_run0_eq

private def box30129_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram27_run0 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram27_left : Option (Grid 12) := box30129_2_gram27_leftRows.map Grid.ofRows
private theorem box30129_2_gram27_left_eq : splitChild? row30129Orientation.signs box30129_2_gram27_run0 0 0 2 8 (-185560540527027) false = box30129_2_gram27_left := by decide +kernel

private def box30129_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram27_run0 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram27_right : Option (Grid 12) := box30129_2_gram27_rightRows.map Grid.ofRows
private theorem box30129_2_gram27_right_eq : splitChild? row30129Orientation.signs box30129_2_gram27_run0 0 0 2 8 (-185560540527027) true = box30129_2_gram27_right := by decide +kernel

private def box30129_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram27_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_2_gram28_run0 : Option (Grid 12) := box30129_2_gram28_run0Rows.map Grid.ofRows
private theorem box30129_2_gram28_run0_eq : (box30129_2_gram27_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_2_gram28_run0 := by decide +kernel

private theorem box30129_2_gram28_run : box30129_2_gram27_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_2_gram28_run0 :=
  box30129_2_gram28_run0_eq

def box30129_2_gram28 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_2_gram28_checked : box30129_2_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram28_run (by decide +kernel)

private def box30129_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram27_right.bind (run row30129Orientation.signs 9 0x64b5b49564856582856264b8b58686b56582))).map Grid.toRows)
private def box30129_2_gram29_run0 : Option (Grid 12) := box30129_2_gram29_run0Rows.map Grid.ofRows
private theorem box30129_2_gram29_run0_eq : (box30129_2_gram27_right.bind (run row30129Orientation.signs 9 0x64b5b49564856582856264b8b58686b56582)) = box30129_2_gram29_run0 := by decide +kernel

private theorem box30129_2_gram29_run : box30129_2_gram27_right.bind (run row30129Orientation.signs 9 0x64b5b49564856582856264b8b58686b56582) = box30129_2_gram29_run0 :=
  box30129_2_gram29_run0_eq

def box30129_2_gram29 : Tree 12 := .close 9 0x64b5b49564856582856264b8b58686b56582
private theorem box30129_2_gram29_checked : box30129_2_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram29_run (by decide +kernel)

def box30129_2_gram27 : Tree 12 := .split 4 0x65b886b565828652 2 8 (-185560540527027) box30129_2_gram28 box30129_2_gram29
private theorem box30129_2_gram27_checked : box30129_2_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram27_run box30129_2_gram27_left_eq box30129_2_gram27_right_eq box30129_2_gram28_checked box30129_2_gram29_checked

def box30129_2_gram23 : Tree 12 := .split 12 0x658286b56582865286b56582865286b5658286b565828652 4 5 (89639644920329) box30129_2_gram24 box30129_2_gram27
private theorem box30129_2_gram23_checked : box30129_2_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram23_run box30129_2_gram23_left_eq box30129_2_gram23_right_eq box30129_2_gram24_checked box30129_2_gram27_checked

def box30129_2_gram17 : Tree 12 := .split 0 0x0 5 8 (-109520149020720) box30129_2_gram18 box30129_2_gram23
private theorem box30129_2_gram17_checked : box30129_2_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram17_run box30129_2_gram17_left_eq box30129_2_gram17_right_eq box30129_2_gram18_checked box30129_2_gram23_checked

private def box30129_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582))).map Grid.toRows)
private def box30129_2_gram30_run0 : Option (Grid 12) := box30129_2_gram30_run0Rows.map Grid.ofRows
private theorem box30129_2_gram30_run0_eq : (box30129_2_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582)) = box30129_2_gram30_run0 := by decide +kernel

private theorem box30129_2_gram30_run : box30129_2_gram16_right.bind (run row30129Orientation.signs 2 0xb2656582) = box30129_2_gram30_run0 :=
  box30129_2_gram30_run0_eq

private def box30129_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram30_run0 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram30_left : Option (Grid 12) := box30129_2_gram30_leftRows.map Grid.ofRows
private theorem box30129_2_gram30_left_eq : splitChild? row30129Orientation.signs box30129_2_gram30_run0 0 0 5 8 (-109520149020720) false = box30129_2_gram30_left := by decide +kernel

private def box30129_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram30_run0 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram30_right : Option (Grid 12) := box30129_2_gram30_rightRows.map Grid.ofRows
private theorem box30129_2_gram30_right_eq : splitChild? row30129Orientation.signs box30129_2_gram30_run0 0 0 5 8 (-109520149020720) true = box30129_2_gram30_right := by decide +kernel

private def box30129_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram30_left.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b2942194658285ba42b886b5ba85b2656582321085baa6b586b5658286b5658286b5ba856582425185ba64b886b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285))).map Grid.toRows)
private def box30129_2_gram31_run0 : Option (Grid 12) := box30129_2_gram31_run0Rows.map Grid.ofRows
private theorem box30129_2_gram31_run0_eq : (box30129_2_gram30_left.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b2942194658285ba42b886b5ba85b2656582321085baa6b586b5658286b5658286b5ba856582425185ba64b886b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285)) = box30129_2_gram31_run0 := by decide +kernel

private def box30129_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_run0.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b29421946582))).map Grid.toRows)
private def box30129_2_gram31_run32 : Option (Grid 12) := box30129_2_gram31_run32Rows.map Grid.ofRows
private theorem box30129_2_gram31_run32_eq : (box30129_2_gram31_run0.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b29421946582)) = box30129_2_gram31_run32 := by decide +kernel

private def box30129_2_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_run32.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b5))).map Grid.toRows)
private def box30129_2_gram31_run64 : Option (Grid 12) := box30129_2_gram31_run64Rows.map Grid.ofRows
private theorem box30129_2_gram31_run64_eq : (box30129_2_gram31_run32.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b5)) = box30129_2_gram31_run64 := by decide +kernel

private def box30129_2_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_run64.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152))).map Grid.toRows)
private def box30129_2_gram31_run96 : Option (Grid 12) := box30129_2_gram31_run96Rows.map Grid.ofRows
private theorem box30129_2_gram31_run96_eq : (box30129_2_gram31_run64.bind (run row30129Orientation.signs 32 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152)) = box30129_2_gram31_run96 := by decide +kernel

private def box30129_2_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_run96.bind (run row30129Orientation.signs 1 0x60b5))).map Grid.toRows)
private def box30129_2_gram31_run128 : Option (Grid 12) := box30129_2_gram31_run128Rows.map Grid.ofRows
private theorem box30129_2_gram31_run128_eq : (box30129_2_gram31_run96.bind (run row30129Orientation.signs 1 0x60b5)) = box30129_2_gram31_run128 := by decide +kernel

private theorem box30129_2_gram31_run : box30129_2_gram30_left.bind (run row30129Orientation.signs 129 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b2942194658285ba42b886b5ba85b2656582321085baa6b586b5658286b5658286b5ba856582425185ba64b886b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285) = box30129_2_gram31_run128 :=
  run_from_eq row30129Orientation.signs 32 97 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b2942194658285ba42b886b5ba85b2656582321085baa6b586b5658286b5658286b5ba856582425185ba64b886b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285 box30129_2_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 65 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b29421946582 box30129_2_gram31_run32_eq (run_from_eq row30129Orientation.signs 32 33 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b5 box30129_2_gram31_run64_eq (run_from_eq row30129Orientation.signs 32 1 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152 box30129_2_gram31_run96_eq (box30129_2_gram31_run128_eq))))

private def box30129_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram31_run128 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box30129_2_gram31_left : Option (Grid 12) := box30129_2_gram31_leftRows.map Grid.ofRows
private theorem box30129_2_gram31_left_eq : splitChild? row30129Orientation.signs box30129_2_gram31_run128 0 0 4 5 (89639644920329) false = box30129_2_gram31_left := by decide +kernel

private def box30129_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram31_run128 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box30129_2_gram31_right : Option (Grid 12) := box30129_2_gram31_rightRows.map Grid.ofRows
private theorem box30129_2_gram31_right_eq : splitChild? row30129Orientation.signs box30129_2_gram31_run128 0 0 4 5 (89639644920329) true = box30129_2_gram31_right := by decide +kernel

private def box30129_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_left.bind (run row30129Orientation.signs 4 0x2170216071207210))).map Grid.toRows)
private def box30129_2_gram32_run0 : Option (Grid 12) := box30129_2_gram32_run0Rows.map Grid.ofRows
private theorem box30129_2_gram32_run0_eq : (box30129_2_gram31_left.bind (run row30129Orientation.signs 4 0x2170216071207210)) = box30129_2_gram32_run0 := by decide +kernel

private theorem box30129_2_gram32_run : box30129_2_gram31_left.bind (run row30129Orientation.signs 4 0x2170216071207210) = box30129_2_gram32_run0 :=
  box30129_2_gram32_run0_eq

def box30129_2_gram32 : Tree 12 := .close 4 0x2170216071207210
private theorem box30129_2_gram32_checked : box30129_2_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram32_run (by decide +kernel)

private def box30129_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram31_right.bind (run row30129Orientation.signs 3 0x745075407410))).map Grid.toRows)
private def box30129_2_gram33_run0 : Option (Grid 12) := box30129_2_gram33_run0Rows.map Grid.ofRows
private theorem box30129_2_gram33_run0_eq : (box30129_2_gram31_right.bind (run row30129Orientation.signs 3 0x745075407410)) = box30129_2_gram33_run0 := by decide +kernel

private theorem box30129_2_gram33_run : box30129_2_gram31_right.bind (run row30129Orientation.signs 3 0x745075407410) = box30129_2_gram33_run0 :=
  box30129_2_gram33_run0_eq

def box30129_2_gram33 : Tree 12 := .close 3 0x745075407410
private theorem box30129_2_gram33_checked : box30129_2_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram33_run (by decide +kernel)

def box30129_2_gram31 : Tree 12 := .split 129 0x60b540b572a57195b0655074b05460546073706340626052764275426542504250b14071645171a042b864b5a0b572a57195b465b265b165756472647063b0626152b052a05260527642654250b16451b25150417230321042b864b521b572a5b265b16575647063b06240626152b05276426542603264517230321042b864b561b521b572a5b265b29470636582615260323120321085ba61ba42b886b521b5ba85a685a285b265765465826142312042b886b564b521b5b185b265b2942194658285ba42b886b5ba85b2656582321085baa6b586b5658286b5658286b5ba856582425185ba64b886b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285 4 5 (89639644920329) box30129_2_gram32 box30129_2_gram33
private theorem box30129_2_gram31_checked : box30129_2_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram31_run box30129_2_gram31_left_eq box30129_2_gram31_right_eq box30129_2_gram32_checked box30129_2_gram33_checked

private def box30129_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram30_right.bind (run row30129Orientation.signs 20 0xb265658286b5658286b5658286b52194658264b842b8a6b586b5ba85b285a285b185b26565828652))).map Grid.toRows)
private def box30129_2_gram34_run0 : Option (Grid 12) := box30129_2_gram34_run0Rows.map Grid.ofRows
private theorem box30129_2_gram34_run0_eq : (box30129_2_gram30_right.bind (run row30129Orientation.signs 20 0xb265658286b5658286b5658286b52194658264b842b8a6b586b5ba85b285a285b185b26565828652)) = box30129_2_gram34_run0 := by decide +kernel

private theorem box30129_2_gram34_run : box30129_2_gram30_right.bind (run row30129Orientation.signs 20 0xb265658286b5658286b5658286b52194658264b842b8a6b586b5ba85b285a285b185b26565828652) = box30129_2_gram34_run0 :=
  box30129_2_gram34_run0_eq

private def box30129_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram34_run0 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box30129_2_gram34_left : Option (Grid 12) := box30129_2_gram34_leftRows.map Grid.ofRows
private theorem box30129_2_gram34_left_eq : splitChild? row30129Orientation.signs box30129_2_gram34_run0 0 0 4 5 (89639644920329) false = box30129_2_gram34_left := by decide +kernel

private def box30129_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram34_run0 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box30129_2_gram34_right : Option (Grid 12) := box30129_2_gram34_rightRows.map Grid.ofRows
private theorem box30129_2_gram34_right_eq : splitChild? row30129Orientation.signs box30129_2_gram34_run0 0 0 4 5 (89639644920329) true = box30129_2_gram34_right := by decide +kernel

private def box30129_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram34_left.bind (run row30129Orientation.signs 17 0x7230706360323210765461425021312064b564857594985491542154b1a261524251))).map Grid.toRows)
private def box30129_2_gram35_run0 : Option (Grid 12) := box30129_2_gram35_run0Rows.map Grid.ofRows
private theorem box30129_2_gram35_run0_eq : (box30129_2_gram34_left.bind (run row30129Orientation.signs 17 0x7230706360323210765461425021312064b564857594985491542154b1a261524251)) = box30129_2_gram35_run0 := by decide +kernel

private theorem box30129_2_gram35_run : box30129_2_gram34_left.bind (run row30129Orientation.signs 17 0x7230706360323210765461425021312064b564857594985491542154b1a261524251) = box30129_2_gram35_run0 :=
  box30129_2_gram35_run0_eq

private def box30129_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram35_run0 0 0 2 8 (-146889239862456) false).map Grid.toRows)
private def box30129_2_gram35_left : Option (Grid 12) := box30129_2_gram35_leftRows.map Grid.ofRows
private theorem box30129_2_gram35_left_eq : splitChild? row30129Orientation.signs box30129_2_gram35_run0 0 0 2 8 (-146889239862456) false = box30129_2_gram35_left := by decide +kernel

private def box30129_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram35_run0 0 0 2 8 (-146889239862456) true).map Grid.toRows)
private def box30129_2_gram35_right : Option (Grid 12) := box30129_2_gram35_rightRows.map Grid.ofRows
private theorem box30129_2_gram35_right_eq : splitChild? row30129Orientation.signs box30129_2_gram35_run0 0 0 2 8 (-146889239862456) true = box30129_2_gram35_right := by decide +kernel

private def box30129_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram35_left.bind (run row30129Orientation.signs 32 0x706370818061604186b587a5719575648164615460546073658280624062615276424081645161baa6b864b842b886b572a5a685b285a285608565828062865281528052))).map Grid.toRows)
private def box30129_2_gram36_run0 : Option (Grid 12) := box30129_2_gram36_run0Rows.map Grid.ofRows
private theorem box30129_2_gram36_run0_eq : (box30129_2_gram35_left.bind (run row30129Orientation.signs 32 0x706370818061604186b587a5719575648164615460546073658280624062615276424081645161baa6b864b842b886b572a5a685b285a285608565828062865281528052)) = box30129_2_gram36_run0 := by decide +kernel

private def box30129_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram36_run0.bind (run row30129Orientation.signs 2 0x70637081))).map Grid.toRows)
private def box30129_2_gram36_run32 : Option (Grid 12) := box30129_2_gram36_run32Rows.map Grid.ofRows
private theorem box30129_2_gram36_run32_eq : (box30129_2_gram36_run0.bind (run row30129Orientation.signs 2 0x70637081)) = box30129_2_gram36_run32 := by decide +kernel

private theorem box30129_2_gram36_run : box30129_2_gram35_left.bind (run row30129Orientation.signs 34 0x706370818061604186b587a5719575648164615460546073658280624062615276424081645161baa6b864b842b886b572a5a685b285a285608565828062865281528052) = box30129_2_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 2 0x706370818061604186b587a5719575648164615460546073658280624062615276424081645161baa6b864b842b886b572a5a685b285a285608565828062865281528052 box30129_2_gram36_run0_eq (box30129_2_gram36_run32_eq)

def box30129_2_gram36 : Tree 12 := .close 34 0x706370818061604186b587a5719575648164615460546073658280624062615276424081645161baa6b864b842b886b572a5a685b285a285608565828062865281528052
private theorem box30129_2_gram36_checked : box30129_2_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram36_run (by decide +kernel)

private def box30129_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram35_right.bind (run row30129Orientation.signs 32 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642764264514051502161ba42b864b5b1942194b28472647654925472546492a68296826582b48298428542614242b8b49886b564b572a5b285a285b26565829842))).map Grid.toRows)
private def box30129_2_gram37_run0 : Option (Grid 12) := box30129_2_gram37_run0Rows.map Grid.ofRows
private theorem box30129_2_gram37_run0_eq : (box30129_2_gram35_right.bind (run row30129Orientation.signs 32 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642764264514051502161ba42b864b5b1942194b28472647654925472546492a68296826582b48298428542614242b8b49886b564b572a5b285a285b26565829842)) = box30129_2_gram37_run0 := by decide +kernel

private def box30129_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram37_run0.bind (run row30129Orientation.signs 18 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642))).map Grid.toRows)
private def box30129_2_gram37_run32 : Option (Grid 12) := box30129_2_gram37_run32Rows.map Grid.ofRows
private theorem box30129_2_gram37_run32_eq : (box30129_2_gram37_run0.bind (run row30129Orientation.signs 18 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642)) = box30129_2_gram37_run32 := by decide +kernel

private theorem box30129_2_gram37_run : box30129_2_gram35_right.bind (run row30129Orientation.signs 50 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642764264514051502161ba42b864b5b1942194b28472647654925472546492a68296826582b48298428542614242b8b49886b564b572a5b285a285b26565829842) = box30129_2_gram37_run32 :=
  run_from_eq row30129Orientation.signs 32 18 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642764264514051502161ba42b864b5b1942194b28472647654925472546492a68296826582b48298428542614242b8b49886b564b572a5b285a285b26565829842 box30129_2_gram37_run0_eq (box30129_2_gram37_run32_eq)

def box30129_2_gram37 : Tree 12 := .close 50 0x10b5b165b065b1845074756481646154b05460737063b562406281526152b05260528642764264514051502161ba42b864b5b1942194b28472647654925472546492a68296826582b48298428542614242b8b49886b564b572a5b285a285b26565829842
private theorem box30129_2_gram37_checked : box30129_2_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram37_run (by decide +kernel)

def box30129_2_gram35 : Tree 12 := .split 17 0x7230706360323210765461425021312064b564857594985491542154b1a261524251 2 8 (-146889239862456) box30129_2_gram36 box30129_2_gram37
private theorem box30129_2_gram35_checked : box30129_2_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram35_run box30129_2_gram35_left_eq box30129_2_gram35_right_eq box30129_2_gram36_checked box30129_2_gram37_checked

private def box30129_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram34_right.bind (run row30129Orientation.signs 32 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210a265b2942194725460545042a6b1405150213120321042b8b294b19421947654614250423120321042b864b572a5a685b48564857594b2949154215461524251))).map Grid.toRows)
private def box30129_2_gram38_run0 : Option (Grid 12) := box30129_2_gram38_run0Rows.map Grid.ofRows
private theorem box30129_2_gram38_run0_eq : (box30129_2_gram34_right.bind (run row30129Orientation.signs 32 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210a265b2942194725460545042a6b1405150213120321042b8b294b19421947654614250423120321042b864b572a5a685b48564857594b2949154215461524251)) = box30129_2_gram38_run0 := by decide +kernel

private def box30129_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram38_run0.bind (run row30129Orientation.signs 32 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210))).map Grid.toRows)
private def box30129_2_gram38_run32 : Option (Grid 12) := box30129_2_gram38_run32Rows.map Grid.ofRows
private theorem box30129_2_gram38_run32_eq : (box30129_2_gram38_run0.bind (run row30129Orientation.signs 32 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210)) = box30129_2_gram38_run32 := by decide +kernel

private def box30129_2_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram38_run32.bind (run row30129Orientation.signs 16 0x605460734062405276426542504250b154616451704171a064507230b1206120))).map Grid.toRows)
private def box30129_2_gram38_run64 : Option (Grid 12) := box30129_2_gram38_run64Rows.map Grid.ofRows
private theorem box30129_2_gram38_run64_eq : (box30129_2_gram38_run32.bind (run row30129Orientation.signs 16 0x605460734062405276426542504250b154616451704171a064507230b1206120)) = box30129_2_gram38_run64 := by decide +kernel

private theorem box30129_2_gram38_run : box30129_2_gram34_right.bind (run row30129Orientation.signs 80 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210a265b2942194725460545042a6b1405150213120321042b8b294b19421947654614250423120321042b864b572a5a685b48564857594b2949154215461524251) = box30129_2_gram38_run64 :=
  run_from_eq row30129Orientation.signs 32 48 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210a265b2942194725460545042a6b1405150213120321042b8b294b19421947654614250423120321042b864b572a5a685b48564857594b2949154215461524251 box30129_2_gram38_run0_eq (run_from_eq row30129Orientation.signs 32 16 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210 box30129_2_gram38_run32_eq (box30129_2_gram38_run64_eq))

def box30129_2_gram38 : Tree 12 := .close 80 0x605460734062405276426542504250b154616451704171a064507230b1206120a0b572a57195a265b05460547063b062406275425042a6b1a0b140515041a021723061203210406560547063b1a2b0624062b052a05250424051502131203210a265b2942194725460545042a6b1405150213120321042b8b294b19421947654614250423120321042b864b572a5a685b48564857594b2949154215461524251
private theorem box30129_2_gram38_checked : box30129_2_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram38_run (by decide +kernel)

def box30129_2_gram34 : Tree 12 := .split 20 0xb265658286b5658286b5658286b52194658264b842b8a6b586b5ba85b285a285b185b26565828652 4 5 (89639644920329) box30129_2_gram35 box30129_2_gram38
private theorem box30129_2_gram34_checked : box30129_2_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram34_run box30129_2_gram34_left_eq box30129_2_gram34_right_eq box30129_2_gram35_checked box30129_2_gram38_checked

def box30129_2_gram30 : Tree 12 := .split 2 0xb2656582 5 8 (-109520149020720) box30129_2_gram31 box30129_2_gram34
private theorem box30129_2_gram30_checked : box30129_2_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram30_run box30129_2_gram30_left_eq box30129_2_gram30_right_eq box30129_2_gram31_checked box30129_2_gram34_checked

def box30129_2_gram16 : Tree 12 := .split 3 0xb194b4859154 2 8 (-166224890194741) box30129_2_gram17 box30129_2_gram30
theorem box30129_2_gram16_checked : box30129_2_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram16_run box30129_2_gram16_left_eq box30129_2_gram16_right_eq box30129_2_gram17_checked box30129_2_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
