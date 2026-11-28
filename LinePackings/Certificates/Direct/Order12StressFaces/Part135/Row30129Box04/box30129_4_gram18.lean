module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_4_gram18_run0 : Option (Grid 12) := box30129_4_gram18_run0Rows.map Grid.ofRows
private theorem box30129_4_gram18_run0_eq : (box30129_4_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_4_gram18_run0 := by decide +kernel

private theorem box30129_4_gram18_run : box30129_4_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_4_gram18_run0 :=
  box30129_4_gram18_run0_eq

private def box30129_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram18_run0 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram18_left : Option (Grid 12) := box30129_4_gram18_leftRows.map Grid.ofRows
private theorem box30129_4_gram18_left_eq : splitChild? row30129Orientation.signs box30129_4_gram18_run0 0 0 2 8 (-167661301163099) false = box30129_4_gram18_left := by decide +kernel

private def box30129_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram18_run0 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram18_right : Option (Grid 12) := box30129_4_gram18_rightRows.map Grid.ofRows
private theorem box30129_4_gram18_right_eq : splitChild? row30129Orientation.signs box30129_4_gram18_run0 0 0 2 8 (-167661301163099) true = box30129_4_gram18_right := by decide +kernel

private theorem box30129_4_gram19_run : box30129_4_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram18_left

private def box30129_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram18_left 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram19_left : Option (Grid 12) := box30129_4_gram19_leftRows.map Grid.ofRows
private theorem box30129_4_gram19_left_eq : splitChild? row30129Orientation.signs box30129_4_gram18_left 0 0 5 8 (-110410416425343) false = box30129_4_gram19_left := by decide +kernel

private def box30129_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram18_left 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram19_right : Option (Grid 12) := box30129_4_gram19_rightRows.map Grid.ofRows
private theorem box30129_4_gram19_right_eq : splitChild? row30129Orientation.signs box30129_4_gram18_left 0 0 5 8 (-110410416425343) true = box30129_4_gram19_right := by decide +kernel

private def box30129_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram19_left.bind (run row30129Orientation.signs 32 0x61ba6152a6b864b8b1a6a6b586b5a1b5ba856582865261526142425185ba21baa6b864b8a2b842b8b2a886b5a1b5ba85a285b185b2656582865285ba86b5ba85b1946582865285bab5a8ba85b485))).map Grid.toRows)
private def box30129_4_gram20_run0 : Option (Grid 12) := box30129_4_gram20_run0Rows.map Grid.ofRows
private theorem box30129_4_gram20_run0_eq : (box30129_4_gram19_left.bind (run row30129Orientation.signs 32 0x61ba6152a6b864b8b1a6a6b586b5a1b5ba856582865261526142425185ba21baa6b864b8a2b842b8b2a886b5a1b5ba85a285b185b2656582865285ba86b5ba85b1946582865285bab5a8ba85b485)) = box30129_4_gram20_run0 := by decide +kernel

private def box30129_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram20_run0.bind (run row30129Orientation.signs 7 0x61ba6152a6b864b8b1a6a6b586b5))).map Grid.toRows)
private def box30129_4_gram20_run32 : Option (Grid 12) := box30129_4_gram20_run32Rows.map Grid.ofRows
private theorem box30129_4_gram20_run32_eq : (box30129_4_gram20_run0.bind (run row30129Orientation.signs 7 0x61ba6152a6b864b8b1a6a6b586b5)) = box30129_4_gram20_run32 := by decide +kernel

private theorem box30129_4_gram20_run : box30129_4_gram19_left.bind (run row30129Orientation.signs 39 0x61ba6152a6b864b8b1a6a6b586b5a1b5ba856582865261526142425185ba21baa6b864b8a2b842b8b2a886b5a1b5ba85a285b185b2656582865285ba86b5ba85b1946582865285bab5a8ba85b485) = box30129_4_gram20_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x61ba6152a6b864b8b1a6a6b586b5a1b5ba856582865261526142425185ba21baa6b864b8a2b842b8b2a886b5a1b5ba85a285b185b2656582865285ba86b5ba85b1946582865285bab5a8ba85b485 box30129_4_gram20_run0_eq (box30129_4_gram20_run32_eq)

private def box30129_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram20_run32 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box30129_4_gram20_left : Option (Grid 12) := box30129_4_gram20_leftRows.map Grid.ofRows
private theorem box30129_4_gram20_left_eq : splitChild? row30129Orientation.signs box30129_4_gram20_run32 0 0 4 5 (91174383340237) false = box30129_4_gram20_left := by decide +kernel

private def box30129_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram20_run32 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box30129_4_gram20_right : Option (Grid 12) := box30129_4_gram20_rightRows.map Grid.ofRows
private theorem box30129_4_gram20_right_eq : splitChild? row30129Orientation.signs box30129_4_gram20_run32 0 0 4 5 (91174383340237) true = box30129_4_gram20_right := by decide +kernel

private def box30129_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram20_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251))).map Grid.toRows)
private def box30129_4_gram21_run0 : Option (Grid 12) := box30129_4_gram21_run0Rows.map Grid.ofRows
private theorem box30129_4_gram21_run0_eq : (box30129_4_gram20_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251)) = box30129_4_gram21_run0 := by decide +kernel

private theorem box30129_4_gram21_run : box30129_4_gram20_left.bind (run row30129Orientation.signs 6 0x7264764272a5756464514251) = box30129_4_gram21_run0 :=
  box30129_4_gram21_run0_eq

private def box30129_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram21_run0 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram21_left : Option (Grid 12) := box30129_4_gram21_leftRows.map Grid.ofRows
private theorem box30129_4_gram21_left_eq : splitChild? row30129Orientation.signs box30129_4_gram21_run0 0 0 2 8 (-186648181918138) false = box30129_4_gram21_left := by decide +kernel

private def box30129_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram21_run0 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram21_right : Option (Grid 12) := box30129_4_gram21_rightRows.map Grid.ofRows
private theorem box30129_4_gram21_right_eq : splitChild? row30129Orientation.signs box30129_4_gram21_run0 0 0 2 8 (-186648181918138) true = box30129_4_gram21_right := by decide +kernel

private def box30129_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_4_gram22_run0 : Option (Grid 12) := box30129_4_gram22_run0Rows.map Grid.ofRows
private theorem box30129_4_gram22_run0_eq : (box30129_4_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_4_gram22_run0 := by decide +kernel

private theorem box30129_4_gram22_run : box30129_4_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_4_gram22_run0 :=
  box30129_4_gram22_run0_eq

def box30129_4_gram22 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_4_gram22_checked : box30129_4_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram22_run (by decide +kernel)

private def box30129_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram21_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502142b8b2a864b561b521b572a5a285b265b1658165756465828052))).map Grid.toRows)
private def box30129_4_gram23_run0 : Option (Grid 12) := box30129_4_gram23_run0Rows.map Grid.ofRows
private theorem box30129_4_gram23_run0_eq : (box30129_4_gram21_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502142b8b2a864b561b521b572a5a285b265b1658165756465828052)) = box30129_4_gram23_run0 := by decide +kernel

private theorem box30129_4_gram23_run : box30129_4_gram21_right.bind (run row30129Orientation.signs 23 0x506460546073706340626052764240815061502142b8b2a864b561b521b572a5a285b265b1658165756465828052) = box30129_4_gram23_run0 :=
  box30129_4_gram23_run0_eq

def box30129_4_gram23 : Tree 12 := .close 23 0x506460546073706340626052764240815061502142b8b2a864b561b521b572a5a285b265b1658165756465828052
private theorem box30129_4_gram23_checked : box30129_4_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram23_run (by decide +kernel)

def box30129_4_gram21 : Tree 12 := .split 6 0x7264764272a5756464514251 2 8 (-186648181918138) box30129_4_gram22 box30129_4_gram23
private theorem box30129_4_gram21_checked : box30129_4_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram21_run box30129_4_gram21_left_eq box30129_4_gram21_right_eq box30129_4_gram22_checked box30129_4_gram23_checked

private def box30129_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541))).map Grid.toRows)
private def box30129_4_gram24_run0 : Option (Grid 12) := box30129_4_gram24_run0Rows.map Grid.ofRows
private theorem box30129_4_gram24_run0_eq : (box30129_4_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541)) = box30129_4_gram24_run0 := by decide +kernel

private theorem box30129_4_gram24_run : box30129_4_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541) = box30129_4_gram24_run0 :=
  box30129_4_gram24_run0_eq

def box30129_4_gram24 : Tree 12 := .close 7 0x81b681b561b5b194915461526541
private theorem box30129_4_gram24_checked : box30129_4_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram24_run (by decide +kernel)

def box30129_4_gram20 : Tree 12 := .split 39 0x61ba6152a6b864b8b1a6a6b586b5a1b5ba856582865261526142425185ba21baa6b864b8a2b842b8b2a886b5a1b5ba85a285b185b2656582865285ba86b5ba85b1946582865285bab5a8ba85b485 4 5 (91174383340237) box30129_4_gram21 box30129_4_gram24
private theorem box30129_4_gram20_checked : box30129_4_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram20_run box30129_4_gram20_left_eq box30129_4_gram20_right_eq box30129_4_gram21_checked box30129_4_gram24_checked

private def box30129_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram19_right.bind (run row30129Orientation.signs 7 0xa6b586b5658286b5ba8565828652))).map Grid.toRows)
private def box30129_4_gram25_run0 : Option (Grid 12) := box30129_4_gram25_run0Rows.map Grid.ofRows
private theorem box30129_4_gram25_run0_eq : (box30129_4_gram19_right.bind (run row30129Orientation.signs 7 0xa6b586b5658286b5ba8565828652)) = box30129_4_gram25_run0 := by decide +kernel

private theorem box30129_4_gram25_run : box30129_4_gram19_right.bind (run row30129Orientation.signs 7 0xa6b586b5658286b5ba8565828652) = box30129_4_gram25_run0 :=
  box30129_4_gram25_run0_eq

private def box30129_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram25_run0 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box30129_4_gram25_left : Option (Grid 12) := box30129_4_gram25_leftRows.map Grid.ofRows
private theorem box30129_4_gram25_left_eq : splitChild? row30129Orientation.signs box30129_4_gram25_run0 0 0 4 5 (91174383340237) false = box30129_4_gram25_left := by decide +kernel

private def box30129_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram25_run0 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box30129_4_gram25_right : Option (Grid 12) := box30129_4_gram25_rightRows.map Grid.ofRows
private theorem box30129_4_gram25_right_eq : splitChild? row30129Orientation.signs box30129_4_gram25_run0 0 0 4 5 (91174383340237) true = box30129_4_gram25_right := by decide +kernel

private def box30129_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram25_left.bind (run row30129Orientation.signs 6 0x86b58652a6b8915465828652))).map Grid.toRows)
private def box30129_4_gram26_run0 : Option (Grid 12) := box30129_4_gram26_run0Rows.map Grid.ofRows
private theorem box30129_4_gram26_run0_eq : (box30129_4_gram25_left.bind (run row30129Orientation.signs 6 0x86b58652a6b8915465828652)) = box30129_4_gram26_run0 := by decide +kernel

private theorem box30129_4_gram26_run : box30129_4_gram25_left.bind (run row30129Orientation.signs 6 0x86b58652a6b8915465828652) = box30129_4_gram26_run0 :=
  box30129_4_gram26_run0_eq

private def box30129_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram26_run0 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram26_left : Option (Grid 12) := box30129_4_gram26_leftRows.map Grid.ofRows
private theorem box30129_4_gram26_left_eq : splitChild? row30129Orientation.signs box30129_4_gram26_run0 0 0 2 8 (-186648181918138) false = box30129_4_gram26_left := by decide +kernel

private def box30129_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram26_run0 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram26_right : Option (Grid 12) := box30129_4_gram26_rightRows.map Grid.ofRows
private theorem box30129_4_gram26_right_eq : splitChild? row30129Orientation.signs box30129_4_gram26_run0 0 0 2 8 (-186648181918138) true = box30129_4_gram26_right := by decide +kernel

private def box30129_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram26_left.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_4_gram27_run0 : Option (Grid 12) := box30129_4_gram27_run0Rows.map Grid.ofRows
private theorem box30129_4_gram27_run0_eq : (box30129_4_gram26_left.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_4_gram27_run0 := by decide +kernel

private theorem box30129_4_gram27_run : box30129_4_gram26_left.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_4_gram27_run0 :=
  box30129_4_gram27_run0_eq

def box30129_4_gram27 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_4_gram27_checked : box30129_4_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram27_run (by decide +kernel)

private def box30129_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram26_right.bind (run row30129Orientation.signs 32 0xb1a6ba8686b5b195a685a165b1946582856286526152b45161baa6b8b1a6ba86b58686b5a685658285628652b15261526142425121ba64b842b8b28686b5a2856582))).map Grid.toRows)
private def box30129_4_gram28_run0 : Option (Grid 12) := box30129_4_gram28_run0Rows.map Grid.ofRows
private theorem box30129_4_gram28_run0_eq : (box30129_4_gram26_right.bind (run row30129Orientation.signs 32 0xb1a6ba8686b5b195a685a165b1946582856286526152b45161baa6b8b1a6ba86b58686b5a685658285628652b15261526142425121ba64b842b8b28686b5a2856582)) = box30129_4_gram28_run0 := by decide +kernel

private def box30129_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram28_run0.bind (run row30129Orientation.signs 1 0xb1a6))).map Grid.toRows)
private def box30129_4_gram28_run32 : Option (Grid 12) := box30129_4_gram28_run32Rows.map Grid.ofRows
private theorem box30129_4_gram28_run32_eq : (box30129_4_gram28_run0.bind (run row30129Orientation.signs 1 0xb1a6)) = box30129_4_gram28_run32 := by decide +kernel

private theorem box30129_4_gram28_run : box30129_4_gram26_right.bind (run row30129Orientation.signs 33 0xb1a6ba8686b5b195a685a165b1946582856286526152b45161baa6b8b1a6ba86b58686b5a685658285628652b15261526142425121ba64b842b8b28686b5a2856582) = box30129_4_gram28_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0xb1a6ba8686b5b195a685a165b1946582856286526152b45161baa6b8b1a6ba86b58686b5a685658285628652b15261526142425121ba64b842b8b28686b5a2856582 box30129_4_gram28_run0_eq (box30129_4_gram28_run32_eq)

def box30129_4_gram28 : Tree 12 := .close 33 0xb1a6ba8686b5b195a685a165b1946582856286526152b45161baa6b8b1a6ba86b58686b5a685658285628652b15261526142425121ba64b842b8b28686b5a2856582
private theorem box30129_4_gram28_checked : box30129_4_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram28_run (by decide +kernel)

def box30129_4_gram26 : Tree 12 := .split 6 0x86b58652a6b8915465828652 2 8 (-186648181918138) box30129_4_gram27 box30129_4_gram28
private theorem box30129_4_gram26_checked : box30129_4_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram26_run box30129_4_gram26_left_eq box30129_4_gram26_right_eq box30129_4_gram27_checked box30129_4_gram28_checked

private def box30129_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram25_right.bind (run row30129Orientation.signs 15 0x86b56582a6b886b56582865286b5b1946582865286b5b485915465828652))).map Grid.toRows)
private def box30129_4_gram29_run0 : Option (Grid 12) := box30129_4_gram29_run0Rows.map Grid.ofRows
private theorem box30129_4_gram29_run0_eq : (box30129_4_gram25_right.bind (run row30129Orientation.signs 15 0x86b56582a6b886b56582865286b5b1946582865286b5b485915465828652)) = box30129_4_gram29_run0 := by decide +kernel

private theorem box30129_4_gram29_run : box30129_4_gram25_right.bind (run row30129Orientation.signs 15 0x86b56582a6b886b56582865286b5b1946582865286b5b485915465828652) = box30129_4_gram29_run0 :=
  box30129_4_gram29_run0_eq

private def box30129_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram29_run0 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram29_left : Option (Grid 12) := box30129_4_gram29_leftRows.map Grid.ofRows
private theorem box30129_4_gram29_left_eq : splitChild? row30129Orientation.signs box30129_4_gram29_run0 0 0 2 8 (-186648181918138) false = box30129_4_gram29_left := by decide +kernel

private def box30129_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram29_run0 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram29_right : Option (Grid 12) := box30129_4_gram29_rightRows.map Grid.ofRows
private theorem box30129_4_gram29_right_eq : splitChild? row30129Orientation.signs box30129_4_gram29_run0 0 0 2 8 (-186648181918138) true = box30129_4_gram29_right := by decide +kernel

private def box30129_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram29_left.bind (run row30129Orientation.signs 15 0x615261ba21baa6b865b861a886b581b5ba85a685b185b265658285628652))).map Grid.toRows)
private def box30129_4_gram30_run0 : Option (Grid 12) := box30129_4_gram30_run0Rows.map Grid.ofRows
private theorem box30129_4_gram30_run0_eq : (box30129_4_gram29_left.bind (run row30129Orientation.signs 15 0x615261ba21baa6b865b861a886b581b5ba85a685b185b265658285628652)) = box30129_4_gram30_run0 := by decide +kernel

private theorem box30129_4_gram30_run : box30129_4_gram29_left.bind (run row30129Orientation.signs 15 0x615261ba21baa6b865b861a886b581b5ba85a685b185b265658285628652) = box30129_4_gram30_run0 :=
  box30129_4_gram30_run0_eq

def box30129_4_gram30 : Tree 12 := .close 15 0x615261ba21baa6b865b861a886b581b5ba85a685b185b265658285628652
private theorem box30129_4_gram30_checked : box30129_4_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram30_run (by decide +kernel)

private def box30129_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram29_right.bind (run row30129Orientation.signs 21 0x86b161bab1a6a6858194986498549654865261526142425121ba64b842b886b56485b285a285b2656582))).map Grid.toRows)
private def box30129_4_gram31_run0 : Option (Grid 12) := box30129_4_gram31_run0Rows.map Grid.ofRows
private theorem box30129_4_gram31_run0_eq : (box30129_4_gram29_right.bind (run row30129Orientation.signs 21 0x86b161bab1a6a6858194986498549654865261526142425121ba64b842b886b56485b285a285b2656582)) = box30129_4_gram31_run0 := by decide +kernel

private theorem box30129_4_gram31_run : box30129_4_gram29_right.bind (run row30129Orientation.signs 21 0x86b161bab1a6a6858194986498549654865261526142425121ba64b842b886b56485b285a285b2656582) = box30129_4_gram31_run0 :=
  box30129_4_gram31_run0_eq

def box30129_4_gram31 : Tree 12 := .close 21 0x86b161bab1a6a6858194986498549654865261526142425121ba64b842b886b56485b285a285b2656582
private theorem box30129_4_gram31_checked : box30129_4_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram31_run (by decide +kernel)

def box30129_4_gram29 : Tree 12 := .split 15 0x86b56582a6b886b56582865286b5b1946582865286b5b485915465828652 2 8 (-186648181918138) box30129_4_gram30 box30129_4_gram31
private theorem box30129_4_gram29_checked : box30129_4_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram29_run box30129_4_gram29_left_eq box30129_4_gram29_right_eq box30129_4_gram30_checked box30129_4_gram31_checked

def box30129_4_gram25 : Tree 12 := .split 7 0xa6b586b5658286b5ba8565828652 4 5 (91174383340237) box30129_4_gram26 box30129_4_gram29
private theorem box30129_4_gram25_checked : box30129_4_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram25_run box30129_4_gram25_left_eq box30129_4_gram25_right_eq box30129_4_gram26_checked box30129_4_gram29_checked

def box30129_4_gram19 : Tree 12 := .split 0 0x0 5 8 (-110410416425343) box30129_4_gram20 box30129_4_gram25
private theorem box30129_4_gram19_checked : box30129_4_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram19_run box30129_4_gram19_left_eq box30129_4_gram19_right_eq box30129_4_gram20_checked box30129_4_gram25_checked

private def box30129_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582))).map Grid.toRows)
private def box30129_4_gram32_run0 : Option (Grid 12) := box30129_4_gram32_run0Rows.map Grid.ofRows
private theorem box30129_4_gram32_run0_eq : (box30129_4_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582)) = box30129_4_gram32_run0 := by decide +kernel

private theorem box30129_4_gram32_run : box30129_4_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582) = box30129_4_gram32_run0 :=
  box30129_4_gram32_run0_eq

private def box30129_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram32_run0 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram32_left : Option (Grid 12) := box30129_4_gram32_leftRows.map Grid.ofRows
private theorem box30129_4_gram32_left_eq : splitChild? row30129Orientation.signs box30129_4_gram32_run0 0 0 5 8 (-110410416425343) false = box30129_4_gram32_left := by decide +kernel

private def box30129_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram32_run0 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram32_right : Option (Grid 12) := box30129_4_gram32_rightRows.map Grid.ofRows
private theorem box30129_4_gram32_right_eq : splitChild? row30129Orientation.signs box30129_4_gram32_run0 0 0 5 8 (-110410416425343) true = box30129_4_gram32_right := by decide +kernel

private def box30129_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram32_left.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a13120321085ba86b564b5a1b5ba85a2852194658285ba64b842b886b5ba85b2656582b251425185ba86b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285b185))).map Grid.toRows)
private def box30129_4_gram33_run0 : Option (Grid 12) := box30129_4_gram33_run0Rows.map Grid.ofRows
private theorem box30129_4_gram33_run0_eq : (box30129_4_gram32_left.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a13120321085ba86b564b5a1b5ba85a2852194658285ba64b842b886b5ba85b2656582b251425185ba86b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285b185)) = box30129_4_gram33_run0 := by decide +kernel

private def box30129_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram33_run0.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a131203210))).map Grid.toRows)
private def box30129_4_gram33_run32 : Option (Grid 12) := box30129_4_gram33_run32Rows.map Grid.ofRows
private theorem box30129_4_gram33_run32_eq : (box30129_4_gram33_run0.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a131203210)) = box30129_4_gram33_run32 := by decide +kernel

private def box30129_4_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram33_run32.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451))).map Grid.toRows)
private def box30129_4_gram33_run64 : Option (Grid 12) := box30129_4_gram33_run64Rows.map Grid.ofRows
private theorem box30129_4_gram33_run64_eq : (box30129_4_gram33_run32.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451)) = box30129_4_gram33_run64 := by decide +kernel

private def box30129_4_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram33_run64.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b05470636582))).map Grid.toRows)
private def box30129_4_gram33_run96 : Option (Grid 12) := box30129_4_gram33_run96Rows.map Grid.ofRows
private theorem box30129_4_gram33_run96_eq : (box30129_4_gram33_run64.bind (run row30129Orientation.signs 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b05470636582)) = box30129_4_gram33_run96 := by decide +kernel

private theorem box30129_4_gram33_run : box30129_4_gram32_left.bind (run row30129Orientation.signs 128 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a13120321085ba86b564b5a1b5ba85a2852194658285ba64b842b886b5ba85b2656582b251425185ba86b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285b185) = box30129_4_gram33_run96 :=
  run_from_eq row30129Orientation.signs 32 96 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a13120321085ba86b564b5a1b5ba85a2852194658285ba64b842b886b5ba85b2656582b251425185ba86b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285b185 box30129_4_gram33_run0_eq (run_from_eq row30129Orientation.signs 32 64 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a131203210 box30129_4_gram33_run32_eq (run_from_eq row30129Orientation.signs 32 32 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451 box30129_4_gram33_run64_eq (box30129_4_gram33_run96_eq)))

def box30129_4_gram33 : Tree 12 := .close 128 0x741040b57195b06550747054607370634062764275426542604250b1b0a160a1a0714071645171a061207210a0b560b572a57195b165b0657564b0547063658240626152b052a052605240527642504250b164517230321085ba42b886b564b561b521b572a5ba85b265b165756470636582b06240626152b052764260326451b251502172303120321042b886b564b521b572a5a285b265b165b29470636582615260323120321061ba42b8a6b586b521b5b265765465826142b2a13120321085ba86b564b5a1b5ba85a2852194658285ba64b842b886b5ba85b2656582b251425185ba86b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285b185
private theorem box30129_4_gram33_checked : box30129_4_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram33_run (by decide +kernel)

private def box30129_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram32_right.bind (run row30129Orientation.signs 13 0x86b5658286b52194658264b842b886b5ba85b285a28565828652))).map Grid.toRows)
private def box30129_4_gram34_run0 : Option (Grid 12) := box30129_4_gram34_run0Rows.map Grid.ofRows
private theorem box30129_4_gram34_run0_eq : (box30129_4_gram32_right.bind (run row30129Orientation.signs 13 0x86b5658286b52194658264b842b886b5ba85b285a28565828652)) = box30129_4_gram34_run0 := by decide +kernel

private theorem box30129_4_gram34_run : box30129_4_gram32_right.bind (run row30129Orientation.signs 13 0x86b5658286b52194658264b842b886b5ba85b285a28565828652) = box30129_4_gram34_run0 :=
  box30129_4_gram34_run0_eq

private def box30129_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram34_run0 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box30129_4_gram34_left : Option (Grid 12) := box30129_4_gram34_leftRows.map Grid.ofRows
private theorem box30129_4_gram34_left_eq : splitChild? row30129Orientation.signs box30129_4_gram34_run0 0 0 4 5 (91174383340237) false = box30129_4_gram34_left := by decide +kernel

private def box30129_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram34_run0 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box30129_4_gram34_right : Option (Grid 12) := box30129_4_gram34_rightRows.map Grid.ofRows
private theorem box30129_4_gram34_right_eq : splitChild? row30129Orientation.signs box30129_4_gram34_run0 0 0 4 5 (91174383340237) true = box30129_4_gram34_right := by decide +kernel

private def box30129_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram34_left.bind (run row30129Orientation.signs 7 0x86b5719575949854915465824251))).map Grid.toRows)
private def box30129_4_gram35_run0 : Option (Grid 12) := box30129_4_gram35_run0Rows.map Grid.ofRows
private theorem box30129_4_gram35_run0_eq : (box30129_4_gram34_left.bind (run row30129Orientation.signs 7 0x86b5719575949854915465824251)) = box30129_4_gram35_run0 := by decide +kernel

private theorem box30129_4_gram35_run : box30129_4_gram34_left.bind (run row30129Orientation.signs 7 0x86b5719575949854915465824251) = box30129_4_gram35_run0 :=
  box30129_4_gram35_run0_eq

private def box30129_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram35_run0 0 0 2 8 (-148674420408060) false).map Grid.toRows)
private def box30129_4_gram35_left : Option (Grid 12) := box30129_4_gram35_leftRows.map Grid.ofRows
private theorem box30129_4_gram35_left_eq : splitChild? row30129Orientation.signs box30129_4_gram35_run0 0 0 2 8 (-148674420408060) false = box30129_4_gram35_left := by decide +kernel

private def box30129_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram35_run0 0 0 2 8 (-148674420408060) true).map Grid.toRows)
private def box30129_4_gram35_right : Option (Grid 12) := box30129_4_gram35_rightRows.map Grid.ofRows
private theorem box30129_4_gram35_right_eq : splitChild? row30129Orientation.signs box30129_4_gram35_run0 0 0 2 8 (-148674420408060) true = box30129_4_gram35_right := by decide +kernel

private def box30129_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram35_left.bind (run row30129Orientation.signs 32 0x6073604260a1a07140716451a041704142b87195b465a465b265a1657564706365824062615260526451502161ba64b8b1a686b5a68576542154b1a2a682658261526142a6b864b842b886b56485b285b26565828652))).map Grid.toRows)
private def box30129_4_gram36_run0 : Option (Grid 12) := box30129_4_gram36_run0Rows.map Grid.ofRows
private theorem box30129_4_gram36_run0_eq : (box30129_4_gram35_left.bind (run row30129Orientation.signs 32 0x6073604260a1a07140716451a041704142b87195b465a465b265a1657564706365824062615260526451502161ba64b8b1a686b5a68576542154b1a2a682658261526142a6b864b842b886b56485b285b26565828652)) = box30129_4_gram36_run0 := by decide +kernel

private def box30129_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram36_run0.bind (run row30129Orientation.signs 11 0x6073604260a1a07140716451a041704142b87195b465))).map Grid.toRows)
private def box30129_4_gram36_run32 : Option (Grid 12) := box30129_4_gram36_run32Rows.map Grid.ofRows
private theorem box30129_4_gram36_run32_eq : (box30129_4_gram36_run0.bind (run row30129Orientation.signs 11 0x6073604260a1a07140716451a041704142b87195b465)) = box30129_4_gram36_run32 := by decide +kernel

private theorem box30129_4_gram36_run : box30129_4_gram35_left.bind (run row30129Orientation.signs 43 0x6073604260a1a07140716451a041704142b87195b465a465b265a1657564706365824062615260526451502161ba64b8b1a686b5a68576542154b1a2a682658261526142a6b864b842b886b56485b285b26565828652) = box30129_4_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x6073604260a1a07140716451a041704142b87195b465a465b265a1657564706365824062615260526451502161ba64b8b1a686b5a68576542154b1a2a682658261526142a6b864b842b886b56485b285b26565828652 box30129_4_gram36_run0_eq (box30129_4_gram36_run32_eq)

def box30129_4_gram36 : Tree 12 := .close 43 0x6073604260a1a07140716451a041704142b87195b465a465b265a1657564706365824062615260526451502161ba64b8b1a686b5a68576542154b1a2a682658261526142a6b864b842b886b56485b285b26565828652
private theorem box30129_4_gram36_checked : box30129_4_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram36_run (by decide +kernel)

private def box30129_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram35_right.bind (run row30129Orientation.signs 23 0x2170712072107254706360525021219476549254649296826582984242b8b49886b564b572a5b285b26565829842))).map Grid.toRows)
private def box30129_4_gram37_run0 : Option (Grid 12) := box30129_4_gram37_run0Rows.map Grid.ofRows
private theorem box30129_4_gram37_run0_eq : (box30129_4_gram35_right.bind (run row30129Orientation.signs 23 0x2170712072107254706360525021219476549254649296826582984242b8b49886b564b572a5b285b26565829842)) = box30129_4_gram37_run0 := by decide +kernel

private theorem box30129_4_gram37_run : box30129_4_gram35_right.bind (run row30129Orientation.signs 23 0x2170712072107254706360525021219476549254649296826582984242b8b49886b564b572a5b285b26565829842) = box30129_4_gram37_run0 :=
  box30129_4_gram37_run0_eq

def box30129_4_gram37 : Tree 12 := .close 23 0x2170712072107254706360525021219476549254649296826582984242b8b49886b564b572a5b285b26565829842
private theorem box30129_4_gram37_checked : box30129_4_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram37_run (by decide +kernel)

def box30129_4_gram35 : Tree 12 := .split 7 0x86b5719575949854915465824251 2 8 (-148674420408060) box30129_4_gram36 box30129_4_gram37
private theorem box30129_4_gram35_checked : box30129_4_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram35_run box30129_4_gram35_left_eq box30129_4_gram35_right_eq box30129_4_gram36_checked box30129_4_gram37_checked

private def box30129_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram34_right.bind (run row30129Orientation.signs 32 0x6073764260426451405164507230612070546054706340627642504240515041723060547063406250424051504160544062504240516054406250426032405150213210219472544062504260323120321042b8b29421943120321042b8b2942194765465823120321042b886b564b56485b265b2942154658242b886b572a5b485b2657594915465824251))).map Grid.toRows)
private def box30129_4_gram38_run0 : Option (Grid 12) := box30129_4_gram38_run0Rows.map Grid.ofRows
private theorem box30129_4_gram38_run0_eq : (box30129_4_gram34_right.bind (run row30129Orientation.signs 32 0x6073764260426451405164507230612070546054706340627642504240515041723060547063406250424051504160544062504240516054406250426032405150213210219472544062504260323120321042b8b29421943120321042b8b2942194765465823120321042b886b564b56485b265b2942154658242b886b572a5b485b2657594915465824251)) = box30129_4_gram38_run0 := by decide +kernel

private def box30129_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram38_run0.bind (run row30129Orientation.signs 32 0x60737642604264514051645072306120705460547063406276425042405150417230605470634062504240515041605440625042405160544062504260324051502132102194725440625042))).map Grid.toRows)
private def box30129_4_gram38_run32 : Option (Grid 12) := box30129_4_gram38_run32Rows.map Grid.ofRows
private theorem box30129_4_gram38_run32_eq : (box30129_4_gram38_run0.bind (run row30129Orientation.signs 32 0x60737642604264514051645072306120705460547063406276425042405150417230605470634062504240515041605440625042405160544062504260324051502132102194725440625042)) = box30129_4_gram38_run32 := by decide +kernel

private def box30129_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram38_run32.bind (run row30129Orientation.signs 6 0x607376426042645140516450))).map Grid.toRows)
private def box30129_4_gram38_run64 : Option (Grid 12) := box30129_4_gram38_run64Rows.map Grid.ofRows
private theorem box30129_4_gram38_run64_eq : (box30129_4_gram38_run32.bind (run row30129Orientation.signs 6 0x607376426042645140516450)) = box30129_4_gram38_run64 := by decide +kernel

private theorem box30129_4_gram38_run : box30129_4_gram34_right.bind (run row30129Orientation.signs 70 0x6073764260426451405164507230612070546054706340627642504240515041723060547063406250424051504160544062504240516054406250426032405150213210219472544062504260323120321042b8b29421943120321042b8b2942194765465823120321042b886b564b56485b265b2942154658242b886b572a5b485b2657594915465824251) = box30129_4_gram38_run64 :=
  run_from_eq row30129Orientation.signs 32 38 0x6073764260426451405164507230612070546054706340627642504240515041723060547063406250424051504160544062504240516054406250426032405150213210219472544062504260323120321042b8b29421943120321042b8b2942194765465823120321042b886b564b56485b265b2942154658242b886b572a5b485b2657594915465824251 box30129_4_gram38_run0_eq (run_from_eq row30129Orientation.signs 32 6 0x60737642604264514051645072306120705460547063406276425042405150417230605470634062504240515041605440625042405160544062504260324051502132102194725440625042 box30129_4_gram38_run32_eq (box30129_4_gram38_run64_eq))

def box30129_4_gram38 : Tree 12 := .close 70 0x6073764260426451405164507230612070546054706340627642504240515041723060547063406250424051504160544062504240516054406250426032405150213210219472544062504260323120321042b8b29421943120321042b8b2942194765465823120321042b886b564b56485b265b2942154658242b886b572a5b485b2657594915465824251
private theorem box30129_4_gram38_checked : box30129_4_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram38_run (by decide +kernel)

def box30129_4_gram34 : Tree 12 := .split 13 0x86b5658286b52194658264b842b886b5ba85b285a28565828652 4 5 (91174383340237) box30129_4_gram35 box30129_4_gram38
private theorem box30129_4_gram34_checked : box30129_4_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram34_run box30129_4_gram34_left_eq box30129_4_gram34_right_eq box30129_4_gram35_checked box30129_4_gram38_checked

def box30129_4_gram32 : Tree 12 := .split 5 0x4251219442b8b2656582 5 8 (-110410416425343) box30129_4_gram33 box30129_4_gram34
private theorem box30129_4_gram32_checked : box30129_4_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram32_run box30129_4_gram32_left_eq box30129_4_gram32_right_eq box30129_4_gram33_checked box30129_4_gram34_checked

def box30129_4_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-167661301163099) box30129_4_gram19 box30129_4_gram32
theorem box30129_4_gram18_checked : box30129_4_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram18_run box30129_4_gram18_left_eq box30129_4_gram18_right_eq box30129_4_gram19_checked box30129_4_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
