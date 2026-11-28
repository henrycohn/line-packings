module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_5_gram18_run0 : Option (Grid 12) := box30129_5_gram18_run0Rows.map Grid.ofRows
private theorem box30129_5_gram18_run0_eq : (box30129_5_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_5_gram18_run0 := by decide +kernel

private theorem box30129_5_gram18_run : box30129_5_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_5_gram18_run0 :=
  box30129_5_gram18_run0_eq

private def box30129_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram18_run0 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram18_left : Option (Grid 12) := box30129_5_gram18_leftRows.map Grid.ofRows
private theorem box30129_5_gram18_left_eq : splitChild? row30129Orientation.signs box30129_5_gram18_run0 0 0 2 8 (-168389833083593) false = box30129_5_gram18_left := by decide +kernel

private def box30129_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram18_run0 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram18_right : Option (Grid 12) := box30129_5_gram18_rightRows.map Grid.ofRows
private theorem box30129_5_gram18_right_eq : splitChild? row30129Orientation.signs box30129_5_gram18_run0 0 0 2 8 (-168389833083593) true = box30129_5_gram18_right := by decide +kernel

private theorem box30129_5_gram19_run : box30129_5_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram18_left

private def box30129_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram18_left 0 0 5 8 (-110639392171849) false).map Grid.toRows)
private def box30129_5_gram19_left : Option (Grid 12) := box30129_5_gram19_leftRows.map Grid.ofRows
private theorem box30129_5_gram19_left_eq : splitChild? row30129Orientation.signs box30129_5_gram18_left 0 0 5 8 (-110639392171849) false = box30129_5_gram19_left := by decide +kernel

private def box30129_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram18_left 0 0 5 8 (-110639392171849) true).map Grid.toRows)
private def box30129_5_gram19_right : Option (Grid 12) := box30129_5_gram19_rightRows.map Grid.ofRows
private theorem box30129_5_gram19_right_eq : splitChild? row30129Orientation.signs box30129_5_gram18_left 0 0 5 8 (-110639392171849) true = box30129_5_gram19_right := by decide +kernel

private def box30129_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram19_left.bind (run row30129Orientation.signs 32 0x6582615261ba64b8a6b586b5658286526142425185ba21baa6b864b8a2b842b8b2a886b5ba85a285b2656582865285ba86b5a1b5ba85b185b1946582865285bab5a8ba85b485))).map Grid.toRows)
private def box30129_5_gram20_run0 : Option (Grid 12) := box30129_5_gram20_run0Rows.map Grid.ofRows
private theorem box30129_5_gram20_run0_eq : (box30129_5_gram19_left.bind (run row30129Orientation.signs 32 0x6582615261ba64b8a6b586b5658286526142425185ba21baa6b864b8a2b842b8b2a886b5ba85a285b2656582865285ba86b5a1b5ba85b185b1946582865285bab5a8ba85b485)) = box30129_5_gram20_run0 := by decide +kernel

private def box30129_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram20_run0.bind (run row30129Orientation.signs 3 0x6582615261ba))).map Grid.toRows)
private def box30129_5_gram20_run32 : Option (Grid 12) := box30129_5_gram20_run32Rows.map Grid.ofRows
private theorem box30129_5_gram20_run32_eq : (box30129_5_gram20_run0.bind (run row30129Orientation.signs 3 0x6582615261ba)) = box30129_5_gram20_run32 := by decide +kernel

private theorem box30129_5_gram20_run : box30129_5_gram19_left.bind (run row30129Orientation.signs 35 0x6582615261ba64b8a6b586b5658286526142425185ba21baa6b864b8a2b842b8b2a886b5ba85a285b2656582865285ba86b5a1b5ba85b185b1946582865285bab5a8ba85b485) = box30129_5_gram20_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x6582615261ba64b8a6b586b5658286526142425185ba21baa6b864b8a2b842b8b2a886b5ba85a285b2656582865285ba86b5a1b5ba85b185b1946582865285bab5a8ba85b485 box30129_5_gram20_run0_eq (box30129_5_gram20_run32_eq)

private def box30129_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram20_run32 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box30129_5_gram20_left : Option (Grid 12) := box30129_5_gram20_leftRows.map Grid.ofRows
private theorem box30129_5_gram20_left_eq : splitChild? row30129Orientation.signs box30129_5_gram20_run32 0 0 4 5 (91944236588365) false = box30129_5_gram20_left := by decide +kernel

private def box30129_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram20_run32 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box30129_5_gram20_right : Option (Grid 12) := box30129_5_gram20_rightRows.map Grid.ofRows
private theorem box30129_5_gram20_right_eq : splitChild? row30129Orientation.signs box30129_5_gram20_run32 0 0 4 5 (91944236588365) true = box30129_5_gram20_right := by decide +kernel

private def box30129_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram20_left.bind (run row30129Orientation.signs 8 0x72647642645172a57564615264514251))).map Grid.toRows)
private def box30129_5_gram21_run0 : Option (Grid 12) := box30129_5_gram21_run0Rows.map Grid.ofRows
private theorem box30129_5_gram21_run0_eq : (box30129_5_gram20_left.bind (run row30129Orientation.signs 8 0x72647642645172a57564615264514251)) = box30129_5_gram21_run0 := by decide +kernel

private theorem box30129_5_gram21_run : box30129_5_gram20_left.bind (run row30129Orientation.signs 8 0x72647642645172a57564615264514251) = box30129_5_gram21_run0 :=
  box30129_5_gram21_run0_eq

private def box30129_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram21_run0 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram21_left : Option (Grid 12) := box30129_5_gram21_leftRows.map Grid.ofRows
private theorem box30129_5_gram21_left_eq : splitChild? row30129Orientation.signs box30129_5_gram21_run0 0 0 2 8 (-187197165831852) false = box30129_5_gram21_left := by decide +kernel

private def box30129_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram21_run0 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram21_right : Option (Grid 12) := box30129_5_gram21_rightRows.map Grid.ofRows
private theorem box30129_5_gram21_right_eq : splitChild? row30129Orientation.signs box30129_5_gram21_run0 0 0 2 8 (-187197165831852) true = box30129_5_gram21_right := by decide +kernel

private def box30129_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652))).map Grid.toRows)
private def box30129_5_gram22_run0 : Option (Grid 12) := box30129_5_gram22_run0Rows.map Grid.ofRows
private theorem box30129_5_gram22_run0_eq : (box30129_5_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652)) = box30129_5_gram22_run0 := by decide +kernel

private theorem box30129_5_gram22_run : box30129_5_gram21_left.bind (run row30129Orientation.signs 5 0x615261baa6b865b88652) = box30129_5_gram22_run0 :=
  box30129_5_gram22_run0_eq

def box30129_5_gram22 : Tree 12 := .close 5 0x615261baa6b865b88652
private theorem box30129_5_gram22_checked : box30129_5_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram22_run (by decide +kernel)

private def box30129_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram21_right.bind (run row30129Orientation.signs 27 0x506460546073706350b26582b06240626052764240815061502164b842b8b2a886b561b521b572a5a285b265b1658165756465828052))).map Grid.toRows)
private def box30129_5_gram23_run0 : Option (Grid 12) := box30129_5_gram23_run0Rows.map Grid.ofRows
private theorem box30129_5_gram23_run0_eq : (box30129_5_gram21_right.bind (run row30129Orientation.signs 27 0x506460546073706350b26582b06240626052764240815061502164b842b8b2a886b561b521b572a5a285b265b1658165756465828052)) = box30129_5_gram23_run0 := by decide +kernel

private theorem box30129_5_gram23_run : box30129_5_gram21_right.bind (run row30129Orientation.signs 27 0x506460546073706350b26582b06240626052764240815061502164b842b8b2a886b561b521b572a5a285b265b1658165756465828052) = box30129_5_gram23_run0 :=
  box30129_5_gram23_run0_eq

def box30129_5_gram23 : Tree 12 := .close 27 0x506460546073706350b26582b06240626052764240815061502164b842b8b2a886b561b521b572a5a285b265b1658165756465828052
private theorem box30129_5_gram23_checked : box30129_5_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram23_run (by decide +kernel)

def box30129_5_gram21 : Tree 12 := .split 8 0x72647642645172a57564615264514251 2 8 (-187197165831852) box30129_5_gram22 box30129_5_gram23
private theorem box30129_5_gram21_checked : box30129_5_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram21_run box30129_5_gram21_left_eq box30129_5_gram21_right_eq box30129_5_gram22_checked box30129_5_gram23_checked

private def box30129_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541))).map Grid.toRows)
private def box30129_5_gram24_run0 : Option (Grid 12) := box30129_5_gram24_run0Rows.map Grid.ofRows
private theorem box30129_5_gram24_run0_eq : (box30129_5_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541)) = box30129_5_gram24_run0 := by decide +kernel

private theorem box30129_5_gram24_run : box30129_5_gram20_right.bind (run row30129Orientation.signs 7 0x81b681b561b5b194915461526541) = box30129_5_gram24_run0 :=
  box30129_5_gram24_run0_eq

def box30129_5_gram24 : Tree 12 := .close 7 0x81b681b561b5b194915461526541
private theorem box30129_5_gram24_checked : box30129_5_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram24_run (by decide +kernel)

def box30129_5_gram20 : Tree 12 := .split 35 0x6582615261ba64b8a6b586b5658286526142425185ba21baa6b864b8a2b842b8b2a886b5ba85a285b2656582865285ba86b5a1b5ba85b185b1946582865285bab5a8ba85b485 4 5 (91944236588365) box30129_5_gram21 box30129_5_gram24
private theorem box30129_5_gram20_checked : box30129_5_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram20_run box30129_5_gram20_left_eq box30129_5_gram20_right_eq box30129_5_gram21_checked box30129_5_gram24_checked

private def box30129_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram19_right.bind (run row30129Orientation.signs 1 0xba85))).map Grid.toRows)
private def box30129_5_gram25_run0 : Option (Grid 12) := box30129_5_gram25_run0Rows.map Grid.ofRows
private theorem box30129_5_gram25_run0_eq : (box30129_5_gram19_right.bind (run row30129Orientation.signs 1 0xba85)) = box30129_5_gram25_run0 := by decide +kernel

private theorem box30129_5_gram25_run : box30129_5_gram19_right.bind (run row30129Orientation.signs 1 0xba85) = box30129_5_gram25_run0 :=
  box30129_5_gram25_run0_eq

private def box30129_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram25_run0 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box30129_5_gram25_left : Option (Grid 12) := box30129_5_gram25_leftRows.map Grid.ofRows
private theorem box30129_5_gram25_left_eq : splitChild? row30129Orientation.signs box30129_5_gram25_run0 0 0 4 5 (91944236588365) false = box30129_5_gram25_left := by decide +kernel

private def box30129_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram25_run0 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box30129_5_gram25_right : Option (Grid 12) := box30129_5_gram25_rightRows.map Grid.ofRows
private theorem box30129_5_gram25_right_eq : splitChild? row30129Orientation.signs box30129_5_gram25_run0 0 0 4 5 (91944236588365) true = box30129_5_gram25_right := by decide +kernel

private def box30129_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram25_left.bind (run row30129Orientation.signs 14 0x86b5658286b56582865286b5658286b56582865286b5915465828652))).map Grid.toRows)
private def box30129_5_gram26_run0 : Option (Grid 12) := box30129_5_gram26_run0Rows.map Grid.ofRows
private theorem box30129_5_gram26_run0_eq : (box30129_5_gram25_left.bind (run row30129Orientation.signs 14 0x86b5658286b56582865286b5658286b56582865286b5915465828652)) = box30129_5_gram26_run0 := by decide +kernel

private theorem box30129_5_gram26_run : box30129_5_gram25_left.bind (run row30129Orientation.signs 14 0x86b5658286b56582865286b5658286b56582865286b5915465828652) = box30129_5_gram26_run0 :=
  box30129_5_gram26_run0_eq

private def box30129_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram26_run0 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram26_left : Option (Grid 12) := box30129_5_gram26_leftRows.map Grid.ofRows
private theorem box30129_5_gram26_left_eq : splitChild? row30129Orientation.signs box30129_5_gram26_run0 0 0 2 8 (-187197165831852) false = box30129_5_gram26_left := by decide +kernel

private def box30129_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram26_run0 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram26_right : Option (Grid 12) := box30129_5_gram26_rightRows.map Grid.ofRows
private theorem box30129_5_gram26_right_eq : splitChild? row30129Orientation.signs box30129_5_gram26_run0 0 0 2 8 (-187197165831852) true = box30129_5_gram26_right := by decide +kernel

private def box30129_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram26_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_5_gram27_run0 : Option (Grid 12) := box30129_5_gram27_run0Rows.map Grid.ofRows
private theorem box30129_5_gram27_run0_eq : (box30129_5_gram26_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_5_gram27_run0 := by decide +kernel

private theorem box30129_5_gram27_run : box30129_5_gram26_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_5_gram27_run0 :=
  box30129_5_gram27_run0_eq

def box30129_5_gram27 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_5_gram27_checked : box30129_5_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram27_run (by decide +kernel)

private def box30129_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram26_right.bind (run row30129Orientation.signs 32 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8b1a6ba86b586b28686b5a685a285a465b194658285628652615261424251a6b864b8a2b8b28686b52194a68265828562865242b8b28686b56485b285a2856582))).map Grid.toRows)
private def box30129_5_gram28_run0 : Option (Grid 12) := box30129_5_gram28_run0Rows.map Grid.ofRows
private theorem box30129_5_gram28_run0_eq : (box30129_5_gram26_right.bind (run row30129Orientation.signs 32 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8b1a6ba86b586b28686b5a685a285a465b194658285628652615261424251a6b864b8a2b8b28686b52194a68265828562865242b8b28686b56485b285a2856582)) = box30129_5_gram28_run0 := by decide +kernel

private def box30129_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram28_run0.bind (run row30129Orientation.signs 18 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8))).map Grid.toRows)
private def box30129_5_gram28_run32 : Option (Grid 12) := box30129_5_gram28_run32Rows.map Grid.ofRows
private theorem box30129_5_gram28_run32_eq : (box30129_5_gram28_run0.bind (run row30129Orientation.signs 18 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8)) = box30129_5_gram28_run32 := by decide +kernel

private theorem box30129_5_gram28_run : box30129_5_gram26_right.bind (run row30129Orientation.signs 50 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8b1a6ba86b586b28686b5a685a285a465b194658285628652615261424251a6b864b8a2b8b28686b52194a68265828562865242b8b28686b56485b285a2856582) = box30129_5_gram28_run32 :=
  run_from_eq row30129Orientation.signs 32 18 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8b1a6ba86b586b28686b5a685a285a465b194658285628652615261424251a6b864b8a2b8b28686b52194a68265828562865242b8b28686b56485b285a2856582 box30129_5_gram28_run0_eq (box30129_5_gram28_run32_eq)

def box30129_5_gram28 : Tree 12 := .close 50 0xb1a6ba8686b5b195a685a165b594b194b4926582856286526152b45161baa6b8b2a842a8b1a6ba86b586b28686b5a685a285a465b194658285628652615261424251a6b864b8a2b8b28686b52194a68265828562865242b8b28686b56485b285a2856582
private theorem box30129_5_gram28_checked : box30129_5_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram28_run (by decide +kernel)

def box30129_5_gram26 : Tree 12 := .split 14 0x86b5658286b56582865286b5658286b56582865286b5915465828652 2 8 (-187197165831852) box30129_5_gram27 box30129_5_gram28
private theorem box30129_5_gram26_checked : box30129_5_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram26_run box30129_5_gram26_left_eq box30129_5_gram26_right_eq box30129_5_gram27_checked box30129_5_gram28_checked

private def box30129_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram25_right.bind (run row30129Orientation.signs 8 0xa6b8b194865286b5b485915465828652))).map Grid.toRows)
private def box30129_5_gram29_run0 : Option (Grid 12) := box30129_5_gram29_run0Rows.map Grid.ofRows
private theorem box30129_5_gram29_run0_eq : (box30129_5_gram25_right.bind (run row30129Orientation.signs 8 0xa6b8b194865286b5b485915465828652)) = box30129_5_gram29_run0 := by decide +kernel

private theorem box30129_5_gram29_run : box30129_5_gram25_right.bind (run row30129Orientation.signs 8 0xa6b8b194865286b5b485915465828652) = box30129_5_gram29_run0 :=
  box30129_5_gram29_run0_eq

private def box30129_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram29_run0 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram29_left : Option (Grid 12) := box30129_5_gram29_leftRows.map Grid.ofRows
private theorem box30129_5_gram29_left_eq : splitChild? row30129Orientation.signs box30129_5_gram29_run0 0 0 2 8 (-187197165831852) false = box30129_5_gram29_left := by decide +kernel

private def box30129_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram29_run0 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram29_right : Option (Grid 12) := box30129_5_gram29_rightRows.map Grid.ofRows
private theorem box30129_5_gram29_right_eq : splitChild? row30129Orientation.signs box30129_5_gram29_run0 0 0 2 8 (-187197165831852) true = box30129_5_gram29_right := by decide +kernel

private def box30129_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram29_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_5_gram30_run0 : Option (Grid 12) := box30129_5_gram30_run0Rows.map Grid.ofRows
private theorem box30129_5_gram30_run0_eq : (box30129_5_gram29_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_5_gram30_run0 := by decide +kernel

private theorem box30129_5_gram30_run : box30129_5_gram29_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_5_gram30_run0 :=
  box30129_5_gram30_run0_eq

def box30129_5_gram30 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_5_gram30_checked : box30129_5_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram30_run (by decide +kernel)

private def box30129_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram29_right.bind (run row30129Orientation.signs 25 0xb564b5615461b4516451654161ba64b8b1a686b5b185a6826582865261526142425121ba64b842b8b28686b5b285a2856582))).map Grid.toRows)
private def box30129_5_gram31_run0 : Option (Grid 12) := box30129_5_gram31_run0Rows.map Grid.ofRows
private theorem box30129_5_gram31_run0_eq : (box30129_5_gram29_right.bind (run row30129Orientation.signs 25 0xb564b5615461b4516451654161ba64b8b1a686b5b185a6826582865261526142425121ba64b842b8b28686b5b285a2856582)) = box30129_5_gram31_run0 := by decide +kernel

private theorem box30129_5_gram31_run : box30129_5_gram29_right.bind (run row30129Orientation.signs 25 0xb564b5615461b4516451654161ba64b8b1a686b5b185a6826582865261526142425121ba64b842b8b28686b5b285a2856582) = box30129_5_gram31_run0 :=
  box30129_5_gram31_run0_eq

def box30129_5_gram31 : Tree 12 := .close 25 0xb564b5615461b4516451654161ba64b8b1a686b5b185a6826582865261526142425121ba64b842b8b28686b5b285a2856582
private theorem box30129_5_gram31_checked : box30129_5_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram31_run (by decide +kernel)

def box30129_5_gram29 : Tree 12 := .split 8 0xa6b8b194865286b5b485915465828652 2 8 (-187197165831852) box30129_5_gram30 box30129_5_gram31
private theorem box30129_5_gram29_checked : box30129_5_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram29_run box30129_5_gram29_left_eq box30129_5_gram29_right_eq box30129_5_gram30_checked box30129_5_gram31_checked

def box30129_5_gram25 : Tree 12 := .split 1 0xba85 4 5 (91944236588365) box30129_5_gram26 box30129_5_gram29
private theorem box30129_5_gram25_checked : box30129_5_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram25_run box30129_5_gram25_left_eq box30129_5_gram25_right_eq box30129_5_gram26_checked box30129_5_gram29_checked

def box30129_5_gram19 : Tree 12 := .split 0 0x0 5 8 (-110639392171849) box30129_5_gram20 box30129_5_gram25
private theorem box30129_5_gram19_checked : box30129_5_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram19_run box30129_5_gram19_left_eq box30129_5_gram19_right_eq box30129_5_gram20_checked box30129_5_gram25_checked

private def box30129_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582))).map Grid.toRows)
private def box30129_5_gram32_run0 : Option (Grid 12) := box30129_5_gram32_run0Rows.map Grid.ofRows
private theorem box30129_5_gram32_run0_eq : (box30129_5_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582)) = box30129_5_gram32_run0 := by decide +kernel

private theorem box30129_5_gram32_run : box30129_5_gram18_right.bind (run row30129Orientation.signs 5 0x4251219442b8b2656582) = box30129_5_gram32_run0 :=
  box30129_5_gram32_run0_eq

private def box30129_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram32_run0 0 0 5 8 (-110639392171849) false).map Grid.toRows)
private def box30129_5_gram32_left : Option (Grid 12) := box30129_5_gram32_leftRows.map Grid.ofRows
private theorem box30129_5_gram32_left_eq : splitChild? row30129Orientation.signs box30129_5_gram32_run0 0 0 5 8 (-110639392171849) false = box30129_5_gram32_left := by decide +kernel

private def box30129_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram32_run0 0 0 5 8 (-110639392171849) true).map Grid.toRows)
private def box30129_5_gram32_right : Option (Grid 12) := box30129_5_gram32_rightRows.map Grid.ofRows
private theorem box30129_5_gram32_right_eq : splitChild? row30129Orientation.signs box30129_5_gram32_run0 0 0 5 8 (-110639392171849) true = box30129_5_gram32_right := by decide +kernel

private def box30129_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram32_left.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba64b886b521b5ba85b2652194658285ba42b886b5ba85b2656582b2514251312085ba86b5ba85a285b1942194658285ba42b8b5a8b2a87598ba85b485a285b185))).map Grid.toRows)
private def box30129_5_gram33_run0 : Option (Grid 12) := box30129_5_gram33_run0Rows.map Grid.ofRows
private theorem box30129_5_gram33_run0_eq : (box30129_5_gram32_left.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba64b886b521b5ba85b2652194658285ba42b886b5ba85b2656582b2514251312085ba86b5ba85a285b1942194658285ba42b8b5a8b2a87598ba85b485a285b185)) = box30129_5_gram33_run0 := by decide +kernel

private def box30129_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram33_run0.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba))).map Grid.toRows)
private def box30129_5_gram33_run32 : Option (Grid 12) := box30129_5_gram33_run32Rows.map Grid.ofRows
private theorem box30129_5_gram33_run32_eq : (box30129_5_gram33_run0.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba)) = box30129_5_gram33_run32 := by decide +kernel

private def box30129_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram33_run32.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265))).map Grid.toRows)
private def box30129_5_gram33_run64 : Option (Grid 12) := box30129_5_gram33_run64Rows.map Grid.ofRows
private theorem box30129_5_gram33_run64_eq : (box30129_5_gram33_run32.bind (run row30129Orientation.signs 32 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265)) = box30129_5_gram33_run64 := by decide +kernel

private def box30129_5_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram33_run64.bind (run row30129Orientation.signs 13 0x74212170745075407120721042b872a571957163706340626152))).map Grid.toRows)
private def box30129_5_gram33_run96 : Option (Grid 12) := box30129_5_gram33_run96Rows.map Grid.ofRows
private theorem box30129_5_gram33_run96_eq : (box30129_5_gram33_run64.bind (run row30129Orientation.signs 13 0x74212170745075407120721042b872a571957163706340626152)) = box30129_5_gram33_run96 := by decide +kernel

private theorem box30129_5_gram33_run : box30129_5_gram32_left.bind (run row30129Orientation.signs 109 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba64b886b521b5ba85b2652194658285ba42b886b5ba85b2656582b2514251312085ba86b5ba85a285b1942194658285ba42b8b5a8b2a87598ba85b485a285b185) = box30129_5_gram33_run96 :=
  run_from_eq row30129Orientation.signs 32 77 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba64b886b521b5ba85b2652194658285ba42b886b5ba85b2656582b2514251312085ba86b5ba85a285b1942194658285ba42b8b5a8b2a87598ba85b485a285b185 box30129_5_gram33_run0_eq (run_from_eq row30129Orientation.signs 32 45 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba box30129_5_gram33_run32_eq (run_from_eq row30129Orientation.signs 32 13 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265 box30129_5_gram33_run64_eq (box30129_5_gram33_run96_eq)))

def box30129_5_gram33 : Tree 12 := .close 109 0x74212170745075407120721042b872a5719571637063406261526052405276427542504250b13120321061b521b572a57195a285b265b165b065756472646582b0624062615260527642504250b16451b251723042b886b5b265b16570636582b06240626152b052764260326451b251502172303120321085ba61ba42b8a6b586b564b5a1b521b572a5ba85b2657654658261523120321085ba64b886b521b5ba85b2652194658285ba42b886b5ba85b2656582b2514251312085ba86b5ba85a285b1942194658285ba42b8b5a8b2a87598ba85b485a285b185
private theorem box30129_5_gram33_checked : box30129_5_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram33_run (by decide +kernel)

private def box30129_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram32_right.bind (run row30129Orientation.signs 7 0x219464b842b8ba85b285b1858652))).map Grid.toRows)
private def box30129_5_gram34_run0 : Option (Grid 12) := box30129_5_gram34_run0Rows.map Grid.ofRows
private theorem box30129_5_gram34_run0_eq : (box30129_5_gram32_right.bind (run row30129Orientation.signs 7 0x219464b842b8ba85b285b1858652)) = box30129_5_gram34_run0 := by decide +kernel

private theorem box30129_5_gram34_run : box30129_5_gram32_right.bind (run row30129Orientation.signs 7 0x219464b842b8ba85b285b1858652) = box30129_5_gram34_run0 :=
  box30129_5_gram34_run0_eq

private def box30129_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram34_run0 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box30129_5_gram34_left : Option (Grid 12) := box30129_5_gram34_leftRows.map Grid.ofRows
private theorem box30129_5_gram34_left_eq : splitChild? row30129Orientation.signs box30129_5_gram34_run0 0 0 4 5 (91944236588365) false = box30129_5_gram34_left := by decide +kernel

private def box30129_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram34_run0 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box30129_5_gram34_right : Option (Grid 12) := box30129_5_gram34_rightRows.map Grid.ofRows
private theorem box30129_5_gram34_right_eq : splitChild? row30129Orientation.signs box30129_5_gram34_run0 0 0 4 5 (91944236588365) true = box30129_5_gram34_right := by decide +kernel

private def box30129_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram34_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5719575949854915465824251))).map Grid.toRows)
private def box30129_5_gram35_run0 : Option (Grid 12) := box30129_5_gram35_run0Rows.map Grid.ofRows
private theorem box30129_5_gram35_run0_eq : (box30129_5_gram34_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5719575949854915465824251)) = box30129_5_gram35_run0 := by decide +kernel

private theorem box30129_5_gram35_run : box30129_5_gram34_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5719575949854915465824251) = box30129_5_gram35_run0 :=
  box30129_5_gram35_run0_eq

private def box30129_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram35_run0 0 0 2 8 (-149582500335334) false).map Grid.toRows)
private def box30129_5_gram35_left : Option (Grid 12) := box30129_5_gram35_leftRows.map Grid.ofRows
private theorem box30129_5_gram35_left_eq : splitChild? row30129Orientation.signs box30129_5_gram35_run0 0 0 2 8 (-149582500335334) false = box30129_5_gram35_left := by decide +kernel

private def box30129_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram35_run0 0 0 2 8 (-149582500335334) true).map Grid.toRows)
private def box30129_5_gram35_right : Option (Grid 12) := box30129_5_gram35_rightRows.map Grid.ofRows
private theorem box30129_5_gram35_right_eq : splitChild? row30129Orientation.signs box30129_5_gram35_run0 0 0 2 8 (-149582500335334) true = box30129_5_gram35_right := by decide +kernel

private def box30129_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram35_left.bind (run row30129Orientation.signs 32 0x10b8b165b0658065b1945074b0546054607370636582b0624062805260524052506150416085b4658164765461548062406281526152805260526451502161ba64b8b1a686b52154a682658261526142a6b864b842b886b5b285a285b26565828652))).map Grid.toRows)
private def box30129_5_gram36_run0 : Option (Grid 12) := box30129_5_gram36_run0Rows.map Grid.ofRows
private theorem box30129_5_gram36_run0_eq : (box30129_5_gram35_left.bind (run row30129Orientation.signs 32 0x10b8b165b0658065b1945074b0546054607370636582b0624062805260524052506150416085b4658164765461548062406281526152805260526451502161ba64b8b1a686b52154a682658261526142a6b864b842b886b5b285a285b26565828652)) = box30129_5_gram36_run0 := by decide +kernel

private def box30129_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram36_run0.bind (run row30129Orientation.signs 17 0x10b8b165b0658065b1945074b0546054607370636582b06240628052605240525061))).map Grid.toRows)
private def box30129_5_gram36_run32 : Option (Grid 12) := box30129_5_gram36_run32Rows.map Grid.ofRows
private theorem box30129_5_gram36_run32_eq : (box30129_5_gram36_run0.bind (run row30129Orientation.signs 17 0x10b8b165b0658065b1945074b0546054607370636582b06240628052605240525061)) = box30129_5_gram36_run32 := by decide +kernel

private theorem box30129_5_gram36_run : box30129_5_gram35_left.bind (run row30129Orientation.signs 49 0x10b8b165b0658065b1945074b0546054607370636582b0624062805260524052506150416085b4658164765461548062406281526152805260526451502161ba64b8b1a686b52154a682658261526142a6b864b842b886b5b285a285b26565828652) = box30129_5_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 17 0x10b8b165b0658065b1945074b0546054607370636582b0624062805260524052506150416085b4658164765461548062406281526152805260526451502161ba64b8b1a686b52154a682658261526142a6b864b842b886b5b285a285b26565828652 box30129_5_gram36_run0_eq (box30129_5_gram36_run32_eq)

def box30129_5_gram36 : Tree 12 := .close 49 0x10b8b165b0658065b1945074b0546054607370636582b0624062805260524052506150416085b4658164765461548062406281526152805260526451502161ba64b8b1a686b52154a682658261526142a6b864b842b886b5b285a285b26565828652
private theorem box30129_5_gram36_checked : box30129_5_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram36_run (by decide +kernel)

private def box30129_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram35_right.bind (run row30129Orientation.signs 32 0x607360424071645170417120721064b87063b4824062615260526142502142b8b49864b56485b265b29476542154649296826582984242b886b564b572a5b285a285b2656582))).map Grid.toRows)
private def box30129_5_gram37_run0 : Option (Grid 12) := box30129_5_gram37_run0Rows.map Grid.ofRows
private theorem box30129_5_gram37_run0_eq : (box30129_5_gram35_right.bind (run row30129Orientation.signs 32 0x607360424071645170417120721064b87063b4824062615260526142502142b8b49864b56485b265b29476542154649296826582984242b886b564b572a5b285a285b2656582)) = box30129_5_gram37_run0 := by decide +kernel

private def box30129_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram37_run0.bind (run row30129Orientation.signs 3 0x607360424071))).map Grid.toRows)
private def box30129_5_gram37_run32 : Option (Grid 12) := box30129_5_gram37_run32Rows.map Grid.ofRows
private theorem box30129_5_gram37_run32_eq : (box30129_5_gram37_run0.bind (run row30129Orientation.signs 3 0x607360424071)) = box30129_5_gram37_run32 := by decide +kernel

private theorem box30129_5_gram37_run : box30129_5_gram35_right.bind (run row30129Orientation.signs 35 0x607360424071645170417120721064b87063b4824062615260526142502142b8b49864b56485b265b29476542154649296826582984242b886b564b572a5b285a285b2656582) = box30129_5_gram37_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x607360424071645170417120721064b87063b4824062615260526142502142b8b49864b56485b265b29476542154649296826582984242b886b564b572a5b285a285b2656582 box30129_5_gram37_run0_eq (box30129_5_gram37_run32_eq)

def box30129_5_gram37 : Tree 12 := .close 35 0x607360424071645170417120721064b87063b4824062615260526142502142b8b49864b56485b265b29476542154649296826582984242b886b564b572a5b285a285b2656582
private theorem box30129_5_gram37_checked : box30129_5_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram37_run (by decide +kernel)

def box30129_5_gram35 : Tree 12 := .split 11 0x86b5658286b5658286b5719575949854915465824251 2 8 (-149582500335334) box30129_5_gram36 box30129_5_gram37
private theorem box30129_5_gram35_checked : box30129_5_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram35_run box30129_5_gram35_left_eq box30129_5_gram35_right_eq box30129_5_gram36_checked box30129_5_gram37_checked

private def box30129_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram34_right.bind (run row30129Orientation.signs 22 0x42b8b294219442b8b29442b886b5b2946582615242b886b564b5b265658286b581b5b485b194915465824251))).map Grid.toRows)
private def box30129_5_gram38_run0 : Option (Grid 12) := box30129_5_gram38_run0Rows.map Grid.ofRows
private theorem box30129_5_gram38_run0_eq : (box30129_5_gram34_right.bind (run row30129Orientation.signs 22 0x42b8b294219442b8b29442b886b5b2946582615242b886b564b5b265658286b581b5b485b194915465824251)) = box30129_5_gram38_run0 := by decide +kernel

private theorem box30129_5_gram38_run : box30129_5_gram34_right.bind (run row30129Orientation.signs 22 0x42b8b294219442b8b29442b886b5b2946582615242b886b564b5b265658286b581b5b485b194915465824251) = box30129_5_gram38_run0 :=
  box30129_5_gram38_run0_eq

private def box30129_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram38_run0 0 0 2 8 (-149582500335334) false).map Grid.toRows)
private def box30129_5_gram38_left : Option (Grid 12) := box30129_5_gram38_leftRows.map Grid.ofRows
private theorem box30129_5_gram38_left_eq : splitChild? row30129Orientation.signs box30129_5_gram38_run0 0 0 2 8 (-149582500335334) false = box30129_5_gram38_left := by decide +kernel

private def box30129_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram38_run0 0 0 2 8 (-149582500335334) true).map Grid.toRows)
private def box30129_5_gram38_right : Option (Grid 12) := box30129_5_gram38_rightRows.map Grid.ofRows
private theorem box30129_5_gram38_right_eq : splitChild? row30129Orientation.signs box30129_5_gram38_run0 0 0 2 8 (-149582500335334) true = box30129_5_gram38_right := by decide +kernel

private def box30129_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram38_left.bind (run row30129Orientation.signs 17 0x81b661b5b165b194816465826152645161baa6b864b886b5a685a682658286526142))).map Grid.toRows)
private def box30129_5_gram39_run0 : Option (Grid 12) := box30129_5_gram39_run0Rows.map Grid.ofRows
private theorem box30129_5_gram39_run0_eq : (box30129_5_gram38_left.bind (run row30129Orientation.signs 17 0x81b661b5b165b194816465826152645161baa6b864b886b5a685a682658286526142)) = box30129_5_gram39_run0 := by decide +kernel

private theorem box30129_5_gram39_run : box30129_5_gram38_left.bind (run row30129Orientation.signs 17 0x81b661b5b165b194816465826152645161baa6b864b886b5a685a682658286526142) = box30129_5_gram39_run0 :=
  box30129_5_gram39_run0_eq

def box30129_5_gram39 : Tree 12 := .close 17 0x81b661b5b165b194816465826152645161baa6b864b886b5a685a682658286526142
private theorem box30129_5_gram39_checked : box30129_5_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram39_run (by decide +kernel)

private def box30129_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram38_right.bind (run row30129Orientation.signs 17 0xb564b562645164b886b564b5b2846582b4826152614242b886b564b5b26521946582))).map Grid.toRows)
private def box30129_5_gram40_run0 : Option (Grid 12) := box30129_5_gram40_run0Rows.map Grid.ofRows
private theorem box30129_5_gram40_run0_eq : (box30129_5_gram38_right.bind (run row30129Orientation.signs 17 0xb564b562645164b886b564b5b2846582b4826152614242b886b564b5b26521946582)) = box30129_5_gram40_run0 := by decide +kernel

private theorem box30129_5_gram40_run : box30129_5_gram38_right.bind (run row30129Orientation.signs 17 0xb564b562645164b886b564b5b2846582b4826152614242b886b564b5b26521946582) = box30129_5_gram40_run0 :=
  box30129_5_gram40_run0_eq

def box30129_5_gram40 : Tree 12 := .close 17 0xb564b562645164b886b564b5b2846582b4826152614242b886b564b5b26521946582
private theorem box30129_5_gram40_checked : box30129_5_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram40_run (by decide +kernel)

def box30129_5_gram38 : Tree 12 := .split 22 0x42b8b294219442b8b29442b886b5b2946582615242b886b564b5b265658286b581b5b485b194915465824251 2 8 (-149582500335334) box30129_5_gram39 box30129_5_gram40
private theorem box30129_5_gram38_checked : box30129_5_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram38_run box30129_5_gram38_left_eq box30129_5_gram38_right_eq box30129_5_gram39_checked box30129_5_gram40_checked

def box30129_5_gram34 : Tree 12 := .split 7 0x219464b842b8ba85b285b1858652 4 5 (91944236588365) box30129_5_gram35 box30129_5_gram38
private theorem box30129_5_gram34_checked : box30129_5_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram34_run box30129_5_gram34_left_eq box30129_5_gram34_right_eq box30129_5_gram35_checked box30129_5_gram38_checked

def box30129_5_gram32 : Tree 12 := .split 5 0x4251219442b8b2656582 5 8 (-110639392171849) box30129_5_gram33 box30129_5_gram34
private theorem box30129_5_gram32_checked : box30129_5_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram32_run box30129_5_gram32_left_eq box30129_5_gram32_right_eq box30129_5_gram33_checked box30129_5_gram34_checked

def box30129_5_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-168389833083593) box30129_5_gram19 box30129_5_gram32
theorem box30129_5_gram18_checked : box30129_5_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram18_run box30129_5_gram18_left_eq box30129_5_gram18_right_eq box30129_5_gram19_checked box30129_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
