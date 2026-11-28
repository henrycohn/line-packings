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
private def box30129_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_9_gram18_run0 : Option (Grid 12) := box30129_9_gram18_run0Rows.map Grid.ofRows
private theorem box30129_9_gram18_run0_eq : (box30129_9_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_9_gram18_run0 := by decide +kernel

private theorem box30129_9_gram18_run : box30129_9_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_9_gram18_run0 :=
  box30129_9_gram18_run0_eq

private def box30129_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_run0 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram18_left : Option (Grid 12) := box30129_9_gram18_leftRows.map Grid.ofRows
private theorem box30129_9_gram18_left_eq : splitChild? row30129Orientation.signs box30129_9_gram18_run0 0 0 2 8 (-171375553287005) false = box30129_9_gram18_left := by decide +kernel

private def box30129_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_run0 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram18_right : Option (Grid 12) := box30129_9_gram18_rightRows.map Grid.ofRows
private theorem box30129_9_gram18_right_eq : splitChild? row30129Orientation.signs box30129_9_gram18_run0 0 0 2 8 (-171375553287005) true = box30129_9_gram18_right := by decide +kernel

private theorem box30129_9_gram19_run : box30129_9_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram18_left

private def box30129_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_left 0 0 5 8 (-111497408321091) false).map Grid.toRows)
private def box30129_9_gram19_left : Option (Grid 12) := box30129_9_gram19_leftRows.map Grid.ofRows
private theorem box30129_9_gram19_left_eq : splitChild? row30129Orientation.signs box30129_9_gram18_left 0 0 5 8 (-111497408321091) false = box30129_9_gram19_left := by decide +kernel

private def box30129_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_left 0 0 5 8 (-111497408321091) true).map Grid.toRows)
private def box30129_9_gram19_right : Option (Grid 12) := box30129_9_gram19_rightRows.map Grid.ofRows
private theorem box30129_9_gram19_right_eq : splitChild? row30129Orientation.signs box30129_9_gram18_left 0 0 5 8 (-111497408321091) true = box30129_9_gram19_right := by decide +kernel

private def box30129_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram19_left.bind (run row30129Orientation.signs 32 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a052805250814081502185bab2a886b581b521b5b26565828652805221ba64b8a2b886b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_9_gram20_run0 : Option (Grid 12) := box30129_9_gram20_run0Rows.map Grid.ofRows
private theorem box30129_9_gram20_run0_eq : (box30129_9_gram19_left.bind (run row30129Orientation.signs 32 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a052805250814081502185bab2a886b581b521b5b26565828652805221ba64b8a2b886b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185)) = box30129_9_gram20_run0 := by decide +kernel

private def box30129_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram20_run0.bind (run row30129Orientation.signs 32 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a0528052))).map Grid.toRows)
private def box30129_9_gram20_run32 : Option (Grid 12) := box30129_9_gram20_run32Rows.map Grid.ofRows
private theorem box30129_9_gram20_run32_eq : (box30129_9_gram20_run0.bind (run row30129Orientation.signs 32 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a0528052)) = box30129_9_gram20_run32 := by decide +kernel

private def box30129_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram20_run32.bind (run row30129Orientation.signs 7 0xa086a685a08560858562805286b1))).map Grid.toRows)
private def box30129_9_gram20_run64 : Option (Grid 12) := box30129_9_gram20_run64Rows.map Grid.ofRows
private theorem box30129_9_gram20_run64_eq : (box30129_9_gram20_run32.bind (run row30129Orientation.signs 7 0xa086a685a08560858562805286b1)) = box30129_9_gram20_run64 := by decide +kernel

private theorem box30129_9_gram20_run : box30129_9_gram19_left.bind (run row30129Orientation.signs 71 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a052805250814081502185bab2a886b581b521b5b26565828652805221ba64b8a2b886b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185) = box30129_9_gram20_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a052805250814081502185bab2a886b581b521b5b26565828652805221ba64b8a2b886b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185 box30129_9_gram20_run0_eq (run_from_eq row30129Orientation.signs 32 7 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a0528052 box30129_9_gram20_run32_eq (box30129_9_gram20_run64_eq))

def box30129_9_gram20 : Tree 12 := .close 71 0xa086a685a08560858562805286b180b150b1b081b0516120b0a8b1a6a6b5a0b5ba85b0628062805260a1a0815081502185ba61baa6b8a6b586b5a1b521b5ba85b2656054658286526152a052805250814081502185bab2a886b581b521b5b26565828652805221ba64b8a2b886b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185
private theorem box30129_9_gram20_checked : box30129_9_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram20_run (by decide +kernel)

private def box30129_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram19_right.bind (run row30129Orientation.signs 4 0xba85b18565828652))).map Grid.toRows)
private def box30129_9_gram21_run0 : Option (Grid 12) := box30129_9_gram21_run0Rows.map Grid.ofRows
private theorem box30129_9_gram21_run0_eq : (box30129_9_gram19_right.bind (run row30129Orientation.signs 4 0xba85b18565828652)) = box30129_9_gram21_run0 := by decide +kernel

private theorem box30129_9_gram21_run : box30129_9_gram19_right.bind (run row30129Orientation.signs 4 0xba85b18565828652) = box30129_9_gram21_run0 :=
  box30129_9_gram21_run0_eq

private def box30129_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram21_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram21_left : Option (Grid 12) := box30129_9_gram21_leftRows.map Grid.ofRows
private theorem box30129_9_gram21_left_eq : splitChild? row30129Orientation.signs box30129_9_gram21_run0 0 0 4 5 (94644550425807) false = box30129_9_gram21_left := by decide +kernel

private def box30129_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram21_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram21_right : Option (Grid 12) := box30129_9_gram21_rightRows.map Grid.ofRows
private theorem box30129_9_gram21_right_eq : splitChild? row30129Orientation.signs box30129_9_gram21_run0 0 0 4 5 (94644550425807) true = box30129_9_gram21_right := by decide +kernel

private theorem box30129_9_gram22_run : box30129_9_gram21_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram21_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram21_left

private def box30129_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram21_left 0 0 2 8 (-189428897747423) false).map Grid.toRows)
private def box30129_9_gram22_left : Option (Grid 12) := box30129_9_gram22_leftRows.map Grid.ofRows
private theorem box30129_9_gram22_left_eq : splitChild? row30129Orientation.signs box30129_9_gram21_left 0 0 2 8 (-189428897747423) false = box30129_9_gram22_left := by decide +kernel

private def box30129_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram21_left 0 0 2 8 (-189428897747423) true).map Grid.toRows)
private def box30129_9_gram22_right : Option (Grid 12) := box30129_9_gram22_rightRows.map Grid.ofRows
private theorem box30129_9_gram22_right_eq : splitChild? row30129Orientation.signs box30129_9_gram21_left 0 0 2 8 (-189428897747423) true = box30129_9_gram22_right := by decide +kernel

private def box30129_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram22_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652))).map Grid.toRows)
private def box30129_9_gram23_run0 : Option (Grid 12) := box30129_9_gram23_run0Rows.map Grid.ofRows
private theorem box30129_9_gram23_run0_eq : (box30129_9_gram22_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652)) = box30129_9_gram23_run0 := by decide +kernel

private theorem box30129_9_gram23_run : box30129_9_gram22_left.bind (run row30129Orientation.signs 13 0x865265b8b5a886b565828562865286b56582856286b565828652) = box30129_9_gram23_run0 :=
  box30129_9_gram23_run0_eq

def box30129_9_gram23 : Tree 12 := .close 13 0x865265b8b5a886b565828562865286b56582856286b565828652
private theorem box30129_9_gram23_checked : box30129_9_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram23_run (by decide +kernel)

private def box30129_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram22_right.bind (run row30129Orientation.signs 22 0x8652a6b864b886b5a6856582865286b565828652425186b521946582865242b8b2a8a6b586b5a285b2656582))).map Grid.toRows)
private def box30129_9_gram24_run0 : Option (Grid 12) := box30129_9_gram24_run0Rows.map Grid.ofRows
private theorem box30129_9_gram24_run0_eq : (box30129_9_gram22_right.bind (run row30129Orientation.signs 22 0x8652a6b864b886b5a6856582865286b565828652425186b521946582865242b8b2a8a6b586b5a285b2656582)) = box30129_9_gram24_run0 := by decide +kernel

private theorem box30129_9_gram24_run : box30129_9_gram22_right.bind (run row30129Orientation.signs 22 0x8652a6b864b886b5a6856582865286b565828652425186b521946582865242b8b2a8a6b586b5a285b2656582) = box30129_9_gram24_run0 :=
  box30129_9_gram24_run0_eq

private def box30129_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram24_run0 0 0 5 8 (-97851727768929) false).map Grid.toRows)
private def box30129_9_gram24_left : Option (Grid 12) := box30129_9_gram24_leftRows.map Grid.ofRows
private theorem box30129_9_gram24_left_eq : splitChild? row30129Orientation.signs box30129_9_gram24_run0 0 0 5 8 (-97851727768929) false = box30129_9_gram24_left := by decide +kernel

private def box30129_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram24_run0 0 0 5 8 (-97851727768929) true).map Grid.toRows)
private def box30129_9_gram24_right : Option (Grid 12) := box30129_9_gram24_rightRows.map Grid.ofRows
private theorem box30129_9_gram24_right_eq : splitChild? row30129Orientation.signs box30129_9_gram24_run0 0 0 5 8 (-97851727768929) true = box30129_9_gram24_right := by decide +kernel

private def box30129_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram24_left.bind (run row30129Orientation.signs 32 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5ba85a685b465a16575a471a4b1947264658286526152645161ba64b8a2b842b8b5a8b2a8b1a6b28686b572a5ba85a685b485a285a46575a47654658261526142))).map Grid.toRows)
private def box30129_9_gram25_run0 : Option (Grid 12) := box30129_9_gram25_run0Rows.map Grid.ofRows
private theorem box30129_9_gram25_run0_eq : (box30129_9_gram24_left.bind (run row30129Orientation.signs 32 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5ba85a685b465a16575a471a4b1947264658286526152645161ba64b8a2b842b8b5a8b2a8b1a6b28686b572a5ba85a685b485a285a46575a47654658261526142)) = box30129_9_gram25_run0 := by decide +kernel

private def box30129_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram25_run0.bind (run row30129Orientation.signs 32 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5))).map Grid.toRows)
private def box30129_9_gram25_run32 : Option (Grid 12) := box30129_9_gram25_run32Rows.map Grid.ofRows
private theorem box30129_9_gram25_run32_eq : (box30129_9_gram25_run0.bind (run row30129Orientation.signs 32 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5)) = box30129_9_gram25_run32 := by decide +kernel

private def box30129_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram25_run32.bind (run row30129Orientation.signs 5 0x706370a260a2a06161ba))).map Grid.toRows)
private def box30129_9_gram25_run64 : Option (Grid 12) := box30129_9_gram25_run64Rows.map Grid.ofRows
private theorem box30129_9_gram25_run64_eq : (box30129_9_gram25_run32.bind (run row30129Orientation.signs 5 0x706370a260a2a06161ba)) = box30129_9_gram25_run64 := by decide +kernel

private theorem box30129_9_gram25_run : box30129_9_gram24_left.bind (run row30129Orientation.signs 69 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5ba85a685b465a16575a471a4b1947264658286526152645161ba64b8a2b842b8b5a8b2a8b1a6b28686b572a5ba85a685b485a285a46575a47654658261526142) = box30129_9_gram25_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5ba85a685b465a16575a471a4b1947264658286526152645161ba64b8a2b842b8b5a8b2a8b1a6b28686b572a5ba85a685b485a285a46575a47654658261526142 box30129_9_gram25_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5 box30129_9_gram25_run32_eq (box30129_9_gram25_run64_eq))

def box30129_9_gram25 : Tree 12 := .close 69 0x706370a260a2a06161baa6b8a2b8b28686b572a5ba85a685a165b19476847564a0736073a6826582865261527642a361b4516451317061baa6b864b8a2b842b8b1a6b586b28686b572a5ba85a685b465a16575a471a4b1947264658286526152645161ba64b8a2b842b8b5a8b2a8b1a6b28686b572a5ba85a685b485a285a46575a47654658261526142
private theorem box30129_9_gram25_checked : box30129_9_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram25_run (by decide +kernel)

private def box30129_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram24_right.bind (run row30129Orientation.signs 11 0x615261baa6b865b8b1a6ba85a6856582865261526142))).map Grid.toRows)
private def box30129_9_gram26_run0 : Option (Grid 12) := box30129_9_gram26_run0Rows.map Grid.ofRows
private theorem box30129_9_gram26_run0_eq : (box30129_9_gram24_right.bind (run row30129Orientation.signs 11 0x615261baa6b865b8b1a6ba85a6856582865261526142)) = box30129_9_gram26_run0 := by decide +kernel

private theorem box30129_9_gram26_run : box30129_9_gram24_right.bind (run row30129Orientation.signs 11 0x615261baa6b865b8b1a6ba85a6856582865261526142) = box30129_9_gram26_run0 :=
  box30129_9_gram26_run0_eq

def box30129_9_gram26 : Tree 12 := .close 11 0x615261baa6b865b8b1a6ba85a6856582865261526142
private theorem box30129_9_gram26_checked : box30129_9_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram26_run (by decide +kernel)

def box30129_9_gram24 : Tree 12 := .split 22 0x8652a6b864b886b5a6856582865286b565828652425186b521946582865242b8b2a8a6b586b5a285b2656582 5 8 (-97851727768929) box30129_9_gram25 box30129_9_gram26
private theorem box30129_9_gram24_checked : box30129_9_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram24_run box30129_9_gram24_left_eq box30129_9_gram24_right_eq box30129_9_gram25_checked box30129_9_gram26_checked

def box30129_9_gram22 : Tree 12 := .split 0 0x0 2 8 (-189428897747423) box30129_9_gram23 box30129_9_gram24
private theorem box30129_9_gram22_checked : box30129_9_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram22_run box30129_9_gram22_left_eq box30129_9_gram22_right_eq box30129_9_gram23_checked box30129_9_gram24_checked

private def box30129_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram21_right.bind (run row30129Orientation.signs 4 0x81b5b194b4859154))).map Grid.toRows)
private def box30129_9_gram27_run0 : Option (Grid 12) := box30129_9_gram27_run0Rows.map Grid.ofRows
private theorem box30129_9_gram27_run0_eq : (box30129_9_gram21_right.bind (run row30129Orientation.signs 4 0x81b5b194b4859154)) = box30129_9_gram27_run0 := by decide +kernel

private theorem box30129_9_gram27_run : box30129_9_gram21_right.bind (run row30129Orientation.signs 4 0x81b5b194b4859154) = box30129_9_gram27_run0 :=
  box30129_9_gram27_run0_eq

private def box30129_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram27_run0 0 0 2 8 (-189428897747423) false).map Grid.toRows)
private def box30129_9_gram27_left : Option (Grid 12) := box30129_9_gram27_leftRows.map Grid.ofRows
private theorem box30129_9_gram27_left_eq : splitChild? row30129Orientation.signs box30129_9_gram27_run0 0 0 2 8 (-189428897747423) false = box30129_9_gram27_left := by decide +kernel

private def box30129_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram27_run0 0 0 2 8 (-189428897747423) true).map Grid.toRows)
private def box30129_9_gram27_right : Option (Grid 12) := box30129_9_gram27_rightRows.map Grid.ofRows
private theorem box30129_9_gram27_right_eq : splitChild? row30129Orientation.signs box30129_9_gram27_run0 0 0 2 8 (-189428897747423) true = box30129_9_gram27_right := by decide +kernel

private def box30129_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram27_left.bind (run row30129Orientation.signs 18 0xb2a8b265a265658465828562865264b886b5a685a682658285628652a2b886b565828652))).map Grid.toRows)
private def box30129_9_gram28_run0 : Option (Grid 12) := box30129_9_gram28_run0Rows.map Grid.ofRows
private theorem box30129_9_gram28_run0_eq : (box30129_9_gram27_left.bind (run row30129Orientation.signs 18 0xb2a8b265a265658465828562865264b886b5a685a682658285628652a2b886b565828652)) = box30129_9_gram28_run0 := by decide +kernel

private theorem box30129_9_gram28_run : box30129_9_gram27_left.bind (run row30129Orientation.signs 18 0xb2a8b265a265658465828562865264b886b5a685a682658285628652a2b886b565828652) = box30129_9_gram28_run0 :=
  box30129_9_gram28_run0_eq

def box30129_9_gram28 : Tree 12 := .close 18 0xb2a8b265a265658465828562865264b886b5a685a682658285628652a2b886b565828652
private theorem box30129_9_gram28_checked : box30129_9_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram28_run (by decide +kernel)

private def box30129_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram27_right.bind (run row30129Orientation.signs 31 0x8651864161b881b6b165816461546152645161ba64b8b1a686b5a68565828652615261424251a6b864b886b521946582865242b8a6b586b5b285b2656582))).map Grid.toRows)
private def box30129_9_gram29_run0 : Option (Grid 12) := box30129_9_gram29_run0Rows.map Grid.ofRows
private theorem box30129_9_gram29_run0_eq : (box30129_9_gram27_right.bind (run row30129Orientation.signs 31 0x8651864161b881b6b165816461546152645161ba64b8b1a686b5a68565828652615261424251a6b864b886b521946582865242b8a6b586b5b285b2656582)) = box30129_9_gram29_run0 := by decide +kernel

private theorem box30129_9_gram29_run : box30129_9_gram27_right.bind (run row30129Orientation.signs 31 0x8651864161b881b6b165816461546152645161ba64b8b1a686b5a68565828652615261424251a6b864b886b521946582865242b8a6b586b5b285b2656582) = box30129_9_gram29_run0 :=
  box30129_9_gram29_run0_eq

def box30129_9_gram29 : Tree 12 := .close 31 0x8651864161b881b6b165816461546152645161ba64b8b1a686b5a68565828652615261424251a6b864b886b521946582865242b8a6b586b5b285b2656582
private theorem box30129_9_gram29_checked : box30129_9_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram29_run (by decide +kernel)

def box30129_9_gram27 : Tree 12 := .split 4 0x81b5b194b4859154 2 8 (-189428897747423) box30129_9_gram28 box30129_9_gram29
private theorem box30129_9_gram27_checked : box30129_9_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram27_run box30129_9_gram27_left_eq box30129_9_gram27_right_eq box30129_9_gram28_checked box30129_9_gram29_checked

def box30129_9_gram21 : Tree 12 := .split 4 0xba85b18565828652 4 5 (94644550425807) box30129_9_gram22 box30129_9_gram27
private theorem box30129_9_gram21_checked : box30129_9_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram21_run box30129_9_gram21_left_eq box30129_9_gram21_right_eq box30129_9_gram22_checked box30129_9_gram27_checked

def box30129_9_gram19 : Tree 12 := .split 0 0x0 5 8 (-111497408321091) box30129_9_gram20 box30129_9_gram21
private theorem box30129_9_gram19_checked : box30129_9_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram19_run box30129_9_gram19_left_eq box30129_9_gram19_right_eq box30129_9_gram20_checked box30129_9_gram21_checked

private theorem box30129_9_gram30_run : box30129_9_gram18_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram18_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram18_right

private def box30129_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_right 0 0 5 8 (-111497408321091) false).map Grid.toRows)
private def box30129_9_gram30_left : Option (Grid 12) := box30129_9_gram30_leftRows.map Grid.ofRows
private theorem box30129_9_gram30_left_eq : splitChild? row30129Orientation.signs box30129_9_gram18_right 0 0 5 8 (-111497408321091) false = box30129_9_gram30_left := by decide +kernel

private def box30129_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram18_right 0 0 5 8 (-111497408321091) true).map Grid.toRows)
private def box30129_9_gram30_right : Option (Grid 12) := box30129_9_gram30_rightRows.map Grid.ofRows
private theorem box30129_9_gram30_right_eq : splitChild? row30129Orientation.signs box30129_9_gram18_right 0 0 5 8 (-111497408321091) true = box30129_9_gram30_right := by decide +kernel

private def box30129_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram30_left.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba21baa6b586b5a1b581b5ba85a285b26565826142b251425185ba42b821b8b2a886b564b581b5ba85a285b265b194658285ba64b8b5a8759886b5ba85b485b185))).map Grid.toRows)
private def box30129_9_gram31_run0 : Option (Grid 12) := box30129_9_gram31_run0Rows.map Grid.ofRows
private theorem box30129_9_gram31_run0_eq : (box30129_9_gram30_left.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba21baa6b586b5a1b581b5ba85a285b26565826142b251425185ba42b821b8b2a886b564b581b5ba85a285b265b194658285ba64b8b5a8759886b5ba85b485b185)) = box30129_9_gram31_run0 := by decide +kernel

private def box30129_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram31_run0.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba))).map Grid.toRows)
private def box30129_9_gram31_run32 : Option (Grid 12) := box30129_9_gram31_run32Rows.map Grid.ofRows
private theorem box30129_9_gram31_run32_eq : (box30129_9_gram31_run0.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba)) = box30129_9_gram31_run32 := by decide +kernel

private def box30129_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram31_run32.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85))).map Grid.toRows)
private def box30129_9_gram31_run64 : Option (Grid 12) := box30129_9_gram31_run64Rows.map Grid.ofRows
private theorem box30129_9_gram31_run64_eq : (box30129_9_gram31_run32.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85)) = box30129_9_gram31_run64 := by decide +kernel

private def box30129_9_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram31_run64.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b5))).map Grid.toRows)
private def box30129_9_gram31_run96 : Option (Grid 12) := box30129_9_gram31_run96Rows.map Grid.ofRows
private theorem box30129_9_gram31_run96_eq : (box30129_9_gram31_run64.bind (run row30129Orientation.signs 32 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b5)) = box30129_9_gram31_run96 := by decide +kernel

private def box30129_9_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram31_run96.bind (run row30129Orientation.signs 12 0x50212170215071207210508772a571957063805260527642))).map Grid.toRows)
private def box30129_9_gram31_run128 : Option (Grid 12) := box30129_9_gram31_run128Rows.map Grid.ofRows
private theorem box30129_9_gram31_run128_eq : (box30129_9_gram31_run96.bind (run row30129Orientation.signs 12 0x50212170215071207210508772a571957063805260527642)) = box30129_9_gram31_run128 := by decide +kernel

private theorem box30129_9_gram31_run : box30129_9_gram30_left.bind (run row30129Orientation.signs 140 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba21baa6b586b5a1b581b5ba85a285b26565826142b251425185ba42b821b8b2a886b564b581b5ba85a285b265b194658285ba64b8b5a8759886b5ba85b485b185) = box30129_9_gram31_run128 :=
  run_from_eq row30129Orientation.signs 32 108 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba21baa6b586b5a1b581b5ba85a285b26565826142b251425185ba42b821b8b2a886b564b581b5ba85a285b265b194658285ba64b8b5a8759886b5ba85b485b185 box30129_9_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 76 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba box30129_9_gram31_run32_eq (run_from_eq row30129Orientation.signs 32 44 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85 box30129_9_gram31_run64_eq (run_from_eq row30129Orientation.signs 32 12 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b5 box30129_9_gram31_run96_eq (box30129_9_gram31_run128_eq))))

def box30129_9_gram31 : Tree 12 := .close 140 0x50212170215071207210508772a571957063805260527642504250b187a164517580718072306120321085ba42b864b570636582b06280624062805260527642504250b187a16451b251425172303120321054b842b886b564b5a1b521b572a57195ba85a285b265915470636582b062406261526052764250b16451b2514251502172303120321085ba54b842b886b564b521b572a5ba85a285b26570636582b0626152764260326451b2513120321085ba54b842b8729898b586b564b521b572a5ba85a285b265765465826152b2513120321085ba61ba21baa6b586b5a1b581b5ba85a285b26565826142b251425185ba42b821b8b2a886b564b581b5ba85a285b265b194658285ba64b8b5a8759886b5ba85b485b185
private theorem box30129_9_gram31_checked : box30129_9_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram31_run (by decide +kernel)

private def box30129_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram30_right.bind (run row30129Orientation.signs 15 0x64b82194425142b8b2652194658242b886b5b265ba85b285b18565828652))).map Grid.toRows)
private def box30129_9_gram32_run0 : Option (Grid 12) := box30129_9_gram32_run0Rows.map Grid.ofRows
private theorem box30129_9_gram32_run0_eq : (box30129_9_gram30_right.bind (run row30129Orientation.signs 15 0x64b82194425142b8b2652194658242b886b5b265ba85b285b18565828652)) = box30129_9_gram32_run0 := by decide +kernel

private theorem box30129_9_gram32_run : box30129_9_gram30_right.bind (run row30129Orientation.signs 15 0x64b82194425142b8b2652194658242b886b5b265ba85b285b18565828652) = box30129_9_gram32_run0 :=
  box30129_9_gram32_run0_eq

private def box30129_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram32_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram32_left : Option (Grid 12) := box30129_9_gram32_leftRows.map Grid.ofRows
private theorem box30129_9_gram32_left_eq : splitChild? row30129Orientation.signs box30129_9_gram32_run0 0 0 4 5 (94644550425807) false = box30129_9_gram32_left := by decide +kernel

private def box30129_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram32_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram32_right : Option (Grid 12) := box30129_9_gram32_rightRows.map Grid.ofRows
private theorem box30129_9_gram32_right_eq : splitChild? row30129Orientation.signs box30129_9_gram32_run0 0 0 4 5 (94644550425807) true = box30129_9_gram32_right := by decide +kernel

private def box30129_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram32_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b57594219491544251))).map Grid.toRows)
private def box30129_9_gram33_run0 : Option (Grid 12) := box30129_9_gram33_run0Rows.map Grid.ofRows
private theorem box30129_9_gram33_run0_eq : (box30129_9_gram32_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b57594219491544251)) = box30129_9_gram33_run0 := by decide +kernel

private theorem box30129_9_gram33_run : box30129_9_gram32_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b57594219491544251) = box30129_9_gram33_run0 :=
  box30129_9_gram33_run0_eq

private def box30129_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram33_run0 0 0 2 8 (-153322208826587) false).map Grid.toRows)
private def box30129_9_gram33_left : Option (Grid 12) := box30129_9_gram33_leftRows.map Grid.ofRows
private theorem box30129_9_gram33_left_eq : splitChild? row30129Orientation.signs box30129_9_gram33_run0 0 0 2 8 (-153322208826587) false = box30129_9_gram33_left := by decide +kernel

private def box30129_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram33_run0 0 0 2 8 (-153322208826587) true).map Grid.toRows)
private def box30129_9_gram33_right : Option (Grid 12) := box30129_9_gram33_rightRows.map Grid.ofRows
private theorem box30129_9_gram33_right_eq : splitChild? row30129Orientation.signs box30129_9_gram33_run0 0 0 2 8 (-153322208826587) true = box30129_9_gram33_right := by decide +kernel

private def box30129_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram33_left.bind (run row30129Orientation.signs 32 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b2947654658286526152645164b842b886b5b465b26575646582865261526451321061ba64b8b1a686b5a6856582865281526152a6b886b52154a6826582865242b8b2a886b5a28565828652))).map Grid.toRows)
private def box30129_9_gram34_run0 : Option (Grid 12) := box30129_9_gram34_run0Rows.map Grid.ofRows
private theorem box30129_9_gram34_run0_eq : (box30129_9_gram33_left.bind (run row30129Orientation.signs 32 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b2947654658286526152645164b842b886b5b465b26575646582865261526451321061ba64b8b1a686b5a6856582865281526152a6b886b52154a6826582865242b8b2a886b5a28565828652)) = box30129_9_gram34_run0 := by decide +kernel

private def box30129_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram34_run0.bind (run row30129Orientation.signs 32 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b29476546582865261526451))).map Grid.toRows)
private def box30129_9_gram34_run32 : Option (Grid 12) := box30129_9_gram34_run32Rows.map Grid.ofRows
private theorem box30129_9_gram34_run32_eq : (box30129_9_gram34_run0.bind (run row30129Orientation.signs 32 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b29476546582865261526451)) = box30129_9_gram34_run32 := by decide +kernel

private def box30129_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram34_run32.bind (run row30129Orientation.signs 24 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294))).map Grid.toRows)
private def box30129_9_gram34_run64 : Option (Grid 12) := box30129_9_gram34_run64Rows.map Grid.ofRows
private theorem box30129_9_gram34_run64_eq : (box30129_9_gram34_run32.bind (run row30129Orientation.signs 24 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294)) = box30129_9_gram34_run64 := by decide +kernel

private theorem box30129_9_gram34_run : box30129_9_gram33_left.bind (run row30129Orientation.signs 88 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b2947654658286526152645164b842b886b5b465b26575646582865261526451321061ba64b8b1a686b5a6856582865281526152a6b886b52154a6826582865242b8b2a886b5a28565828652) = box30129_9_gram34_run64 :=
  run_from_eq row30129Orientation.signs 32 56 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b2947654658286526152645164b842b886b5b465b26575646582865261526451321061ba64b8b1a686b5a6856582865281526152a6b886b52154a6826582865242b8b2a886b5a28565828652 box30129_9_gram34_run0_eq (run_from_eq row30129Orientation.signs 32 24 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b29476546582865261526451 box30129_9_gram34_run32_eq (box30129_9_gram34_run64_eq))

def box30129_9_gram34 : Tree 12 := .close 88 0x607360424071704170634062605240815061504161b57195b19460734062615280526052504164b842b886b5b465b294765460736582406260326451321064b842b886b5b465b265b2947654215460736582865261526451312064b842b886b5b465b265b2947654658286526152645164b842b886b5b465b26575646582865261526451321061ba64b8b1a686b5a6856582865281526152a6b886b52154a6826582865242b8b2a886b5a28565828652
private theorem box30129_9_gram34_checked : box30129_9_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram34_run (by decide +kernel)

private def box30129_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram33_right.bind (run row30129Orientation.signs 32 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b29476547254706365824062605250213120321042b886b5b2947654215465823120321042b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_9_gram35_run0 : Option (Grid 12) := box30129_9_gram35_run0Rows.map Grid.ofRows
private theorem box30129_9_gram35_run0_eq : (box30129_9_gram33_right.bind (run row30129Orientation.signs 32 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b29476547254706365824062605250213120321042b886b5b2947654215465823120321042b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582)) = box30129_9_gram35_run0 := by decide +kernel

private def box30129_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram35_run0.bind (run row30129Orientation.signs 29 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b294))).map Grid.toRows)
private def box30129_9_gram35_run32 : Option (Grid 12) := box30129_9_gram35_run32Rows.map Grid.ofRows
private theorem box30129_9_gram35_run32_eq : (box30129_9_gram35_run0.bind (run row30129Orientation.signs 29 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b294)) = box30129_9_gram35_run32 := by decide +kernel

private theorem box30129_9_gram35_run : box30129_9_gram33_right.bind (run row30129Orientation.signs 61 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b29476547254706365824062605250213120321042b886b5b2947654215465823120321042b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582) = box30129_9_gram35_run32 :=
  run_from_eq row30129Orientation.signs 32 29 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b29476547254706365824062605250213120321042b886b5b2947654215465823120321042b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582 box30129_9_gram35_run0_eq (box30129_9_gram35_run32_eq)

def box30129_9_gram35 : Tree 12 := .close 61 0x6054607340527642504270415041645072307120321064b571957063658240626052405275425042504172303120321042b886b564b5b265b29476547254706365824062605250213120321042b886b5b2947654215465823120321042b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582
private theorem box30129_9_gram35_checked : box30129_9_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram35_run (by decide +kernel)

def box30129_9_gram33 : Tree 12 := .split 11 0x86b5658286b5658286b5658286b57594219491544251 2 8 (-153322208826587) box30129_9_gram34 box30129_9_gram35
private theorem box30129_9_gram33_checked : box30129_9_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram33_run box30129_9_gram33_left_eq box30129_9_gram33_right_eq box30129_9_gram34_checked box30129_9_gram35_checked

private def box30129_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram32_right.bind (run row30129Orientation.signs 6 0x81b5b194b48575a491544251))).map Grid.toRows)
private def box30129_9_gram36_run0 : Option (Grid 12) := box30129_9_gram36_run0Rows.map Grid.ofRows
private theorem box30129_9_gram36_run0_eq : (box30129_9_gram32_right.bind (run row30129Orientation.signs 6 0x81b5b194b48575a491544251)) = box30129_9_gram36_run0 := by decide +kernel

private theorem box30129_9_gram36_run : box30129_9_gram32_right.bind (run row30129Orientation.signs 6 0x81b5b194b48575a491544251) = box30129_9_gram36_run0 :=
  box30129_9_gram36_run0_eq

private def box30129_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram36_run0 0 0 2 8 (-153322208826587) false).map Grid.toRows)
private def box30129_9_gram36_left : Option (Grid 12) := box30129_9_gram36_leftRows.map Grid.ofRows
private theorem box30129_9_gram36_left_eq : splitChild? row30129Orientation.signs box30129_9_gram36_run0 0 0 2 8 (-153322208826587) false = box30129_9_gram36_left := by decide +kernel

private def box30129_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram36_run0 0 0 2 8 (-153322208826587) true).map Grid.toRows)
private def box30129_9_gram36_right : Option (Grid 12) := box30129_9_gram36_rightRows.map Grid.ofRows
private theorem box30129_9_gram36_right_eq : splitChild? row30129Orientation.signs box30129_9_gram36_run0 0 0 2 8 (-153322208826587) true = box30129_9_gram36_right := by decide +kernel

private def box30129_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram36_left.bind (run row30129Orientation.signs 31 0x81b686b561b5b194b56161b5b465b1656152645161b8b1a6a685658261526142a6b864b842b886b5b2652194a6826582865242b8b2a886b5a28565828652))).map Grid.toRows)
private def box30129_9_gram37_run0 : Option (Grid 12) := box30129_9_gram37_run0Rows.map Grid.ofRows
private theorem box30129_9_gram37_run0_eq : (box30129_9_gram36_left.bind (run row30129Orientation.signs 31 0x81b686b561b5b194b56161b5b465b1656152645161b8b1a6a685658261526142a6b864b842b886b5b2652194a6826582865242b8b2a886b5a28565828652)) = box30129_9_gram37_run0 := by decide +kernel

private theorem box30129_9_gram37_run : box30129_9_gram36_left.bind (run row30129Orientation.signs 31 0x81b686b561b5b194b56161b5b465b1656152645161b8b1a6a685658261526142a6b864b842b886b5b2652194a6826582865242b8b2a886b5a28565828652) = box30129_9_gram37_run0 :=
  box30129_9_gram37_run0_eq

def box30129_9_gram37 : Tree 12 := .close 31 0x81b686b561b5b194b56161b5b465b1656152645161b8b1a6a685658261526142a6b864b842b886b5b2652194a6826582865242b8b2a886b5a28565828652
private theorem box30129_9_gram37_checked : box30129_9_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram37_run (by decide +kernel)

private def box30129_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram36_right.bind (run row30129Orientation.signs 32 0x7410719575647054706365824062605240527642645150417230321086b564b5706365824062615260527642614250213120321042b886b564b56485b26572a4b29421946582a45242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_9_gram38_run0 : Option (Grid 12) := box30129_9_gram38_run0Rows.map Grid.ofRows
private theorem box30129_9_gram38_run0_eq : (box30129_9_gram36_right.bind (run row30129Orientation.signs 32 0x7410719575647054706365824062605240527642645150417230321086b564b5706365824062615260527642614250213120321042b886b564b56485b26572a4b29421946582a45242b8b2a886b572a5a285b2656582)) = box30129_9_gram38_run0 := by decide +kernel

private def box30129_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram38_run0.bind (run row30129Orientation.signs 11 0x74107195756470547063658240626052405276426451))).map Grid.toRows)
private def box30129_9_gram38_run32 : Option (Grid 12) := box30129_9_gram38_run32Rows.map Grid.ofRows
private theorem box30129_9_gram38_run32_eq : (box30129_9_gram38_run0.bind (run row30129Orientation.signs 11 0x74107195756470547063658240626052405276426451)) = box30129_9_gram38_run32 := by decide +kernel

private theorem box30129_9_gram38_run : box30129_9_gram36_right.bind (run row30129Orientation.signs 43 0x7410719575647054706365824062605240527642645150417230321086b564b5706365824062615260527642614250213120321042b886b564b56485b26572a4b29421946582a45242b8b2a886b572a5a285b2656582) = box30129_9_gram38_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x7410719575647054706365824062605240527642645150417230321086b564b5706365824062615260527642614250213120321042b886b564b56485b26572a4b29421946582a45242b8b2a886b572a5a285b2656582 box30129_9_gram38_run0_eq (box30129_9_gram38_run32_eq)

def box30129_9_gram38 : Tree 12 := .close 43 0x7410719575647054706365824062605240527642645150417230321086b564b5706365824062615260527642614250213120321042b886b564b56485b26572a4b29421946582a45242b8b2a886b572a5a285b2656582
private theorem box30129_9_gram38_checked : box30129_9_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram38_run (by decide +kernel)

def box30129_9_gram36 : Tree 12 := .split 6 0x81b5b194b48575a491544251 2 8 (-153322208826587) box30129_9_gram37 box30129_9_gram38
private theorem box30129_9_gram36_checked : box30129_9_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram36_run box30129_9_gram36_left_eq box30129_9_gram36_right_eq box30129_9_gram37_checked box30129_9_gram38_checked

def box30129_9_gram32 : Tree 12 := .split 15 0x64b82194425142b8b2652194658242b886b5b265ba85b285b18565828652 4 5 (94644550425807) box30129_9_gram33 box30129_9_gram36
private theorem box30129_9_gram32_checked : box30129_9_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram32_run box30129_9_gram32_left_eq box30129_9_gram32_right_eq box30129_9_gram33_checked box30129_9_gram36_checked

def box30129_9_gram30 : Tree 12 := .split 0 0x0 5 8 (-111497408321091) box30129_9_gram31 box30129_9_gram32
private theorem box30129_9_gram30_checked : box30129_9_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram30_run box30129_9_gram30_left_eq box30129_9_gram30_right_eq box30129_9_gram31_checked box30129_9_gram32_checked

def box30129_9_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-171375553287005) box30129_9_gram19 box30129_9_gram30
theorem box30129_9_gram18_checked : box30129_9_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram18_run box30129_9_gram18_left_eq box30129_9_gram18_right_eq box30129_9_gram19_checked box30129_9_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
