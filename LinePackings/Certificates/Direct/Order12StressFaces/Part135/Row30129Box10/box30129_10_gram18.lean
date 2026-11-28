module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_10_gram18_run0 : Option (Grid 12) := box30129_10_gram18_run0Rows.map Grid.ofRows
private theorem box30129_10_gram18_run0_eq : (box30129_10_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_10_gram18_run0 := by decide +kernel

private theorem box30129_10_gram18_run : box30129_10_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_10_gram18_run0 :=
  box30129_10_gram18_run0_eq

private def box30129_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_run0 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram18_left : Option (Grid 12) := box30129_10_gram18_leftRows.map Grid.ofRows
private theorem box30129_10_gram18_left_eq : splitChild? row30129Orientation.signs box30129_10_gram18_run0 0 0 2 8 (-172140495013778) false = box30129_10_gram18_left := by decide +kernel

private def box30129_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_run0 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram18_right : Option (Grid 12) := box30129_10_gram18_rightRows.map Grid.ofRows
private theorem box30129_10_gram18_right_eq : splitChild? row30129Orientation.signs box30129_10_gram18_run0 0 0 2 8 (-172140495013778) true = box30129_10_gram18_right := by decide +kernel

private theorem box30129_10_gram19_run : box30129_10_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram18_left

private def box30129_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_left 0 0 5 8 (-111676104192289) false).map Grid.toRows)
private def box30129_10_gram19_left : Option (Grid 12) := box30129_10_gram19_leftRows.map Grid.ofRows
private theorem box30129_10_gram19_left_eq : splitChild? row30129Orientation.signs box30129_10_gram18_left 0 0 5 8 (-111676104192289) false = box30129_10_gram19_left := by decide +kernel

private def box30129_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_left 0 0 5 8 (-111676104192289) true).map Grid.toRows)
private def box30129_10_gram19_right : Option (Grid 12) := box30129_10_gram19_rightRows.map Grid.ofRows
private theorem box30129_10_gram19_right_eq : splitChild? row30129Orientation.signs box30129_10_gram18_left 0 0 5 8 (-111676104192289) true = box30129_10_gram19_right := by decide +kernel

private def box30129_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram19_left.bind (run row30129Orientation.signs 32 0x86b161206085806250815061502161baa6b8a1b521b5ba85b265605465828652615280524081502185ba64b8a6b586b581b521b5ba85b2656582865285ba21ba86b5a1b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_10_gram20_run0 : Option (Grid 12) := box30129_10_gram20_run0Rows.map Grid.ofRows
private theorem box30129_10_gram20_run0_eq : (box30129_10_gram19_left.bind (run row30129Orientation.signs 32 0x86b161206085806250815061502161baa6b8a1b521b5ba85b265605465828652615280524081502185ba64b8a6b586b581b521b5ba85b2656582865285ba21ba86b5a1b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185)) = box30129_10_gram20_run0 := by decide +kernel

private def box30129_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram20_run0.bind (run row30129Orientation.signs 18 0x86b161206085806250815061502161baa6b8a1b521b5ba85b26560546582865261528052))).map Grid.toRows)
private def box30129_10_gram20_run32 : Option (Grid 12) := box30129_10_gram20_run32Rows.map Grid.ofRows
private theorem box30129_10_gram20_run32_eq : (box30129_10_gram20_run0.bind (run row30129Orientation.signs 18 0x86b161206085806250815061502161baa6b8a1b521b5ba85b26560546582865261528052)) = box30129_10_gram20_run32 := by decide +kernel

private theorem box30129_10_gram20_run : box30129_10_gram19_left.bind (run row30129Orientation.signs 50 0x86b161206085806250815061502161baa6b8a1b521b5ba85b265605465828652615280524081502185ba64b8a6b586b581b521b5ba85b2656582865285ba21ba86b5a1b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185) = box30129_10_gram20_run32 :=
  run_from_eq row30129Orientation.signs 32 18 0x86b161206085806250815061502161baa6b8a1b521b5ba85b265605465828652615280524081502185ba64b8a6b586b581b521b5ba85b2656582865285ba21ba86b5a1b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185 box30129_10_gram20_run0_eq (box30129_10_gram20_run32_eq)

def box30129_10_gram20 : Tree 12 := .close 50 0x86b161206085806250815061502161baa6b8a1b521b5ba85b265605465828652615280524081502185ba64b8a6b586b581b521b5ba85b2656582865285ba21ba86b5a1b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185
private theorem box30129_10_gram20_checked : box30129_10_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram20_run (by decide +kernel)

private def box30129_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram19_right.bind (run row30129Orientation.signs 6 0x65828652ba85b18565828652))).map Grid.toRows)
private def box30129_10_gram21_run0 : Option (Grid 12) := box30129_10_gram21_run0Rows.map Grid.ofRows
private theorem box30129_10_gram21_run0_eq : (box30129_10_gram19_right.bind (run row30129Orientation.signs 6 0x65828652ba85b18565828652)) = box30129_10_gram21_run0 := by decide +kernel

private theorem box30129_10_gram21_run : box30129_10_gram19_right.bind (run row30129Orientation.signs 6 0x65828652ba85b18565828652) = box30129_10_gram21_run0 :=
  box30129_10_gram21_run0_eq

private def box30129_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram21_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram21_left : Option (Grid 12) := box30129_10_gram21_leftRows.map Grid.ofRows
private theorem box30129_10_gram21_left_eq : splitChild? row30129Orientation.signs box30129_10_gram21_run0 0 0 4 5 (94945605382629) false = box30129_10_gram21_left := by decide +kernel

private def box30129_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram21_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram21_right : Option (Grid 12) := box30129_10_gram21_rightRows.map Grid.ofRows
private theorem box30129_10_gram21_right_eq : splitChild? row30129Orientation.signs box30129_10_gram21_run0 0 0 4 5 (94945605382629) true = box30129_10_gram21_right := by decide +kernel

private def box30129_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram21_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_10_gram22_run0 : Option (Grid 12) := box30129_10_gram22_run0Rows.map Grid.ofRows
private theorem box30129_10_gram22_run0_eq : (box30129_10_gram21_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_10_gram22_run0 := by decide +kernel

private theorem box30129_10_gram22_run : box30129_10_gram21_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_10_gram22_run0 :=
  box30129_10_gram22_run0_eq

private def box30129_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram22_run0 0 0 2 8 (-189996086564276) false).map Grid.toRows)
private def box30129_10_gram22_left : Option (Grid 12) := box30129_10_gram22_leftRows.map Grid.ofRows
private theorem box30129_10_gram22_left_eq : splitChild? row30129Orientation.signs box30129_10_gram22_run0 0 0 2 8 (-189996086564276) false = box30129_10_gram22_left := by decide +kernel

private def box30129_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram22_run0 0 0 2 8 (-189996086564276) true).map Grid.toRows)
private def box30129_10_gram22_right : Option (Grid 12) := box30129_10_gram22_rightRows.map Grid.ofRows
private theorem box30129_10_gram22_right_eq : splitChild? row30129Orientation.signs box30129_10_gram22_run0 0 0 2 8 (-189996086564276) true = box30129_10_gram22_right := by decide +kernel

private def box30129_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram22_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652))).map Grid.toRows)
private def box30129_10_gram23_run0 : Option (Grid 12) := box30129_10_gram23_run0Rows.map Grid.ofRows
private theorem box30129_10_gram23_run0_eq : (box30129_10_gram22_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652)) = box30129_10_gram23_run0 := by decide +kernel

private theorem box30129_10_gram23_run : box30129_10_gram22_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652) = box30129_10_gram23_run0 :=
  box30129_10_gram23_run0_eq

def box30129_10_gram23 : Tree 12 := .close 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652
private theorem box30129_10_gram23_checked : box30129_10_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram23_run (by decide +kernel)

private def box30129_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram22_right.bind (run row30129Orientation.signs 17 0x4251a6b864b886b521946582865286b5a685658242b8b2a8a6b586b5a285b2656582))).map Grid.toRows)
private def box30129_10_gram24_run0 : Option (Grid 12) := box30129_10_gram24_run0Rows.map Grid.ofRows
private theorem box30129_10_gram24_run0_eq : (box30129_10_gram22_right.bind (run row30129Orientation.signs 17 0x4251a6b864b886b521946582865286b5a685658242b8b2a8a6b586b5a285b2656582)) = box30129_10_gram24_run0 := by decide +kernel

private theorem box30129_10_gram24_run : box30129_10_gram22_right.bind (run row30129Orientation.signs 17 0x4251a6b864b886b521946582865286b5a685658242b8b2a8a6b586b5a285b2656582) = box30129_10_gram24_run0 :=
  box30129_10_gram24_run0_eq

private def box30129_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram24_run0 0 0 5 8 (-98239223521090) false).map Grid.toRows)
private def box30129_10_gram24_left : Option (Grid 12) := box30129_10_gram24_leftRows.map Grid.ofRows
private theorem box30129_10_gram24_left_eq : splitChild? row30129Orientation.signs box30129_10_gram24_run0 0 0 5 8 (-98239223521090) false = box30129_10_gram24_left := by decide +kernel

private def box30129_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram24_run0 0 0 5 8 (-98239223521090) true).map Grid.toRows)
private def box30129_10_gram24_right : Option (Grid 12) := box30129_10_gram24_rightRows.map Grid.ofRows
private theorem box30129_10_gram24_right_eq : splitChild? row30129Orientation.signs box30129_10_gram24_run0 0 0 5 8 (-98239223521090) true = box30129_10_gram24_right := by decide +kernel

private def box30129_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram24_left.bind (run row30129Orientation.signs 32 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465a165816575a4b194726476546154658286526152645161baa6b864b842b8b5a8b2a8b1a686b572a5ba85a685b485a285a465b26575a465828652615280526142))).map Grid.toRows)
private def box30129_10_gram25_run0 : Option (Grid 12) := box30129_10_gram25_run0Rows.map Grid.ofRows
private theorem box30129_10_gram25_run0_eq : (box30129_10_gram24_left.bind (run row30129Orientation.signs 32 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465a165816575a4b194726476546154658286526152645161baa6b864b842b8b5a8b2a8b1a686b572a5ba85a685b485a285a465b26575a465828652615280526142)) = box30129_10_gram25_run0 := by decide +kernel

private def box30129_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram25_run0.bind (run row30129Orientation.signs 32 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465))).map Grid.toRows)
private def box30129_10_gram25_run32 : Option (Grid 12) := box30129_10_gram25_run32Rows.map Grid.ofRows
private theorem box30129_10_gram25_run32_eq : (box30129_10_gram25_run0.bind (run row30129Orientation.signs 32 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465)) = box30129_10_gram25_run32 := by decide +kernel

private def box30129_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram25_run32.bind (run row30129Orientation.signs 24 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5))).map Grid.toRows)
private def box30129_10_gram25_run64 : Option (Grid 12) := box30129_10_gram25_run64Rows.map Grid.ofRows
private theorem box30129_10_gram25_run64_eq : (box30129_10_gram25_run32.bind (run row30129Orientation.signs 24 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5)) = box30129_10_gram25_run64 := by decide +kernel

private theorem box30129_10_gram25_run : box30129_10_gram24_left.bind (run row30129Orientation.signs 88 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465a165816575a4b194726476546154658286526152645161baa6b864b842b8b5a8b2a8b1a686b572a5ba85a685b485a285a465b26575a465828652615280526142) = box30129_10_gram25_run64 :=
  run_from_eq row30129Orientation.signs 32 56 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465a165816575a4b194726476546154658286526152645161baa6b864b842b8b5a8b2a8b1a686b572a5ba85a685b485a285a465b26575a465828652615280526142 box30129_10_gram25_run0_eq (run_from_eq row30129Orientation.signs 32 24 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465 box30129_10_gram25_run32_eq (box30129_10_gram25_run64_eq))

def box30129_10_gram25 : Tree 12 := .close 88 0x8065507475646054607370635062406286528052764260a1408150616451502161baa6b864b842b8b28686b521b572a5b465a1658165b1947684756472646054a0736073a6826582a0628652615276424081b451645121baa6b864b8a2b842b861b8b1a6b28686b572a5ba85a685b465a165816575a4b194726476546154658286526152645161baa6b864b842b8b5a8b2a8b1a686b572a5ba85a685b485a285a465b26575a465828652615280526142
private theorem box30129_10_gram25_checked : box30129_10_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram25_run (by decide +kernel)

private def box30129_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram24_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_10_gram26_run0 : Option (Grid 12) := box30129_10_gram26_run0Rows.map Grid.ofRows
private theorem box30129_10_gram26_run0_eq : (box30129_10_gram24_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_10_gram26_run0 := by decide +kernel

private theorem box30129_10_gram26_run : box30129_10_gram24_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_10_gram26_run0 :=
  box30129_10_gram26_run0_eq

def box30129_10_gram26 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_10_gram26_checked : box30129_10_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram26_run (by decide +kernel)

def box30129_10_gram24 : Tree 12 := .split 17 0x4251a6b864b886b521946582865286b5a685658242b8b2a8a6b586b5a285b2656582 5 8 (-98239223521090) box30129_10_gram25 box30129_10_gram26
private theorem box30129_10_gram24_checked : box30129_10_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram24_run box30129_10_gram24_left_eq box30129_10_gram24_right_eq box30129_10_gram25_checked box30129_10_gram26_checked

def box30129_10_gram22 : Tree 12 := .split 1 0x9154 2 8 (-189996086564276) box30129_10_gram23 box30129_10_gram24
private theorem box30129_10_gram22_checked : box30129_10_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram22_run box30129_10_gram22_left_eq box30129_10_gram22_right_eq box30129_10_gram23_checked box30129_10_gram24_checked

private def box30129_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_10_gram27_run0 : Option (Grid 12) := box30129_10_gram27_run0Rows.map Grid.ofRows
private theorem box30129_10_gram27_run0_eq : (box30129_10_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_10_gram27_run0 := by decide +kernel

private theorem box30129_10_gram27_run : box30129_10_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_10_gram27_run0 :=
  box30129_10_gram27_run0_eq

private def box30129_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram27_run0 0 0 2 8 (-189996086564276) false).map Grid.toRows)
private def box30129_10_gram27_left : Option (Grid 12) := box30129_10_gram27_leftRows.map Grid.ofRows
private theorem box30129_10_gram27_left_eq : splitChild? row30129Orientation.signs box30129_10_gram27_run0 0 0 2 8 (-189996086564276) false = box30129_10_gram27_left := by decide +kernel

private def box30129_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram27_run0 0 0 2 8 (-189996086564276) true).map Grid.toRows)
private def box30129_10_gram27_right : Option (Grid 12) := box30129_10_gram27_rightRows.map Grid.ofRows
private theorem box30129_10_gram27_right_eq : splitChild? row30129Orientation.signs box30129_10_gram27_run0 0 0 2 8 (-189996086564276) true = box30129_10_gram27_right := by decide +kernel

private def box30129_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram27_left.bind (run row30129Orientation.signs 22 0xb2a8b286ba6161ba61a886b581b5a685a2856582856286526152a6b886b5a68265828652a2b886b565828652))).map Grid.toRows)
private def box30129_10_gram28_run0 : Option (Grid 12) := box30129_10_gram28_run0Rows.map Grid.ofRows
private theorem box30129_10_gram28_run0_eq : (box30129_10_gram27_left.bind (run row30129Orientation.signs 22 0xb2a8b286ba6161ba61a886b581b5a685a2856582856286526152a6b886b5a68265828652a2b886b565828652)) = box30129_10_gram28_run0 := by decide +kernel

private theorem box30129_10_gram28_run : box30129_10_gram27_left.bind (run row30129Orientation.signs 22 0xb2a8b286ba6161ba61a886b581b5a685a2856582856286526152a6b886b5a68265828652a2b886b565828652) = box30129_10_gram28_run0 :=
  box30129_10_gram28_run0_eq

def box30129_10_gram28 : Tree 12 := .close 22 0xb2a8b286ba6161ba61a886b581b5a685a2856582856286526152a6b886b5a68265828652a2b886b565828652
private theorem box30129_10_gram28_checked : box30129_10_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram28_run (by decide +kernel)

private def box30129_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram27_right.bind (run row30129Orientation.signs 32 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b561b5b165a1658165658286526152a6b161baa6b8b1a686b5a68565828652615261424251a6b864b842b886b5b2652194658242b8b2a8a6b586b5a285b2656582))).map Grid.toRows)
private def box30129_10_gram29_run0 : Option (Grid 12) := box30129_10_gram29_run0Rows.map Grid.ofRows
private theorem box30129_10_gram29_run0_eq : (box30129_10_gram27_right.bind (run row30129Orientation.signs 32 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b561b5b165a1658165658286526152a6b161baa6b8b1a686b5a68565828652615261424251a6b864b842b886b5b2652194658242b8b2a8a6b586b5a285b2656582)) = box30129_10_gram29_run0 := by decide +kernel

private def box30129_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram29_run0.bind (run row30129Orientation.signs 15 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b5))).map Grid.toRows)
private def box30129_10_gram29_run32 : Option (Grid 12) := box30129_10_gram29_run32Rows.map Grid.ofRows
private theorem box30129_10_gram29_run32_eq : (box30129_10_gram29_run0.bind (run row30129Orientation.signs 15 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b5)) = box30129_10_gram29_run32 := by decide +kernel

private theorem box30129_10_gram29_run : box30129_10_gram27_right.bind (run row30129Orientation.signs 47 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b561b5b165a1658165658286526152a6b161baa6b8b1a686b5a68565828652615261424251a6b864b842b886b5b2652194658242b8b2a8a6b586b5a285b2656582) = box30129_10_gram29_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b561b5b165a1658165658286526152a6b161baa6b8b1a686b5a68565828652615261424251a6b864b842b886b5b2652194658242b8b2a8a6b586b5a285b2656582 box30129_10_gram29_run0_eq (box30129_10_gram29_run32_eq)

def box30129_10_gram29 : Tree 12 := .close 47 0x865161b881b6b1a686b58165b18465826152a6b186b161b881b6b1a686b561b5b165a1658165658286526152a6b161baa6b8b1a686b5a68565828652615261424251a6b864b842b886b5b2652194658242b8b2a8a6b586b5a285b2656582
private theorem box30129_10_gram29_checked : box30129_10_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram29_run (by decide +kernel)

def box30129_10_gram27 : Tree 12 := .split 3 0xb194b4859154 2 8 (-189996086564276) box30129_10_gram28 box30129_10_gram29
private theorem box30129_10_gram27_checked : box30129_10_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram27_run box30129_10_gram27_left_eq box30129_10_gram27_right_eq box30129_10_gram28_checked box30129_10_gram29_checked

def box30129_10_gram21 : Tree 12 := .split 6 0x65828652ba85b18565828652 4 5 (94945605382629) box30129_10_gram22 box30129_10_gram27
private theorem box30129_10_gram21_checked : box30129_10_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram21_run box30129_10_gram21_left_eq box30129_10_gram21_right_eq box30129_10_gram22_checked box30129_10_gram27_checked

def box30129_10_gram19 : Tree 12 := .split 0 0x0 5 8 (-111676104192289) box30129_10_gram20 box30129_10_gram21
private theorem box30129_10_gram19_checked : box30129_10_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram19_run box30129_10_gram19_left_eq box30129_10_gram19_right_eq box30129_10_gram20_checked box30129_10_gram21_checked

private theorem box30129_10_gram30_run : box30129_10_gram18_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram18_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram18_right

private def box30129_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_right 0 0 5 8 (-111676104192289) false).map Grid.toRows)
private def box30129_10_gram30_left : Option (Grid 12) := box30129_10_gram30_leftRows.map Grid.ofRows
private theorem box30129_10_gram30_left_eq : splitChild? row30129Orientation.signs box30129_10_gram18_right 0 0 5 8 (-111676104192289) false = box30129_10_gram30_left := by decide +kernel

private def box30129_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram18_right 0 0 5 8 (-111676104192289) true).map Grid.toRows)
private def box30129_10_gram30_right : Option (Grid 12) := box30129_10_gram30_rightRows.map Grid.ofRows
private theorem box30129_10_gram30_right_eq : splitChild? row30129Orientation.signs box30129_10_gram18_right 0 0 5 8 (-111676104192289) true = box30129_10_gram30_right := by decide +kernel

private def box30129_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram30_left.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b5658285ba54b861b8a9b586b5ba8565826142b2514251312085ba42b821b8b2a8759886b564b581b5ba85a285b26598b4b19485ba64b8b5a886b5ba85b485b1856582))).map Grid.toRows)
private def box30129_10_gram31_run0 : Option (Grid 12) := box30129_10_gram31_run0Rows.map Grid.ofRows
private theorem box30129_10_gram31_run0_eq : (box30129_10_gram30_left.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b5658285ba54b861b8a9b586b5ba8565826142b2514251312085ba42b821b8b2a8759886b564b581b5ba85a285b26598b4b19485ba64b8b5a886b5ba85b485b1856582)) = box30129_10_gram31_run0 := by decide +kernel

private def box30129_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram31_run0.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b56582))).map Grid.toRows)
private def box30129_10_gram31_run32 : Option (Grid 12) := box30129_10_gram31_run32Rows.map Grid.ofRows
private theorem box30129_10_gram31_run32_eq : (box30129_10_gram31_run0.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b56582)) = box30129_10_gram31_run32 := by decide +kernel

private def box30129_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram31_run32.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062))).map Grid.toRows)
private def box30129_10_gram31_run64 : Option (Grid 12) := box30129_10_gram31_run64Rows.map Grid.ofRows
private theorem box30129_10_gram31_run64_eq : (box30129_10_gram31_run32.bind (run row30129Orientation.signs 32 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062)) = box30129_10_gram31_run64 := by decide +kernel

private def box30129_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram31_run64.bind (run row30129Orientation.signs 12 0x5097908798b570857063905280527642504280b150b187a1))).map Grid.toRows)
private def box30129_10_gram31_run96 : Option (Grid 12) := box30129_10_gram31_run96Rows.map Grid.ofRows
private theorem box30129_10_gram31_run96_eq : (box30129_10_gram31_run64.bind (run row30129Orientation.signs 12 0x5097908798b570857063905280527642504280b150b187a1)) = box30129_10_gram31_run96 := by decide +kernel

private theorem box30129_10_gram31_run : box30129_10_gram30_left.bind (run row30129Orientation.signs 108 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b5658285ba54b861b8a9b586b5ba8565826142b2514251312085ba42b821b8b2a8759886b564b581b5ba85a285b26598b4b19485ba64b8b5a886b5ba85b485b1856582) = box30129_10_gram31_run96 :=
  run_from_eq row30129Orientation.signs 32 76 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b5658285ba54b861b8a9b586b5ba8565826142b2514251312085ba42b821b8b2a8759886b564b581b5ba85a285b26598b4b19485ba64b8b5a886b5ba85b485b1856582 box30129_10_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 44 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b56582 box30129_10_gram31_run32_eq (run_from_eq row30129Orientation.signs 32 12 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062 box30129_10_gram31_run64_eq (box30129_10_gram31_run96_eq)))

def box30129_10_gram31 : Tree 12 := .close 108 0x5097908798b570857063905280527642504280b150b187a1b081645175807120612085ba42b890a780a7a0b560b572a5ba857264b0547063b062406260524052764250b1a081645171807230a285b26570636582b0628062615280526052764287a150616451b25142515021321085ba54b842b8729898b586b564b5a1b581b561b521b572a57195ba85a285b26591546582615286b5658285ba54b861b8a9b586b5ba8565826142b2514251312085ba42b821b8b2a8759886b564b581b5ba85a285b26598b4b19485ba64b8b5a886b5ba85b485b1856582
private theorem box30129_10_gram31_checked : box30129_10_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram31_run (by decide +kernel)

private def box30129_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram30_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652))).map Grid.toRows)
private def box30129_10_gram32_run0 : Option (Grid 12) := box30129_10_gram32_run0Rows.map Grid.ofRows
private theorem box30129_10_gram32_run0_eq : (box30129_10_gram30_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652)) = box30129_10_gram32_run0 := by decide +kernel

private theorem box30129_10_gram32_run : box30129_10_gram30_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652) = box30129_10_gram32_run0 :=
  box30129_10_gram32_run0_eq

private def box30129_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram32_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram32_left : Option (Grid 12) := box30129_10_gram32_leftRows.map Grid.ofRows
private theorem box30129_10_gram32_left_eq : splitChild? row30129Orientation.signs box30129_10_gram32_run0 0 0 4 5 (94945605382629) false = box30129_10_gram32_left := by decide +kernel

private def box30129_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram32_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram32_right : Option (Grid 12) := box30129_10_gram32_rightRows.map Grid.ofRows
private theorem box30129_10_gram32_right_eq : splitChild? row30129Orientation.signs box30129_10_gram32_run0 0 0 4 5 (94945605382629) true = box30129_10_gram32_right := by decide +kernel

private def box30129_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram32_left.bind (run row30129Orientation.signs 6 0x425171957594219491544251))).map Grid.toRows)
private def box30129_10_gram33_run0 : Option (Grid 12) := box30129_10_gram33_run0Rows.map Grid.ofRows
private theorem box30129_10_gram33_run0_eq : (box30129_10_gram32_left.bind (run row30129Orientation.signs 6 0x425171957594219491544251)) = box30129_10_gram33_run0 := by decide +kernel

private theorem box30129_10_gram33_run : box30129_10_gram32_left.bind (run row30129Orientation.signs 6 0x425171957594219491544251) = box30129_10_gram33_run0 :=
  box30129_10_gram33_run0_eq

private def box30129_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram33_run0 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram33_left : Option (Grid 12) := box30129_10_gram33_leftRows.map Grid.ofRows
private theorem box30129_10_gram33_left_eq : splitChild? row30129Orientation.signs box30129_10_gram33_run0 0 0 2 8 (-154284903463280) false = box30129_10_gram33_left := by decide +kernel

private def box30129_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram33_run0 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram33_right : Option (Grid 12) := box30129_10_gram33_rightRows.map Grid.ofRows
private theorem box30129_10_gram33_right_eq : splitChild? row30129Orientation.signs box30129_10_gram33_run0 0 0 2 8 (-154284903463280) true = box30129_10_gram33_right := by decide +kernel

private def box30129_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram33_left.bind (run row30129Orientation.signs 24 0x61baa6b886b564b5a6856152614231202154a6826582865286b564b52194658242b8b2a886b572a5a285b26565828652))).map Grid.toRows)
private def box30129_10_gram34_run0 : Option (Grid 12) := box30129_10_gram34_run0Rows.map Grid.ofRows
private theorem box30129_10_gram34_run0_eq : (box30129_10_gram33_left.bind (run row30129Orientation.signs 24 0x61baa6b886b564b5a6856152614231202154a6826582865286b564b52194658242b8b2a886b572a5a285b26565828652)) = box30129_10_gram34_run0 := by decide +kernel

private theorem box30129_10_gram34_run : box30129_10_gram33_left.bind (run row30129Orientation.signs 24 0x61baa6b886b564b5a6856152614231202154a6826582865286b564b52194658242b8b2a886b572a5a285b26565828652) = box30129_10_gram34_run0 :=
  box30129_10_gram34_run0_eq

private def box30129_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram34_run0 0 0 5 8 (-98239223521090) false).map Grid.toRows)
private def box30129_10_gram34_left : Option (Grid 12) := box30129_10_gram34_leftRows.map Grid.ofRows
private theorem box30129_10_gram34_left_eq : splitChild? row30129Orientation.signs box30129_10_gram34_run0 0 0 5 8 (-98239223521090) false = box30129_10_gram34_left := by decide +kernel

private def box30129_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram34_run0 0 0 5 8 (-98239223521090) true).map Grid.toRows)
private def box30129_10_gram34_right : Option (Grid 12) := box30129_10_gram34_rightRows.map Grid.ofRows
private theorem box30129_10_gram34_right_eq : splitChild? row30129Orientation.signs box30129_10_gram34_run0 0 0 5 8 (-98239223521090) true = box30129_10_gram34_right := by decide +kernel

private def box30129_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram34_left.bind (run row30129Orientation.signs 32 0x708570638052605287a15061712061b57195a1658165b194756472646154605460737063a6826582806240626152605276424081502164b842b886b572a5b465b26581657564726421546582865280527642645142b8b5a8b2a872a5a285b265))).map Grid.toRows)
private def box30129_10_gram35_run0 : Option (Grid 12) := box30129_10_gram35_run0Rows.map Grid.ofRows
private theorem box30129_10_gram35_run0_eq : (box30129_10_gram34_left.bind (run row30129Orientation.signs 32 0x708570638052605287a15061712061b57195a1658165b194756472646154605460737063a6826582806240626152605276424081502164b842b886b572a5b465b26581657564726421546582865280527642645142b8b5a8b2a872a5a285b265)) = box30129_10_gram35_run0 := by decide +kernel

private def box30129_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram35_run0.bind (run row30129Orientation.signs 16 0x708570638052605287a15061712061b57195a1658165b1947564726461546054))).map Grid.toRows)
private def box30129_10_gram35_run32 : Option (Grid 12) := box30129_10_gram35_run32Rows.map Grid.ofRows
private theorem box30129_10_gram35_run32_eq : (box30129_10_gram35_run0.bind (run row30129Orientation.signs 16 0x708570638052605287a15061712061b57195a1658165b1947564726461546054)) = box30129_10_gram35_run32 := by decide +kernel

private theorem box30129_10_gram35_run : box30129_10_gram34_left.bind (run row30129Orientation.signs 48 0x708570638052605287a15061712061b57195a1658165b194756472646154605460737063a6826582806240626152605276424081502164b842b886b572a5b465b26581657564726421546582865280527642645142b8b5a8b2a872a5a285b265) = box30129_10_gram35_run32 :=
  run_from_eq row30129Orientation.signs 32 16 0x708570638052605287a15061712061b57195a1658165b194756472646154605460737063a6826582806240626152605276424081502164b842b886b572a5b465b26581657564726421546582865280527642645142b8b5a8b2a872a5a285b265 box30129_10_gram35_run0_eq (box30129_10_gram35_run32_eq)

def box30129_10_gram35 : Tree 12 := .close 48 0x708570638052605287a15061712061b57195a1658165b194756472646154605460737063a6826582806240626152605276424081502164b842b886b572a5b465b26581657564726421546582865280527642645142b8b5a8b2a872a5a285b265
private theorem box30129_10_gram35_checked : box30129_10_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram35_run (by decide +kernel)

private def box30129_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram34_right.bind (run row30129Orientation.signs 32 0x70858065876475647063865280526052764250616451502164b886b572a560857564726461542154607365828652615280527642502164b842b8b28686b572a5b285a285b465756472647654658280628652603264513210))).map Grid.toRows)
private def box30129_10_gram36_run0 : Option (Grid 12) := box30129_10_gram36_run0Rows.map Grid.ofRows
private theorem box30129_10_gram36_run0_eq : (box30129_10_gram34_right.bind (run row30129Orientation.signs 32 0x70858065876475647063865280526052764250616451502164b886b572a560857564726461542154607365828652615280527642502164b842b8b28686b572a5b285a285b465756472647654658280628652603264513210)) = box30129_10_gram36_run0 := by decide +kernel

private def box30129_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram36_run0.bind (run row30129Orientation.signs 12 0x708580658764756470638652805260527642506164515021))).map Grid.toRows)
private def box30129_10_gram36_run32 : Option (Grid 12) := box30129_10_gram36_run32Rows.map Grid.ofRows
private theorem box30129_10_gram36_run32_eq : (box30129_10_gram36_run0.bind (run row30129Orientation.signs 12 0x708580658764756470638652805260527642506164515021)) = box30129_10_gram36_run32 := by decide +kernel

private theorem box30129_10_gram36_run : box30129_10_gram34_right.bind (run row30129Orientation.signs 44 0x70858065876475647063865280526052764250616451502164b886b572a560857564726461542154607365828652615280527642502164b842b8b28686b572a5b285a285b465756472647654658280628652603264513210) = box30129_10_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x70858065876475647063865280526052764250616451502164b886b572a560857564726461542154607365828652615280527642502164b842b8b28686b572a5b285a285b465756472647654658280628652603264513210 box30129_10_gram36_run0_eq (box30129_10_gram36_run32_eq)

def box30129_10_gram36 : Tree 12 := .close 44 0x70858065876475647063865280526052764250616451502164b886b572a560857564726461542154607365828652615280527642502164b842b8b28686b572a5b285a285b465756472647654658280628652603264513210
private theorem box30129_10_gram36_checked : box30129_10_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram36_run (by decide +kernel)

def box30129_10_gram34 : Tree 12 := .split 24 0x61baa6b886b564b5a6856152614231202154a6826582865286b564b52194658242b8b2a886b572a5a285b26565828652 5 8 (-98239223521090) box30129_10_gram35 box30129_10_gram36
private theorem box30129_10_gram34_checked : box30129_10_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram34_run box30129_10_gram34_left_eq box30129_10_gram34_right_eq box30129_10_gram35_checked box30129_10_gram36_checked

private def box30129_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram33_right.bind (run row30129Orientation.signs 32 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b2947654658240626052504142b886b564b56485b265b29465824062605250213120321042b886b564b56485b265b2942154658242b886b5b265b294658242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_10_gram37_run0 : Option (Grid 12) := box30129_10_gram37_run0Rows.map Grid.ofRows
private theorem box30129_10_gram37_run0_eq : (box30129_10_gram33_right.bind (run row30129Orientation.signs 32 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b2947654658240626052504142b886b564b56485b265b29465824062605250213120321042b886b564b56485b265b2942154658242b886b5b265b294658242b8b2a886b572a5a285b2656582)) = box30129_10_gram37_run0 := by decide +kernel

private def box30129_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram37_run0.bind (run row30129Orientation.signs 32 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b29476546582406260525041))).map Grid.toRows)
private def box30129_10_gram37_run32 : Option (Grid 12) := box30129_10_gram37_run32Rows.map Grid.ofRows
private theorem box30129_10_gram37_run32_eq : (box30129_10_gram37_run0.bind (run row30129Orientation.signs 32 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b29476546582406260525041)) = box30129_10_gram37_run32 := by decide +kernel

private def box30129_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram37_run32.bind (run row30129Orientation.signs 19 0x7063764264517041763071206120721072a57195705460546073706340626052405276425042))).map Grid.toRows)
private def box30129_10_gram37_run64 : Option (Grid 12) := box30129_10_gram37_run64Rows.map Grid.ofRows
private theorem box30129_10_gram37_run64_eq : (box30129_10_gram37_run32.bind (run row30129Orientation.signs 19 0x7063764264517041763071206120721072a57195705460546073706340626052405276425042)) = box30129_10_gram37_run64 := by decide +kernel

private theorem box30129_10_gram37_run : box30129_10_gram33_right.bind (run row30129Orientation.signs 83 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b2947654658240626052504142b886b564b56485b265b29465824062605250213120321042b886b564b56485b265b2942154658242b886b5b265b294658242b8b2a886b572a5a285b2656582) = box30129_10_gram37_run64 :=
  run_from_eq row30129Orientation.signs 32 51 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b2947654658240626052504142b886b564b56485b265b29465824062605250213120321042b886b564b56485b265b2942154658242b886b5b265b294658242b8b2a886b572a5a285b2656582 box30129_10_gram37_run0_eq (run_from_eq row30129Orientation.signs 32 19 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b29476546582406260525041 box30129_10_gram37_run32_eq (box30129_10_gram37_run64_eq))

def box30129_10_gram37 : Tree 12 := .close 83 0x7063764264517041763071206120721072a571957054605460737063406260524052764250427041504175806450723071207210321064b5725470636582806240628052605240528742504250413120321042b886b564b5b265b2947654658240626052504142b886b564b56485b265b29465824062605250213120321042b886b564b56485b265b2942154658242b886b5b265b294658242b8b2a886b572a5a285b2656582
private theorem box30129_10_gram37_checked : box30129_10_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram37_run (by decide +kernel)

def box30129_10_gram33 : Tree 12 := .split 6 0x425171957594219491544251 2 8 (-154284903463280) box30129_10_gram34 box30129_10_gram37
private theorem box30129_10_gram33_checked : box30129_10_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram33_run box30129_10_gram33_left_eq box30129_10_gram33_right_eq box30129_10_gram34_checked box30129_10_gram37_checked

private def box30129_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram32_right.bind (run row30129Orientation.signs 7 0x81b5b1944251b48575a421949154))).map Grid.toRows)
private def box30129_10_gram38_run0 : Option (Grid 12) := box30129_10_gram38_run0Rows.map Grid.ofRows
private theorem box30129_10_gram38_run0_eq : (box30129_10_gram32_right.bind (run row30129Orientation.signs 7 0x81b5b1944251b48575a421949154)) = box30129_10_gram38_run0 := by decide +kernel

private theorem box30129_10_gram38_run : box30129_10_gram32_right.bind (run row30129Orientation.signs 7 0x81b5b1944251b48575a421949154) = box30129_10_gram38_run0 :=
  box30129_10_gram38_run0_eq

private def box30129_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram38_run0 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram38_left : Option (Grid 12) := box30129_10_gram38_leftRows.map Grid.ofRows
private theorem box30129_10_gram38_left_eq : splitChild? row30129Orientation.signs box30129_10_gram38_run0 0 0 2 8 (-154284903463280) false = box30129_10_gram38_left := by decide +kernel

private def box30129_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram38_run0 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram38_right : Option (Grid 12) := box30129_10_gram38_rightRows.map Grid.ofRows
private theorem box30129_10_gram38_right_eq : splitChild? row30129Orientation.signs box30129_10_gram38_run0 0 0 2 8 (-154284903463280) true = box30129_10_gram38_right := by decide +kernel

private def box30129_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram38_left.bind (run row30129Orientation.signs 32 0x21b5b26565b4b19465b1b561645164b886b5b465b194615265b1b465b194615265b1645161b5b465b16565826152645161baa6b864b886b5a682658286526152614286b564b52154658242b8b2a886b5a285b26565828652))).map Grid.toRows)
private def box30129_10_gram39_run0 : Option (Grid 12) := box30129_10_gram39_run0Rows.map Grid.ofRows
private theorem box30129_10_gram39_run0_eq : (box30129_10_gram38_left.bind (run row30129Orientation.signs 32 0x21b5b26565b4b19465b1b561645164b886b5b465b194615265b1b465b194615265b1645161b5b465b16565826152645161baa6b864b886b5a682658286526152614286b564b52154658242b8b2a886b5a285b26565828652)) = box30129_10_gram39_run0 := by decide +kernel

private def box30129_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram39_run0.bind (run row30129Orientation.signs 12 0x21b5b26565b4b19465b1b561645164b886b5b465b1946152))).map Grid.toRows)
private def box30129_10_gram39_run32 : Option (Grid 12) := box30129_10_gram39_run32Rows.map Grid.ofRows
private theorem box30129_10_gram39_run32_eq : (box30129_10_gram39_run0.bind (run row30129Orientation.signs 12 0x21b5b26565b4b19465b1b561645164b886b5b465b1946152)) = box30129_10_gram39_run32 := by decide +kernel

private theorem box30129_10_gram39_run : box30129_10_gram38_left.bind (run row30129Orientation.signs 44 0x21b5b26565b4b19465b1b561645164b886b5b465b194615265b1b465b194615265b1645161b5b465b16565826152645161baa6b864b886b5a682658286526152614286b564b52154658242b8b2a886b5a285b26565828652) = box30129_10_gram39_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x21b5b26565b4b19465b1b561645164b886b5b465b194615265b1b465b194615265b1645161b5b465b16565826152645161baa6b864b886b5a682658286526152614286b564b52154658242b8b2a886b5a285b26565828652 box30129_10_gram39_run0_eq (box30129_10_gram39_run32_eq)

def box30129_10_gram39 : Tree 12 := .close 44 0x21b5b26565b4b19465b1b561645164b886b5b465b194615265b1b465b194615265b1645161b5b465b16565826152645161baa6b864b886b5a682658286526152614286b564b52154658242b8b2a886b5a285b26565828652
private theorem box30129_10_gram39_checked : box30129_10_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram39_run (by decide +kernel)

private def box30129_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram38_right.bind (run row30129Orientation.signs 32 0x60736042407170417180719575647063658280624062805260528742764264514051504161ba86b564b56582406261526052a642614250424051502142b886b564b56485b26572a4b29421946582a45242b8b2a8a6b586b572a5a285b2656582))).map Grid.toRows)
private def box30129_10_gram40_run0 : Option (Grid 12) := box30129_10_gram40_run0Rows.map Grid.ofRows
private theorem box30129_10_gram40_run0_eq : (box30129_10_gram38_right.bind (run row30129Orientation.signs 32 0x60736042407170417180719575647063658280624062805260528742764264514051504161ba86b564b56582406261526052a642614250424051502142b886b564b56485b26572a4b29421946582a45242b8b2a8a6b586b572a5a285b2656582)) = box30129_10_gram40_run0 := by decide +kernel

private def box30129_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram40_run0.bind (run row30129Orientation.signs 16 0x6073604240717041718071957564706365828062406280526052874276426451))).map Grid.toRows)
private def box30129_10_gram40_run32 : Option (Grid 12) := box30129_10_gram40_run32Rows.map Grid.ofRows
private theorem box30129_10_gram40_run32_eq : (box30129_10_gram40_run0.bind (run row30129Orientation.signs 16 0x6073604240717041718071957564706365828062406280526052874276426451)) = box30129_10_gram40_run32 := by decide +kernel

private theorem box30129_10_gram40_run : box30129_10_gram38_right.bind (run row30129Orientation.signs 48 0x60736042407170417180719575647063658280624062805260528742764264514051504161ba86b564b56582406261526052a642614250424051502142b886b564b56485b26572a4b29421946582a45242b8b2a8a6b586b572a5a285b2656582) = box30129_10_gram40_run32 :=
  run_from_eq row30129Orientation.signs 32 16 0x60736042407170417180719575647063658280624062805260528742764264514051504161ba86b564b56582406261526052a642614250424051502142b886b564b56485b26572a4b29421946582a45242b8b2a8a6b586b572a5a285b2656582 box30129_10_gram40_run0_eq (box30129_10_gram40_run32_eq)

def box30129_10_gram40 : Tree 12 := .close 48 0x60736042407170417180719575647063658280624062805260528742764264514051504161ba86b564b56582406261526052a642614250424051502142b886b564b56485b26572a4b29421946582a45242b8b2a8a6b586b572a5a285b2656582
private theorem box30129_10_gram40_checked : box30129_10_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram40_run (by decide +kernel)

def box30129_10_gram38 : Tree 12 := .split 7 0x81b5b1944251b48575a421949154 2 8 (-154284903463280) box30129_10_gram39 box30129_10_gram40
private theorem box30129_10_gram38_checked : box30129_10_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram38_run box30129_10_gram38_left_eq box30129_10_gram38_right_eq box30129_10_gram39_checked box30129_10_gram40_checked

def box30129_10_gram32 : Tree 12 := .split 9 0x219464b842b8ba85b285b185b26565828652 4 5 (94945605382629) box30129_10_gram33 box30129_10_gram38
private theorem box30129_10_gram32_checked : box30129_10_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram32_run box30129_10_gram32_left_eq box30129_10_gram32_right_eq box30129_10_gram33_checked box30129_10_gram38_checked

def box30129_10_gram30 : Tree 12 := .split 0 0x0 5 8 (-111676104192289) box30129_10_gram31 box30129_10_gram32
private theorem box30129_10_gram30_checked : box30129_10_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram30_run box30129_10_gram30_left_eq box30129_10_gram30_right_eq box30129_10_gram31_checked box30129_10_gram32_checked

def box30129_10_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-172140495013778) box30129_10_gram19 box30129_10_gram30
theorem box30129_10_gram18_checked : box30129_10_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram18_run box30129_10_gram18_left_eq box30129_10_gram18_right_eq box30129_10_gram19_checked box30129_10_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
