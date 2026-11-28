module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_12_gram23_run : box30129_12_gram22_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram22_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram22_left

private def box30129_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram22_left 0 0 5 8 (-112005209142664) false).map Grid.toRows)
private def box30129_12_gram23_left : Option (Grid 12) := box30129_12_gram23_leftRows.map Grid.ofRows
private theorem box30129_12_gram23_left_eq : splitChild? row30129Orientation.signs box30129_12_gram22_left 0 0 5 8 (-112005209142664) false = box30129_12_gram23_left := by decide +kernel

private def box30129_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram22_left 0 0 5 8 (-112005209142664) true).map Grid.toRows)
private def box30129_12_gram23_right : Option (Grid 12) := box30129_12_gram23_rightRows.map Grid.ofRows
private theorem box30129_12_gram23_right_eq : splitChild? row30129Orientation.signs box30129_12_gram22_left 0 0 5 8 (-112005209142664) true = box30129_12_gram23_right := by decide +kernel

private def box30129_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram23_left.bind (run row30129Orientation.signs 32 0x86b161206085806560548052508140815061502161baa6b864b886b5a1b581b521b5ba85b26565828652615285ba21baa6b586b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_12_gram24_run0 : Option (Grid 12) := box30129_12_gram24_run0Rows.map Grid.ofRows
private theorem box30129_12_gram24_run0_eq : (box30129_12_gram23_left.bind (run row30129Orientation.signs 32 0x86b161206085806560548052508140815061502161baa6b864b886b5a1b581b521b5ba85b26565828652615285ba21baa6b586b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185)) = box30129_12_gram24_run0 := by decide +kernel

private def box30129_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram24_run0.bind (run row30129Orientation.signs 10 0x86b1612060858065605480525081408150615021))).map Grid.toRows)
private def box30129_12_gram24_run32 : Option (Grid 12) := box30129_12_gram24_run32Rows.map Grid.ofRows
private theorem box30129_12_gram24_run32_eq : (box30129_12_gram24_run0.bind (run row30129Orientation.signs 10 0x86b1612060858065605480525081408150615021)) = box30129_12_gram24_run32 := by decide +kernel

private theorem box30129_12_gram24_run : box30129_12_gram23_left.bind (run row30129Orientation.signs 42 0x86b161206085806560548052508140815061502161baa6b864b886b5a1b581b521b5ba85b26565828652615285ba21baa6b586b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185) = box30129_12_gram24_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x86b161206085806560548052508140815061502161baa6b864b886b5a1b581b521b5ba85b26565828652615285ba21baa6b586b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185 box30129_12_gram24_run0_eq (box30129_12_gram24_run32_eq)

def box30129_12_gram24 : Tree 12 := .close 42 0x86b161206085806560548052508140815061502161baa6b864b886b5a1b581b521b5ba85b26565828652615285ba21baa6b586b5ba85a285b265658285ba86b5ba85b19465828652805285bab5a8ba85b485b185
private theorem box30129_12_gram24_checked : box30129_12_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram24_run (by decide +kernel)

private theorem box30129_12_gram25_run : box30129_12_gram23_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram23_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram23_right

private def box30129_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram23_right 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram25_left : Option (Grid 12) := box30129_12_gram25_leftRows.map Grid.ofRows
private theorem box30129_12_gram25_left_eq : splitChild? row30129Orientation.signs box30129_12_gram23_right 0 0 4 5 (95538004748940) false = box30129_12_gram25_left := by decide +kernel

private def box30129_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram23_right 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram25_right : Option (Grid 12) := box30129_12_gram25_rightRows.map Grid.ofRows
private theorem box30129_12_gram25_right_eq : splitChild? row30129Orientation.signs box30129_12_gram23_right 0 0 4 5 (95538004748940) true = box30129_12_gram25_right := by decide +kernel

private theorem box30129_12_gram26_run : box30129_12_gram25_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram25_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram25_left

private def box30129_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram25_left 0 0 2 8 (-191142018592211) false).map Grid.toRows)
private def box30129_12_gram26_left : Option (Grid 12) := box30129_12_gram26_leftRows.map Grid.ofRows
private theorem box30129_12_gram26_left_eq : splitChild? row30129Orientation.signs box30129_12_gram25_left 0 0 2 8 (-191142018592211) false = box30129_12_gram26_left := by decide +kernel

private def box30129_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram25_left 0 0 2 8 (-191142018592211) true).map Grid.toRows)
private def box30129_12_gram26_right : Option (Grid 12) := box30129_12_gram26_rightRows.map Grid.ofRows
private theorem box30129_12_gram26_right_eq : splitChild? row30129Orientation.signs box30129_12_gram25_left 0 0 2 8 (-191142018592211) true = box30129_12_gram26_right := by decide +kernel

private def box30129_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram26_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram27_run0 : Option (Grid 12) := box30129_12_gram27_run0Rows.map Grid.ofRows
private theorem box30129_12_gram27_run0_eq : (box30129_12_gram26_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram27_run0 := by decide +kernel

private theorem box30129_12_gram27_run : box30129_12_gram26_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram27_run0 :=
  box30129_12_gram27_run0_eq

private def box30129_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram27_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram27_left : Option (Grid 12) := box30129_12_gram27_leftRows.map Grid.ofRows
private theorem box30129_12_gram27_left_eq : splitChild? row30129Orientation.signs box30129_12_gram27_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram27_left := by decide +kernel

private def box30129_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram27_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram27_right : Option (Grid 12) := box30129_12_gram27_rightRows.map Grid.ofRows
private theorem box30129_12_gram27_right_eq : splitChild? row30129Orientation.signs box30129_12_gram27_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram27_right := by decide +kernel

private def box30129_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram27_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652))).map Grid.toRows)
private def box30129_12_gram28_run0 : Option (Grid 12) := box30129_12_gram28_run0Rows.map Grid.ofRows
private theorem box30129_12_gram28_run0_eq : (box30129_12_gram27_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652)) = box30129_12_gram28_run0 := by decide +kernel

private theorem box30129_12_gram28_run : box30129_12_gram27_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652) = box30129_12_gram28_run0 :=
  box30129_12_gram28_run0_eq

def box30129_12_gram28 : Tree 12 := .close 6 0x865265b8b5a886b565828652
private theorem box30129_12_gram28_checked : box30129_12_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram28_run (by decide +kernel)

private def box30129_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram27_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_12_gram29_run0 : Option (Grid 12) := box30129_12_gram29_run0Rows.map Grid.ofRows
private theorem box30129_12_gram29_run0_eq : (box30129_12_gram27_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_12_gram29_run0 := by decide +kernel

private theorem box30129_12_gram29_run : box30129_12_gram27_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_12_gram29_run0 :=
  box30129_12_gram29_run0_eq

def box30129_12_gram29 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_12_gram29_checked : box30129_12_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram29_run (by decide +kernel)

def box30129_12_gram27 : Tree 12 := .split 2 0x65828652 5 8 (-98993844978408) box30129_12_gram28 box30129_12_gram29
private theorem box30129_12_gram27_checked : box30129_12_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram27_run box30129_12_gram27_left_eq box30129_12_gram27_right_eq box30129_12_gram28_checked box30129_12_gram29_checked

private def box30129_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram26_right.bind (run row30129Orientation.signs 8 0x6582865286b56582865286b565828652))).map Grid.toRows)
private def box30129_12_gram30_run0 : Option (Grid 12) := box30129_12_gram30_run0Rows.map Grid.ofRows
private theorem box30129_12_gram30_run0_eq : (box30129_12_gram26_right.bind (run row30129Orientation.signs 8 0x6582865286b56582865286b565828652)) = box30129_12_gram30_run0 := by decide +kernel

private theorem box30129_12_gram30_run : box30129_12_gram26_right.bind (run row30129Orientation.signs 8 0x6582865286b56582865286b565828652) = box30129_12_gram30_run0 :=
  box30129_12_gram30_run0_eq

private def box30129_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram30_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram30_left : Option (Grid 12) := box30129_12_gram30_leftRows.map Grid.ofRows
private theorem box30129_12_gram30_left_eq : splitChild? row30129Orientation.signs box30129_12_gram30_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram30_left := by decide +kernel

private def box30129_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram30_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram30_right : Option (Grid 12) := box30129_12_gram30_rightRows.map Grid.ofRows
private theorem box30129_12_gram30_right_eq : splitChild? row30129Orientation.signs box30129_12_gram30_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram30_right := by decide +kernel

private def box30129_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram30_left.bind (run row30129Orientation.signs 32 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b28686b572a5a6856485a465756472647654a68265828652615221baa6b864b8a2b842b8b28686b581b572a5ba85648575a4b1946582b5a8b2a886b5b485a2856582))).map Grid.toRows)
private def box30129_12_gram31_run0 : Option (Grid 12) := box30129_12_gram31_run0Rows.map Grid.ofRows
private theorem box30129_12_gram31_run0_eq : (box30129_12_gram30_left.bind (run row30129Orientation.signs 32 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b28686b572a5a6856485a465756472647654a68265828652615221baa6b864b8a2b842b8b28686b581b572a5ba85648575a4b1946582b5a8b2a886b5b485a2856582)) = box30129_12_gram31_run0 := by decide +kernel

private def box30129_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram31_run0.bind (run row30129Orientation.signs 32 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b286))).map Grid.toRows)
private def box30129_12_gram31_run32 : Option (Grid 12) := box30129_12_gram31_run32Rows.map Grid.ofRows
private theorem box30129_12_gram31_run32_eq : (box30129_12_gram31_run0.bind (run row30129Orientation.signs 32 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b286)) = box30129_12_gram31_run32 := by decide +kernel

private def box30129_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram31_run32.bind (run row30129Orientation.signs 3 0x721021b572a5))).map Grid.toRows)
private def box30129_12_gram31_run64 : Option (Grid 12) := box30129_12_gram31_run64Rows.map Grid.ofRows
private theorem box30129_12_gram31_run64_eq : (box30129_12_gram31_run32.bind (run row30129Orientation.signs 3 0x721021b572a5)) = box30129_12_gram31_run64 := by decide +kernel

private theorem box30129_12_gram31_run : box30129_12_gram30_left.bind (run row30129Orientation.signs 67 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b28686b572a5a6856485a465756472647654a68265828652615221baa6b864b8a2b842b8b28686b581b572a5ba85648575a4b1946582b5a8b2a886b5b485a2856582) = box30129_12_gram31_run64 :=
  run_from_eq row30129Orientation.signs 32 35 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b28686b572a5a6856485a465756472647654a68265828652615221baa6b864b8a2b842b8b28686b581b572a5ba85648575a4b1946582b5a8b2a886b5b485a2856582 box30129_12_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 3 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b286 box30129_12_gram31_run32_eq (box30129_12_gram31_run64_eq))

def box30129_12_gram31 : Tree 12 := .close 67 0x721021b572a57195a26575a471a4b194706360a1b451b1a6b586b28686b576a5a685a465a165768460736582a06286526152a0527642a6b864b8a2b842b861b842a8b1a6b28686b572a5a6856485a465756472647654a68265828652615221baa6b864b8a2b842b8b28686b581b572a5ba85648575a4b1946582b5a8b2a886b5b485a2856582
private theorem box30129_12_gram31_checked : box30129_12_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram31_run (by decide +kernel)

private def box30129_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram30_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652))).map Grid.toRows)
private def box30129_12_gram32_run0 : Option (Grid 12) := box30129_12_gram32_run0Rows.map Grid.ofRows
private theorem box30129_12_gram32_run0_eq : (box30129_12_gram30_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652)) = box30129_12_gram32_run0 := by decide +kernel

private theorem box30129_12_gram32_run : box30129_12_gram30_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652) = box30129_12_gram32_run0 :=
  box30129_12_gram32_run0_eq

def box30129_12_gram32 : Tree 12 := .close 5 0x856265b886b565828652
private theorem box30129_12_gram32_checked : box30129_12_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram32_run (by decide +kernel)

def box30129_12_gram30 : Tree 12 := .split 8 0x6582865286b56582865286b565828652 5 8 (-98993844978408) box30129_12_gram31 box30129_12_gram32
private theorem box30129_12_gram30_checked : box30129_12_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram30_run box30129_12_gram30_left_eq box30129_12_gram30_right_eq box30129_12_gram31_checked box30129_12_gram32_checked

def box30129_12_gram26 : Tree 12 := .split 0 0x0 2 8 (-191142018592211) box30129_12_gram27 box30129_12_gram30
private theorem box30129_12_gram26_checked : box30129_12_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram26_run box30129_12_gram26_left_eq box30129_12_gram26_right_eq box30129_12_gram27_checked box30129_12_gram30_checked

private def box30129_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram25_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_12_gram33_run0 : Option (Grid 12) := box30129_12_gram33_run0Rows.map Grid.ofRows
private theorem box30129_12_gram33_run0_eq : (box30129_12_gram25_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_12_gram33_run0 := by decide +kernel

private theorem box30129_12_gram33_run : box30129_12_gram25_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_12_gram33_run0 :=
  box30129_12_gram33_run0_eq

private def box30129_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram33_run0 0 0 2 8 (-191142018592211) false).map Grid.toRows)
private def box30129_12_gram33_left : Option (Grid 12) := box30129_12_gram33_leftRows.map Grid.ofRows
private theorem box30129_12_gram33_left_eq : splitChild? row30129Orientation.signs box30129_12_gram33_run0 0 0 2 8 (-191142018592211) false = box30129_12_gram33_left := by decide +kernel

private def box30129_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram33_run0 0 0 2 8 (-191142018592211) true).map Grid.toRows)
private def box30129_12_gram33_right : Option (Grid 12) := box30129_12_gram33_rightRows.map Grid.ofRows
private theorem box30129_12_gram33_right_eq : splitChild? row30129Orientation.signs box30129_12_gram33_run0 0 0 2 8 (-191142018592211) true = box30129_12_gram33_right := by decide +kernel

private def box30129_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram33_left.bind (run row30129Orientation.signs 15 0xa6b864b886b56582865286b56582865286b5658286b56582865265828652))).map Grid.toRows)
private def box30129_12_gram34_run0 : Option (Grid 12) := box30129_12_gram34_run0Rows.map Grid.ofRows
private theorem box30129_12_gram34_run0_eq : (box30129_12_gram33_left.bind (run row30129Orientation.signs 15 0xa6b864b886b56582865286b56582865286b5658286b56582865265828652)) = box30129_12_gram34_run0 := by decide +kernel

private theorem box30129_12_gram34_run : box30129_12_gram33_left.bind (run row30129Orientation.signs 15 0xa6b864b886b56582865286b56582865286b5658286b56582865265828652) = box30129_12_gram34_run0 :=
  box30129_12_gram34_run0_eq

private def box30129_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram34_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram34_left : Option (Grid 12) := box30129_12_gram34_leftRows.map Grid.ofRows
private theorem box30129_12_gram34_left_eq : splitChild? row30129Orientation.signs box30129_12_gram34_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram34_left := by decide +kernel

private def box30129_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram34_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram34_right : Option (Grid 12) := box30129_12_gram34_rightRows.map Grid.ofRows
private theorem box30129_12_gram34_right_eq : splitChild? row30129Orientation.signs box30129_12_gram34_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram34_right := by decide +kernel

private def box30129_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram34_left.bind (run row30129Orientation.signs 8 0x54b664b5b4856485b584658465828652))).map Grid.toRows)
private def box30129_12_gram35_run0 : Option (Grid 12) := box30129_12_gram35_run0Rows.map Grid.ofRows
private theorem box30129_12_gram35_run0_eq : (box30129_12_gram34_left.bind (run row30129Orientation.signs 8 0x54b664b5b4856485b584658465828652)) = box30129_12_gram35_run0 := by decide +kernel

private theorem box30129_12_gram35_run : box30129_12_gram34_left.bind (run row30129Orientation.signs 8 0x54b664b5b4856485b584658465828652) = box30129_12_gram35_run0 :=
  box30129_12_gram35_run0_eq

def box30129_12_gram35 : Tree 12 := .close 8 0x54b664b5b4856485b584658465828652
private theorem box30129_12_gram35_checked : box30129_12_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram35_run (by decide +kernel)

private def box30129_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram34_right.bind (run row30129Orientation.signs 12 0x615221ba65b861b861a8b28686b581b5ba85a285b1852185))).map Grid.toRows)
private def box30129_12_gram36_run0 : Option (Grid 12) := box30129_12_gram36_run0Rows.map Grid.ofRows
private theorem box30129_12_gram36_run0_eq : (box30129_12_gram34_right.bind (run row30129Orientation.signs 12 0x615221ba65b861b861a8b28686b581b5ba85a285b1852185)) = box30129_12_gram36_run0 := by decide +kernel

private theorem box30129_12_gram36_run : box30129_12_gram34_right.bind (run row30129Orientation.signs 12 0x615221ba65b861b861a8b28686b581b5ba85a285b1852185) = box30129_12_gram36_run0 :=
  box30129_12_gram36_run0_eq

def box30129_12_gram36 : Tree 12 := .close 12 0x615221ba65b861b861a8b28686b581b5ba85a285b1852185
private theorem box30129_12_gram36_checked : box30129_12_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram36_run (by decide +kernel)

def box30129_12_gram34 : Tree 12 := .split 15 0xa6b864b886b56582865286b56582865286b5658286b56582865265828652 5 8 (-98993844978408) box30129_12_gram35 box30129_12_gram36
private theorem box30129_12_gram34_checked : box30129_12_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram34_run box30129_12_gram34_left_eq box30129_12_gram34_right_eq box30129_12_gram35_checked box30129_12_gram36_checked

private def box30129_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram33_right.bind (run row30129Orientation.signs 17 0x86b56582865286b56582865286b521946582865242b886b5b26565828652b2a8a285))).map Grid.toRows)
private def box30129_12_gram37_run0 : Option (Grid 12) := box30129_12_gram37_run0Rows.map Grid.ofRows
private theorem box30129_12_gram37_run0_eq : (box30129_12_gram33_right.bind (run row30129Orientation.signs 17 0x86b56582865286b56582865286b521946582865242b886b5b26565828652b2a8a285)) = box30129_12_gram37_run0 := by decide +kernel

private theorem box30129_12_gram37_run : box30129_12_gram33_right.bind (run row30129Orientation.signs 17 0x86b56582865286b56582865286b521946582865242b886b5b26565828652b2a8a285) = box30129_12_gram37_run0 :=
  box30129_12_gram37_run0_eq

private def box30129_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram37_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram37_left : Option (Grid 12) := box30129_12_gram37_leftRows.map Grid.ofRows
private theorem box30129_12_gram37_left_eq : splitChild? row30129Orientation.signs box30129_12_gram37_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram37_left := by decide +kernel

private def box30129_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram37_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram37_right : Option (Grid 12) := box30129_12_gram37_rightRows.map Grid.ofRows
private theorem box30129_12_gram37_right_eq : splitChild? row30129Orientation.signs box30129_12_gram37_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram37_right := by decide +kernel

private def box30129_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram37_left.bind (run row30129Orientation.signs 24 0xa285a265826565846582a64286b1a6b864b842b861b8b2a886b581b5ba85a4856485a2854285b185b584658286526152))).map Grid.toRows)
private def box30129_12_gram38_run0 : Option (Grid 12) := box30129_12_gram38_run0Rows.map Grid.ofRows
private theorem box30129_12_gram38_run0_eq : (box30129_12_gram37_left.bind (run row30129Orientation.signs 24 0xa285a265826565846582a64286b1a6b864b842b861b8b2a886b581b5ba85a4856485a2854285b185b584658286526152)) = box30129_12_gram38_run0 := by decide +kernel

private theorem box30129_12_gram38_run : box30129_12_gram37_left.bind (run row30129Orientation.signs 24 0xa285a265826565846582a64286b1a6b864b842b861b8b2a886b581b5ba85a4856485a2854285b185b584658286526152) = box30129_12_gram38_run0 :=
  box30129_12_gram38_run0_eq

def box30129_12_gram38 : Tree 12 := .close 24 0xa285a265826565846582a64286b1a6b864b842b861b8b2a886b581b5ba85a4856485a2854285b185b584658286526152
private theorem box30129_12_gram38_checked : box30129_12_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram38_run (by decide +kernel)

private def box30129_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram37_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_12_gram39_run0 : Option (Grid 12) := box30129_12_gram39_run0Rows.map Grid.ofRows
private theorem box30129_12_gram39_run0_eq : (box30129_12_gram37_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_12_gram39_run0 := by decide +kernel

private theorem box30129_12_gram39_run : box30129_12_gram37_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_12_gram39_run0 :=
  box30129_12_gram39_run0_eq

def box30129_12_gram39 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_12_gram39_checked : box30129_12_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram39_run (by decide +kernel)

def box30129_12_gram37 : Tree 12 := .split 17 0x86b56582865286b56582865286b521946582865242b886b5b26565828652b2a8a285 5 8 (-98993844978408) box30129_12_gram38 box30129_12_gram39
private theorem box30129_12_gram37_checked : box30129_12_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram37_run box30129_12_gram37_left_eq box30129_12_gram37_right_eq box30129_12_gram38_checked box30129_12_gram39_checked

def box30129_12_gram33 : Tree 12 := .split 3 0xb194b4859154 2 8 (-191142018592211) box30129_12_gram34 box30129_12_gram37
private theorem box30129_12_gram33_checked : box30129_12_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram33_run box30129_12_gram33_left_eq box30129_12_gram33_right_eq box30129_12_gram34_checked box30129_12_gram37_checked

def box30129_12_gram25 : Tree 12 := .split 0 0x0 4 5 (95538004748940) box30129_12_gram26 box30129_12_gram33
private theorem box30129_12_gram25_checked : box30129_12_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram25_run box30129_12_gram25_left_eq box30129_12_gram25_right_eq box30129_12_gram26_checked box30129_12_gram33_checked

def box30129_12_gram23 : Tree 12 := .split 0 0x0 5 8 (-112005209142664) box30129_12_gram24 box30129_12_gram25
theorem box30129_12_gram23_checked : box30129_12_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram23_run box30129_12_gram23_left_eq box30129_12_gram23_right_eq box30129_12_gram24_checked box30129_12_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
