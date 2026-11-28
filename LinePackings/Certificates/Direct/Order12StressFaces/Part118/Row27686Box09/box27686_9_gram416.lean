module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram416_run : box27686_9_gram368_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram368_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram368_right

private def box27686_9_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_right 0 0 3 7 (61209304010476) false).map Grid.toRows)
private def box27686_9_gram416_left : Option (Grid 12) := box27686_9_gram416_leftRows.map Grid.ofRows
private theorem box27686_9_gram416_left_eq : splitChild? row27686Orientation.signs box27686_9_gram368_right 0 0 3 7 (61209304010476) false = box27686_9_gram416_left := by decide +kernel

private def box27686_9_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_right 0 0 3 7 (61209304010476) true).map Grid.toRows)
private def box27686_9_gram416_right : Option (Grid 12) := box27686_9_gram416_rightRows.map Grid.ofRows
private theorem box27686_9_gram416_right_eq : splitChild? row27686Orientation.signs box27686_9_gram368_right 0 0 3 7 (61209304010476) true = box27686_9_gram416_right := by decide +kernel

private def box27686_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram416_left.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
private def box27686_9_gram417_run0 : Option (Grid 12) := box27686_9_gram417_run0Rows.map Grid.ofRows
private theorem box27686_9_gram417_run0_eq : (box27686_9_gram416_left.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_9_gram417_run0 := by decide +kernel

private theorem box27686_9_gram417_run : box27686_9_gram416_left.bind (run row27686Orientation.signs 2 0x71307031) = box27686_9_gram417_run0 :=
  box27686_9_gram417_run0_eq

private def box27686_9_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram417_run0 0 0 1 10 (158837298165003) false).map Grid.toRows)
private def box27686_9_gram417_left : Option (Grid 12) := box27686_9_gram417_leftRows.map Grid.ofRows
private theorem box27686_9_gram417_left_eq : splitChild? row27686Orientation.signs box27686_9_gram417_run0 0 0 1 10 (158837298165003) false = box27686_9_gram417_left := by decide +kernel

private def box27686_9_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram417_run0 0 0 1 10 (158837298165003) true).map Grid.toRows)
private def box27686_9_gram417_right : Option (Grid 12) := box27686_9_gram417_rightRows.map Grid.ofRows
private theorem box27686_9_gram417_right_eq : splitChild? row27686Orientation.signs box27686_9_gram417_run0 0 0 1 10 (158837298165003) true = box27686_9_gram417_right := by decide +kernel

private theorem box27686_9_gram418_run : box27686_9_gram417_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram417_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram417_left

private def box27686_9_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram417_left 0 0 1 7 (-155722442809718) false).map Grid.toRows)
private def box27686_9_gram418_left : Option (Grid 12) := box27686_9_gram418_leftRows.map Grid.ofRows
private theorem box27686_9_gram418_left_eq : splitChild? row27686Orientation.signs box27686_9_gram417_left 0 0 1 7 (-155722442809718) false = box27686_9_gram418_left := by decide +kernel

private def box27686_9_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram417_left 0 0 1 7 (-155722442809718) true).map Grid.toRows)
private def box27686_9_gram418_right : Option (Grid 12) := box27686_9_gram418_rightRows.map Grid.ofRows
private theorem box27686_9_gram418_right_eq : splitChild? row27686Orientation.signs box27686_9_gram417_left 0 0 1 7 (-155722442809718) true = box27686_9_gram418_right := by decide +kernel

private def box27686_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram418_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031))).map Grid.toRows)
private def box27686_9_gram419_run0 : Option (Grid 12) := box27686_9_gram419_run0Rows.map Grid.ofRows
private theorem box27686_9_gram419_run0_eq : (box27686_9_gram418_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031)) = box27686_9_gram419_run0 := by decide +kernel

private theorem box27686_9_gram419_run : box27686_9_gram418_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031) = box27686_9_gram419_run0 :=
  box27686_9_gram419_run0_eq

def box27686_9_gram419 : Tree 12 := .close 5 0x731071a575a175317031
private theorem box27686_9_gram419_checked : box27686_9_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram418_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram419_run (by decide +kernel)

private def box27686_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram418_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_9_gram420_run0 : Option (Grid 12) := box27686_9_gram420_run0Rows.map Grid.ofRows
private theorem box27686_9_gram420_run0_eq : (box27686_9_gram418_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_9_gram420_run0 := by decide +kernel

private theorem box27686_9_gram420_run : box27686_9_gram418_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_9_gram420_run0 :=
  box27686_9_gram420_run0_eq

private def box27686_9_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram420_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram420_left : Option (Grid 12) := box27686_9_gram420_leftRows.map Grid.ofRows
private theorem box27686_9_gram420_left_eq : splitChild? row27686Orientation.signs box27686_9_gram420_run0 0 0 3 7 (37138344233359) false = box27686_9_gram420_left := by decide +kernel

private def box27686_9_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram420_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram420_right : Option (Grid 12) := box27686_9_gram420_rightRows.map Grid.ofRows
private theorem box27686_9_gram420_right_eq : splitChild? row27686Orientation.signs box27686_9_gram420_run0 0 0 3 7 (37138344233359) true = box27686_9_gram420_right := by decide +kernel

private def box27686_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram420_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_9_gram421_run0 : Option (Grid 12) := box27686_9_gram421_run0Rows.map Grid.ofRows
private theorem box27686_9_gram421_run0_eq : (box27686_9_gram420_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_9_gram421_run0 := by decide +kernel

private theorem box27686_9_gram421_run : box27686_9_gram420_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_9_gram421_run0 :=
  box27686_9_gram421_run0_eq

private def box27686_9_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram421_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram421_left : Option (Grid 12) := box27686_9_gram421_leftRows.map Grid.ofRows
private theorem box27686_9_gram421_left_eq : splitChild? row27686Orientation.signs box27686_9_gram421_run0 0 0 1 10 (135438415910916) false = box27686_9_gram421_left := by decide +kernel

private def box27686_9_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram421_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram421_right : Option (Grid 12) := box27686_9_gram421_rightRows.map Grid.ofRows
private theorem box27686_9_gram421_right_eq : splitChild? row27686Orientation.signs box27686_9_gram421_run0 0 0 1 10 (135438415910916) true = box27686_9_gram421_right := by decide +kernel

private def box27686_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram421_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_9_gram422_run0 : Option (Grid 12) := box27686_9_gram422_run0Rows.map Grid.ofRows
private theorem box27686_9_gram422_run0_eq : (box27686_9_gram421_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_9_gram422_run0 := by decide +kernel

private theorem box27686_9_gram422_run : box27686_9_gram421_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_9_gram422_run0 :=
  box27686_9_gram422_run0_eq

private def box27686_9_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram422_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram422_left : Option (Grid 12) := box27686_9_gram422_leftRows.map Grid.ofRows
private theorem box27686_9_gram422_left_eq : splitChild? row27686Orientation.signs box27686_9_gram422_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram422_left := by decide +kernel

private def box27686_9_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram422_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram422_right : Option (Grid 12) := box27686_9_gram422_rightRows.map Grid.ofRows
private theorem box27686_9_gram422_right_eq : splitChild? row27686Orientation.signs box27686_9_gram422_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram422_right := by decide +kernel

private def box27686_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram422_left.bind (run row27686Orientation.signs 32 0xa094a983a0739073a341a4909870974080a98793a98390738073a3414031a4909870a940974087a380a3a983a07390734351a3414031a3709740a4715471437175317031))).map Grid.toRows)
private def box27686_9_gram423_run0 : Option (Grid 12) := box27686_9_gram423_run0Rows.map Grid.ofRows
private theorem box27686_9_gram423_run0_eq : (box27686_9_gram422_left.bind (run row27686Orientation.signs 32 0xa094a983a0739073a341a4909870974080a98793a98390738073a3414031a4909870a940974087a380a3a983a07390734351a3414031a3709740a4715471437175317031)) = box27686_9_gram423_run0 := by decide +kernel

private def box27686_9_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram423_run0.bind (run row27686Orientation.signs 2 0xa094a983))).map Grid.toRows)
private def box27686_9_gram423_run32 : Option (Grid 12) := box27686_9_gram423_run32Rows.map Grid.ofRows
private theorem box27686_9_gram423_run32_eq : (box27686_9_gram423_run0.bind (run row27686Orientation.signs 2 0xa094a983)) = box27686_9_gram423_run32 := by decide +kernel

private theorem box27686_9_gram423_run : box27686_9_gram422_left.bind (run row27686Orientation.signs 34 0xa094a983a0739073a341a4909870974080a98793a98390738073a3414031a4909870a940974087a380a3a983a07390734351a3414031a3709740a4715471437175317031) = box27686_9_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa094a983a0739073a341a4909870974080a98793a98390738073a3414031a4909870a940974087a380a3a983a07390734351a3414031a3709740a4715471437175317031 box27686_9_gram423_run0_eq (box27686_9_gram423_run32_eq)

def box27686_9_gram423 : Tree 12 := .close 34 0xa094a983a0739073a341a4909870974080a98793a98390738073a3414031a4909870a940974087a380a3a983a07390734351a3414031a3709740a4715471437175317031
private theorem box27686_9_gram423_checked : box27686_9_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram423_run (by decide +kernel)

private def box27686_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram422_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_9_gram424_run0 : Option (Grid 12) := box27686_9_gram424_run0Rows.map Grid.ofRows
private theorem box27686_9_gram424_run0_eq : (box27686_9_gram422_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031)) = box27686_9_gram424_run0 := by decide +kernel

private theorem box27686_9_gram424_run : box27686_9_gram422_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031) = box27686_9_gram424_run0 :=
  box27686_9_gram424_run0_eq

private def box27686_9_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram424_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram424_left : Option (Grid 12) := box27686_9_gram424_leftRows.map Grid.ofRows
private theorem box27686_9_gram424_left_eq : splitChild? row27686Orientation.signs box27686_9_gram424_run0 0 0 3 7 (25102864344801) false = box27686_9_gram424_left := by decide +kernel

private def box27686_9_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram424_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram424_right : Option (Grid 12) := box27686_9_gram424_rightRows.map Grid.ofRows
private theorem box27686_9_gram424_right_eq : splitChild? row27686Orientation.signs box27686_9_gram424_run0 0 0 3 7 (25102864344801) true = box27686_9_gram424_right := by decide +kernel

private def box27686_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram424_left.bind (run row27686Orientation.signs 32 0xa09790a4a09497a3a983a073a34198a0a490a9409840974084a787938493a983a07380739871a341a49087a3a9839173a07390739871a3414031a940974087a3917343717031))).map Grid.toRows)
private def box27686_9_gram425_run0 : Option (Grid 12) := box27686_9_gram425_run0Rows.map Grid.ofRows
private theorem box27686_9_gram425_run0_eq : (box27686_9_gram424_left.bind (run row27686Orientation.signs 32 0xa09790a4a09497a3a983a073a34198a0a490a9409840974084a787938493a983a07380739871a341a49087a3a9839173a07390739871a3414031a940974087a3917343717031)) = box27686_9_gram425_run0 := by decide +kernel

private def box27686_9_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram425_run0.bind (run row27686Orientation.signs 3 0xa09790a4a094))).map Grid.toRows)
private def box27686_9_gram425_run32 : Option (Grid 12) := box27686_9_gram425_run32Rows.map Grid.ofRows
private theorem box27686_9_gram425_run32_eq : (box27686_9_gram425_run0.bind (run row27686Orientation.signs 3 0xa09790a4a094)) = box27686_9_gram425_run32 := by decide +kernel

private theorem box27686_9_gram425_run : box27686_9_gram424_left.bind (run row27686Orientation.signs 35 0xa09790a4a09497a3a983a073a34198a0a490a9409840974084a787938493a983a07380739871a341a49087a3a9839173a07390739871a3414031a940974087a3917343717031) = box27686_9_gram425_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa09790a4a09497a3a983a073a34198a0a490a9409840974084a787938493a983a07380739871a341a49087a3a9839173a07390739871a3414031a940974087a3917343717031 box27686_9_gram425_run0_eq (box27686_9_gram425_run32_eq)

def box27686_9_gram425 : Tree 12 := .close 35 0xa09790a4a09497a3a983a073a34198a0a490a9409840974084a787938493a983a07380739871a341a49087a3a9839173a07390739871a3414031a940974087a3917343717031
private theorem box27686_9_gram425_checked : box27686_9_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram425_run (by decide +kernel)

private def box27686_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram424_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a94087a3a983a07390738073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_9_gram426_run0 : Option (Grid 12) := box27686_9_gram426_run0Rows.map Grid.ofRows
private theorem box27686_9_gram426_run0_eq : (box27686_9_gram424_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a94087a3a983a07390738073a34140319870974087a39073807343717031)) = box27686_9_gram426_run0 := by decide +kernel

private theorem box27686_9_gram426_run : box27686_9_gram424_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a4909870a94087a3a983a07390738073a34140319870974087a39073807343717031) = box27686_9_gram426_run0 :=
  box27686_9_gram426_run0_eq

def box27686_9_gram426 : Tree 12 := .close 20 0xa983a34198a0a4909870a94087a3a983a07390738073a34140319870974087a39073807343717031
private theorem box27686_9_gram426_checked : box27686_9_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram426_run (by decide +kernel)

def box27686_9_gram424 : Tree 12 := .split 7 0x974087a3a3414031a47143717031 3 7 (25102864344801) box27686_9_gram425 box27686_9_gram426
private theorem box27686_9_gram424_checked : box27686_9_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram424_run box27686_9_gram424_left_eq box27686_9_gram424_right_eq box27686_9_gram425_checked box27686_9_gram426_checked

def box27686_9_gram422 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133880988233275) box27686_9_gram423 box27686_9_gram424
private theorem box27686_9_gram422_checked : box27686_9_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram421_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram422_run box27686_9_gram422_left_eq box27686_9_gram422_right_eq box27686_9_gram423_checked box27686_9_gram424_checked

private def box27686_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram421_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1))).map Grid.toRows)
private def box27686_9_gram427_run0 : Option (Grid 12) := box27686_9_gram427_run0Rows.map Grid.ofRows
private theorem box27686_9_gram427_run0_eq : (box27686_9_gram421_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1)) = box27686_9_gram427_run0 := by decide +kernel

private theorem box27686_9_gram427_run : box27686_9_gram421_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1) = box27686_9_gram427_run0 :=
  box27686_9_gram427_run0_eq

private def box27686_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram427_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram427_left : Option (Grid 12) := box27686_9_gram427_leftRows.map Grid.ofRows
private theorem box27686_9_gram427_left_eq : splitChild? row27686Orientation.signs box27686_9_gram427_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram427_left := by decide +kernel

private def box27686_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram427_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram427_right : Option (Grid 12) := box27686_9_gram427_rightRows.map Grid.ofRows
private theorem box27686_9_gram427_right_eq : splitChild? row27686Orientation.signs box27686_9_gram427_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram427_right := by decide +kernel

private def box27686_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram427_left.bind (run row27686Orientation.signs 27 0xa741a490a980987071a5a17587a380a3a983a073907375a173517051a341753170315031974071a5a37575a1a4715371437175317031))).map Grid.toRows)
private def box27686_9_gram428_run0 : Option (Grid 12) := box27686_9_gram428_run0Rows.map Grid.ofRows
private theorem box27686_9_gram428_run0_eq : (box27686_9_gram427_left.bind (run row27686Orientation.signs 27 0xa741a490a980987071a5a17587a380a3a983a073907375a173517051a341753170315031974071a5a37575a1a4715371437175317031)) = box27686_9_gram428_run0 := by decide +kernel

private theorem box27686_9_gram428_run : box27686_9_gram427_left.bind (run row27686Orientation.signs 27 0xa741a490a980987071a5a17587a380a3a983a073907375a173517051a341753170315031974071a5a37575a1a4715371437175317031) = box27686_9_gram428_run0 :=
  box27686_9_gram428_run0_eq

def box27686_9_gram428 : Tree 12 := .close 27 0xa741a490a980987071a5a17587a380a3a983a073907375a173517051a341753170315031974071a5a37575a1a4715371437175317031
private theorem box27686_9_gram428_checked : box27686_9_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram428_run (by decide +kernel)

private def box27686_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram427_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371))).map Grid.toRows)
private def box27686_9_gram429_run0 : Option (Grid 12) := box27686_9_gram429_run0Rows.map Grid.ofRows
private theorem box27686_9_gram429_run0_eq : (box27686_9_gram427_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371)) = box27686_9_gram429_run0 := by decide +kernel

private theorem box27686_9_gram429_run : box27686_9_gram427_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371) = box27686_9_gram429_run0 :=
  box27686_9_gram429_run0_eq

private def box27686_9_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram429_run0 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram429_left : Option (Grid 12) := box27686_9_gram429_leftRows.map Grid.ofRows
private theorem box27686_9_gram429_left_eq : splitChild? row27686Orientation.signs box27686_9_gram429_run0 0 0 3 7 (25102864344801) false = box27686_9_gram429_left := by decide +kernel

private def box27686_9_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram429_run0 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram429_right : Option (Grid 12) := box27686_9_gram429_rightRows.map Grid.ofRows
private theorem box27686_9_gram429_right_eq : splitChild? row27686Orientation.signs box27686_9_gram429_run0 0 0 3 7 (25102864344801) true = box27686_9_gram429_right := by decide +kernel

private def box27686_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram429_left.bind (run row27686Orientation.signs 20 0x87939873984084a7879384938073984084a78793849397409810917390738073974087a343717031))).map Grid.toRows)
private def box27686_9_gram430_run0 : Option (Grid 12) := box27686_9_gram430_run0Rows.map Grid.ofRows
private theorem box27686_9_gram430_run0_eq : (box27686_9_gram429_left.bind (run row27686Orientation.signs 20 0x87939873984084a7879384938073984084a78793849397409810917390738073974087a343717031)) = box27686_9_gram430_run0 := by decide +kernel

private theorem box27686_9_gram430_run : box27686_9_gram429_left.bind (run row27686Orientation.signs 20 0x87939873984084a7879384938073984084a78793849397409810917390738073974087a343717031) = box27686_9_gram430_run0 :=
  box27686_9_gram430_run0_eq

private def box27686_9_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram430_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram430_left : Option (Grid 12) := box27686_9_gram430_leftRows.map Grid.ofRows
private theorem box27686_9_gram430_left_eq : splitChild? row27686Orientation.signs box27686_9_gram430_run0 0 0 1 10 (147137857037959) false = box27686_9_gram430_left := by decide +kernel

private def box27686_9_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram430_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram430_right : Option (Grid 12) := box27686_9_gram430_rightRows.map Grid.ofRows
private theorem box27686_9_gram430_right_eq : splitChild? row27686Orientation.signs box27686_9_gram430_run0 0 0 1 10 (147137857037959) true = box27686_9_gram430_right := by decide +kernel

private def box27686_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram430_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341))).map Grid.toRows)
private def box27686_9_gram431_run0 : Option (Grid 12) := box27686_9_gram431_run0Rows.map Grid.ofRows
private theorem box27686_9_gram431_run0_eq : (box27686_9_gram430_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341)) = box27686_9_gram431_run0 := by decide +kernel

private theorem box27686_9_gram431_run : box27686_9_gram430_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341) = box27686_9_gram431_run0 :=
  box27686_9_gram431_run0_eq

def box27686_9_gram431 : Tree 12 := .close 8 0xa094a983a341a490a983a073a471a341
private theorem box27686_9_gram431_checked : box27686_9_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram431_run (by decide +kernel)

private def box27686_9_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram430_right.bind (run row27686Orientation.signs 5 0x84a787a375a1a471a341))).map Grid.toRows)
private def box27686_9_gram432_run0 : Option (Grid 12) := box27686_9_gram432_run0Rows.map Grid.ofRows
private theorem box27686_9_gram432_run0_eq : (box27686_9_gram430_right.bind (run row27686Orientation.signs 5 0x84a787a375a1a471a341)) = box27686_9_gram432_run0 := by decide +kernel

private theorem box27686_9_gram432_run : box27686_9_gram430_right.bind (run row27686Orientation.signs 5 0x84a787a375a1a471a341) = box27686_9_gram432_run0 :=
  box27686_9_gram432_run0_eq

private def box27686_9_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram432_run0 0 0 1 7 (-122960260945053) false).map Grid.toRows)
private def box27686_9_gram432_left : Option (Grid 12) := box27686_9_gram432_leftRows.map Grid.ofRows
private theorem box27686_9_gram432_left_eq : splitChild? row27686Orientation.signs box27686_9_gram432_run0 0 0 1 7 (-122960260945053) false = box27686_9_gram432_left := by decide +kernel

private def box27686_9_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram432_run0 0 0 1 7 (-122960260945053) true).map Grid.toRows)
private def box27686_9_gram432_right : Option (Grid 12) := box27686_9_gram432_rightRows.map Grid.ofRows
private theorem box27686_9_gram432_right_eq : splitChild? row27686Orientation.signs box27686_9_gram432_run0 0 0 1 7 (-122960260945053) true = box27686_9_gram432_right := by decide +kernel

private def box27686_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram432_left.bind (run row27686Orientation.signs 21 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a47154715371437175317031))).map Grid.toRows)
private def box27686_9_gram433_run0 : Option (Grid 12) := box27686_9_gram433_run0Rows.map Grid.ofRows
private theorem box27686_9_gram433_run0_eq : (box27686_9_gram432_left.bind (run row27686Orientation.signs 21 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a47154715371437175317031)) = box27686_9_gram433_run0 := by decide +kernel

private theorem box27686_9_gram433_run : box27686_9_gram432_left.bind (run row27686Orientation.signs 21 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a47154715371437175317031) = box27686_9_gram433_run0 :=
  box27686_9_gram433_run0_eq

def box27686_9_gram433 : Tree 12 := .close 21 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a47154715371437175317031
private theorem box27686_9_gram433_checked : box27686_9_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram432_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram433_run (by decide +kernel)

private def box27686_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram432_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371))).map Grid.toRows)
private def box27686_9_gram434_run0 : Option (Grid 12) := box27686_9_gram434_run0Rows.map Grid.ofRows
private theorem box27686_9_gram434_run0_eq : (box27686_9_gram432_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371)) = box27686_9_gram434_run0 := by decide +kernel

private theorem box27686_9_gram434_run : box27686_9_gram432_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371) = box27686_9_gram434_run0 :=
  box27686_9_gram434_run0_eq

def box27686_9_gram434 : Tree 12 := .close 7 0xa094a983a341a0414031a4714371
private theorem box27686_9_gram434_checked : box27686_9_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram432_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram434_run (by decide +kernel)

def box27686_9_gram432 : Tree 12 := .split 5 0x84a787a375a1a471a341 1 7 (-122960260945053) box27686_9_gram433 box27686_9_gram434
private theorem box27686_9_gram432_checked : box27686_9_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram432_run box27686_9_gram432_left_eq box27686_9_gram432_right_eq box27686_9_gram433_checked box27686_9_gram434_checked

def box27686_9_gram430 : Tree 12 := .split 20 0x87939873984084a7879384938073984084a78793849397409810917390738073974087a343717031 1 10 (147137857037959) box27686_9_gram431 box27686_9_gram432
private theorem box27686_9_gram430_checked : box27686_9_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram429_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram430_run box27686_9_gram430_left_eq box27686_9_gram430_right_eq box27686_9_gram431_checked box27686_9_gram432_checked

private def box27686_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram429_right.bind (run row27686Orientation.signs 12 0x984084a787938493987097408073403187a3437175317031))).map Grid.toRows)
private def box27686_9_gram435_run0 : Option (Grid 12) := box27686_9_gram435_run0Rows.map Grid.ofRows
private theorem box27686_9_gram435_run0_eq : (box27686_9_gram429_right.bind (run row27686Orientation.signs 12 0x984084a787938493987097408073403187a3437175317031)) = box27686_9_gram435_run0 := by decide +kernel

private theorem box27686_9_gram435_run : box27686_9_gram429_right.bind (run row27686Orientation.signs 12 0x984084a787938493987097408073403187a3437175317031) = box27686_9_gram435_run0 :=
  box27686_9_gram435_run0_eq

private def box27686_9_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram435_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram435_left : Option (Grid 12) := box27686_9_gram435_leftRows.map Grid.ofRows
private theorem box27686_9_gram435_left_eq : splitChild? row27686Orientation.signs box27686_9_gram435_run0 0 0 1 10 (147137857037959) false = box27686_9_gram435_left := by decide +kernel

private def box27686_9_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram435_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram435_right : Option (Grid 12) := box27686_9_gram435_rightRows.map Grid.ofRows
private theorem box27686_9_gram435_right_eq : splitChild? row27686Orientation.signs box27686_9_gram435_run0 0 0 1 10 (147137857037959) true = box27686_9_gram435_right := by decide +kernel

private def box27686_9_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram435_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341))).map Grid.toRows)
private def box27686_9_gram436_run0 : Option (Grid 12) := box27686_9_gram436_run0Rows.map Grid.ofRows
private theorem box27686_9_gram436_run0_eq : (box27686_9_gram435_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341)) = box27686_9_gram436_run0 := by decide +kernel

private theorem box27686_9_gram436_run : box27686_9_gram435_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341) = box27686_9_gram436_run0 :=
  box27686_9_gram436_run0_eq

def box27686_9_gram436 : Tree 12 := .close 8 0xa983a341a490a940a983a073a471a341
private theorem box27686_9_gram436_checked : box27686_9_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram435_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram436_run (by decide +kernel)

private def box27686_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram435_right.bind (run row27686Orientation.signs 19 0xa09490a3a9839873a341a49090a38793a983a940a375437587a3a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram437_run0 : Option (Grid 12) := box27686_9_gram437_run0Rows.map Grid.ofRows
private theorem box27686_9_gram437_run0_eq : (box27686_9_gram435_right.bind (run row27686Orientation.signs 19 0xa09490a3a9839873a341a49090a38793a983a940a375437587a3a07375a154a1a471a051a341)) = box27686_9_gram437_run0 := by decide +kernel

private theorem box27686_9_gram437_run : box27686_9_gram435_right.bind (run row27686Orientation.signs 19 0xa09490a3a9839873a341a49090a38793a983a940a375437587a3a07375a154a1a471a051a341) = box27686_9_gram437_run0 :=
  box27686_9_gram437_run0_eq

def box27686_9_gram437 : Tree 12 := .close 19 0xa09490a3a9839873a341a49090a38793a983a940a375437587a3a07375a154a1a471a051a341
private theorem box27686_9_gram437_checked : box27686_9_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram435_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram437_run (by decide +kernel)

def box27686_9_gram435 : Tree 12 := .split 12 0x984084a787938493987097408073403187a3437175317031 1 10 (147137857037959) box27686_9_gram436 box27686_9_gram437
private theorem box27686_9_gram435_checked : box27686_9_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram429_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram435_run box27686_9_gram435_left_eq box27686_9_gram435_right_eq box27686_9_gram436_checked box27686_9_gram437_checked

def box27686_9_gram429 : Tree 12 := .split 4 0xa3414031a4714371 3 7 (25102864344801) box27686_9_gram430 box27686_9_gram435
private theorem box27686_9_gram429_checked : box27686_9_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram429_run box27686_9_gram429_left_eq box27686_9_gram429_right_eq box27686_9_gram430_checked box27686_9_gram435_checked

def box27686_9_gram427 : Tree 12 := .split 5 0xa0514375507375a154a1 1 7 (-133880988233275) box27686_9_gram428 box27686_9_gram429
private theorem box27686_9_gram427_checked : box27686_9_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram421_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram427_run box27686_9_gram427_left_eq box27686_9_gram427_right_eq box27686_9_gram428_checked box27686_9_gram429_checked

def box27686_9_gram421 : Tree 12 := .split 3 0x974191737031 1 10 (135438415910916) box27686_9_gram422 box27686_9_gram427
private theorem box27686_9_gram421_checked : box27686_9_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram421_run box27686_9_gram421_left_eq box27686_9_gram421_right_eq box27686_9_gram422_checked box27686_9_gram427_checked

private def box27686_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram420_right.bind (run row27686Orientation.signs 7 0x4351917350735471437175317031))).map Grid.toRows)
private def box27686_9_gram438_run0 : Option (Grid 12) := box27686_9_gram438_run0Rows.map Grid.ofRows
private theorem box27686_9_gram438_run0_eq : (box27686_9_gram420_right.bind (run row27686Orientation.signs 7 0x4351917350735471437175317031)) = box27686_9_gram438_run0 := by decide +kernel

private theorem box27686_9_gram438_run : box27686_9_gram420_right.bind (run row27686Orientation.signs 7 0x4351917350735471437175317031) = box27686_9_gram438_run0 :=
  box27686_9_gram438_run0_eq

private def box27686_9_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram438_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram438_left : Option (Grid 12) := box27686_9_gram438_leftRows.map Grid.ofRows
private theorem box27686_9_gram438_left_eq : splitChild? row27686Orientation.signs box27686_9_gram438_run0 0 0 1 10 (135438415910916) false = box27686_9_gram438_left := by decide +kernel

private def box27686_9_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram438_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram438_right : Option (Grid 12) := box27686_9_gram438_rightRows.map Grid.ofRows
private theorem box27686_9_gram438_right_eq : splitChild? row27686Orientation.signs box27686_9_gram438_run0 0 0 1 10 (135438415910916) true = box27686_9_gram438_right := by decide +kernel

private def box27686_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram438_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_9_gram439_run0 : Option (Grid 12) := box27686_9_gram439_run0Rows.map Grid.ofRows
private theorem box27686_9_gram439_run0_eq : (box27686_9_gram438_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_9_gram439_run0 := by decide +kernel

private theorem box27686_9_gram439_run : box27686_9_gram438_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_9_gram439_run0 :=
  box27686_9_gram439_run0_eq

private def box27686_9_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram439_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram439_left : Option (Grid 12) := box27686_9_gram439_leftRows.map Grid.ofRows
private theorem box27686_9_gram439_left_eq : splitChild? row27686Orientation.signs box27686_9_gram439_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram439_left := by decide +kernel

private def box27686_9_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram439_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram439_right : Option (Grid 12) := box27686_9_gram439_rightRows.map Grid.ofRows
private theorem box27686_9_gram439_right_eq : splitChild? row27686Orientation.signs box27686_9_gram439_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram439_right := by decide +kernel

private def box27686_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram439_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_9_gram440_run0 : Option (Grid 12) := box27686_9_gram440_run0Rows.map Grid.ofRows
private theorem box27686_9_gram440_run0_eq : (box27686_9_gram439_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_9_gram440_run0 := by decide +kernel

private theorem box27686_9_gram440_run : box27686_9_gram439_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_9_gram440_run0 :=
  box27686_9_gram440_run0_eq

def box27686_9_gram440 : Tree 12 := .close 2 0x71a57531
private theorem box27686_9_gram440_checked : box27686_9_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram439_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram440_run (by decide +kernel)

private def box27686_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram439_right.bind (run row27686Orientation.signs 32 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a0738073a341403187a08790a490974098a3a983807343514031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031))).map Grid.toRows)
private def box27686_9_gram441_run0 : Option (Grid 12) := box27686_9_gram441_run0Rows.map Grid.ofRows
private theorem box27686_9_gram441_run0_eq : (box27686_9_gram439_right.bind (run row27686Orientation.signs 32 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a0738073a341403187a08790a490974098a3a983807343514031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031)) = box27686_9_gram441_run0 := by decide +kernel

private def box27686_9_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram441_run0.bind (run row27686Orientation.signs 26 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a073))).map Grid.toRows)
private def box27686_9_gram441_run32 : Option (Grid 12) := box27686_9_gram441_run32Rows.map Grid.ofRows
private theorem box27686_9_gram441_run32_eq : (box27686_9_gram441_run0.bind (run row27686Orientation.signs 26 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a073)) = box27686_9_gram441_run32 := by decide +kernel

private theorem box27686_9_gram441_run : box27686_9_gram439_right.bind (run row27686Orientation.signs 58 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a0738073a341403187a08790a490974098a3a983807343514031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031) = box27686_9_gram441_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a0738073a341403187a08790a490974098a3a983807343514031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031 box27686_9_gram441_run0_eq (box27686_9_gram441_run32_eq)

def box27686_9_gram441 : Tree 12 := .close 58 0xa09490a3a9839841a34184a0a490a94080a984a78493a983a07390738073a34187a08790a490a9409840974084a78493a983a0738073a341403187a08790a490974098a3a983807343514031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031
private theorem box27686_9_gram441_checked : box27686_9_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram439_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram441_run (by decide +kernel)

def box27686_9_gram439 : Tree 12 := .split 3 0xa341a471a051 1 7 (-133880988233275) box27686_9_gram440 box27686_9_gram441
private theorem box27686_9_gram439_checked : box27686_9_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram439_run box27686_9_gram439_left_eq box27686_9_gram439_right_eq box27686_9_gram440_checked box27686_9_gram441_checked

private def box27686_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram438_right.bind (run row27686Orientation.signs 13 0x75a35371a341753171a5a375437575a34371a341753171a5a451))).map Grid.toRows)
private def box27686_9_gram442_run0 : Option (Grid 12) := box27686_9_gram442_run0Rows.map Grid.ofRows
private theorem box27686_9_gram442_run0_eq : (box27686_9_gram438_right.bind (run row27686Orientation.signs 13 0x75a35371a341753171a5a375437575a34371a341753171a5a451)) = box27686_9_gram442_run0 := by decide +kernel

private theorem box27686_9_gram442_run : box27686_9_gram438_right.bind (run row27686Orientation.signs 13 0x75a35371a341753171a5a375437575a34371a341753171a5a451) = box27686_9_gram442_run0 :=
  box27686_9_gram442_run0_eq

def box27686_9_gram442 : Tree 12 := .close 13 0x75a35371a341753171a5a375437575a34371a341753171a5a451
private theorem box27686_9_gram442_checked : box27686_9_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram442_run (by decide +kernel)

def box27686_9_gram438 : Tree 12 := .split 7 0x4351917350735471437175317031 1 10 (135438415910916) box27686_9_gram439 box27686_9_gram442
private theorem box27686_9_gram438_checked : box27686_9_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram438_run box27686_9_gram438_left_eq box27686_9_gram438_right_eq box27686_9_gram439_checked box27686_9_gram442_checked

def box27686_9_gram420 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (37138344233359) box27686_9_gram421 box27686_9_gram438
private theorem box27686_9_gram420_checked : box27686_9_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram418_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram420_run box27686_9_gram420_left_eq box27686_9_gram420_right_eq box27686_9_gram421_checked box27686_9_gram438_checked

def box27686_9_gram418 : Tree 12 := .split 0 0x0 1 7 (-155722442809718) box27686_9_gram419 box27686_9_gram420
private theorem box27686_9_gram418_checked : box27686_9_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram418_run box27686_9_gram418_left_eq box27686_9_gram418_right_eq box27686_9_gram419_checked box27686_9_gram420_checked

private def box27686_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram417_right.bind (run row27686Orientation.signs 6 0x954175a3917354a1a451a351))).map Grid.toRows)
private def box27686_9_gram443_run0 : Option (Grid 12) := box27686_9_gram443_run0Rows.map Grid.ofRows
private theorem box27686_9_gram443_run0_eq : (box27686_9_gram417_right.bind (run row27686Orientation.signs 6 0x954175a3917354a1a451a351)) = box27686_9_gram443_run0 := by decide +kernel

private theorem box27686_9_gram443_run : box27686_9_gram417_right.bind (run row27686Orientation.signs 6 0x954175a3917354a1a451a351) = box27686_9_gram443_run0 :=
  box27686_9_gram443_run0_eq

private def box27686_9_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram443_run0 0 0 1 7 (-140985744704963) false).map Grid.toRows)
private def box27686_9_gram443_left : Option (Grid 12) := box27686_9_gram443_leftRows.map Grid.ofRows
private theorem box27686_9_gram443_left_eq : splitChild? row27686Orientation.signs box27686_9_gram443_run0 0 0 1 7 (-140985744704963) false = box27686_9_gram443_left := by decide +kernel

private def box27686_9_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram443_run0 0 0 1 7 (-140985744704963) true).map Grid.toRows)
private def box27686_9_gram443_right : Option (Grid 12) := box27686_9_gram443_rightRows.map Grid.ofRows
private theorem box27686_9_gram443_right_eq : splitChild? row27686Orientation.signs box27686_9_gram443_run0 0 0 1 7 (-140985744704963) true = box27686_9_gram443_right := by decide +kernel

private def box27686_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram443_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_9_gram444_run0 : Option (Grid 12) := box27686_9_gram444_run0Rows.map Grid.ofRows
private theorem box27686_9_gram444_run0_eq : (box27686_9_gram443_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_9_gram444_run0 := by decide +kernel

private theorem box27686_9_gram444_run : box27686_9_gram443_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_9_gram444_run0 :=
  box27686_9_gram444_run0_eq

def box27686_9_gram444 : Tree 12 := .close 1 0x7531
private theorem box27686_9_gram444_checked : box27686_9_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram444_run (by decide +kernel)

private def box27686_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram443_right.bind (run row27686Orientation.signs 30 0x437575a395738573547153717351974087a375a3a351735153717051703150314031437575a3a35154715371735175a3a35173515073537143719741))).map Grid.toRows)
private def box27686_9_gram445_run0 : Option (Grid 12) := box27686_9_gram445_run0Rows.map Grid.ofRows
private theorem box27686_9_gram445_run0_eq : (box27686_9_gram443_right.bind (run row27686Orientation.signs 30 0x437575a395738573547153717351974087a375a3a351735153717051703150314031437575a3a35154715371735175a3a35173515073537143719741)) = box27686_9_gram445_run0 := by decide +kernel

private theorem box27686_9_gram445_run : box27686_9_gram443_right.bind (run row27686Orientation.signs 30 0x437575a395738573547153717351974087a375a3a351735153717051703150314031437575a3a35154715371735175a3a35173515073537143719741) = box27686_9_gram445_run0 :=
  box27686_9_gram445_run0_eq

private def box27686_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram445_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram445_left : Option (Grid 12) := box27686_9_gram445_leftRows.map Grid.ofRows
private theorem box27686_9_gram445_left_eq : splitChild? row27686Orientation.signs box27686_9_gram445_run0 0 0 1 10 (182236180419090) false = box27686_9_gram445_left := by decide +kernel

private def box27686_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram445_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram445_right : Option (Grid 12) := box27686_9_gram445_rightRows.map Grid.ofRows
private theorem box27686_9_gram445_right_eq : splitChild? row27686Orientation.signs box27686_9_gram445_run0 0 0 1 10 (182236180419090) true = box27686_9_gram445_right := by decide +kernel

private def box27686_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram445_left.bind (run row27686Orientation.signs 32 0x437575a35471a3517351537175a3a351537175a35371a35175a3537175a3a351537175a35371a35175a35371a351984084a787a375a380a384939853a4715371a451a3517351a05150314031))).map Grid.toRows)
private def box27686_9_gram446_run0 : Option (Grid 12) := box27686_9_gram446_run0Rows.map Grid.ofRows
private theorem box27686_9_gram446_run0_eq : (box27686_9_gram445_left.bind (run row27686Orientation.signs 32 0x437575a35471a3517351537175a3a351537175a35371a35175a3537175a3a351537175a35371a35175a35371a351984084a787a375a380a384939853a4715371a451a3517351a05150314031)) = box27686_9_gram446_run0 := by decide +kernel

private def box27686_9_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram446_run0.bind (run row27686Orientation.signs 6 0x437575a35471a35173515371))).map Grid.toRows)
private def box27686_9_gram446_run32 : Option (Grid 12) := box27686_9_gram446_run32Rows.map Grid.ofRows
private theorem box27686_9_gram446_run32_eq : (box27686_9_gram446_run0.bind (run row27686Orientation.signs 6 0x437575a35471a35173515371)) = box27686_9_gram446_run32 := by decide +kernel

private theorem box27686_9_gram446_run : box27686_9_gram445_left.bind (run row27686Orientation.signs 38 0x437575a35471a3517351537175a3a351537175a35371a35175a3537175a3a351537175a35371a35175a35371a351984084a787a375a380a384939853a4715371a451a3517351a05150314031) = box27686_9_gram446_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x437575a35471a3517351537175a3a351537175a35371a35175a3537175a3a351537175a35371a35175a35371a351984084a787a375a380a384939853a4715371a451a3517351a05150314031 box27686_9_gram446_run0_eq (box27686_9_gram446_run32_eq)

private def box27686_9_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram446_run32 0 0 3 7 (28102523673851) false).map Grid.toRows)
private def box27686_9_gram446_left : Option (Grid 12) := box27686_9_gram446_leftRows.map Grid.ofRows
private theorem box27686_9_gram446_left_eq : splitChild? row27686Orientation.signs box27686_9_gram446_run32 0 0 3 7 (28102523673851) false = box27686_9_gram446_left := by decide +kernel

private def box27686_9_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram446_run32 0 0 3 7 (28102523673851) true).map Grid.toRows)
private def box27686_9_gram446_right : Option (Grid 12) := box27686_9_gram446_rightRows.map Grid.ofRows
private theorem box27686_9_gram446_right_eq : splitChild? row27686Orientation.signs box27686_9_gram446_run32 0 0 3 7 (28102523673851) true = box27686_9_gram446_right := by decide +kernel

private def box27686_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram446_left.bind (run row27686Orientation.signs 32 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a3879384939073807354715371a35140319840974084a7437587a375a370a38793849380735371a35140319840974084a7437587a375a380a370a3849354715371a051703150314031))).map Grid.toRows)
private def box27686_9_gram447_run0 : Option (Grid 12) := box27686_9_gram447_run0Rows.map Grid.ofRows
private theorem box27686_9_gram447_run0_eq : (box27686_9_gram446_left.bind (run row27686Orientation.signs 32 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a3879384939073807354715371a35140319840974084a7437587a375a370a38793849380735371a35140319840974084a7437587a375a380a370a3849354715371a051703150314031)) = box27686_9_gram447_run0 := by decide +kernel

private def box27686_9_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram447_run0.bind (run row27686Orientation.signs 32 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a38793849390738073))).map Grid.toRows)
private def box27686_9_gram447_run32 : Option (Grid 12) := box27686_9_gram447_run32Rows.map Grid.ofRows
private theorem box27686_9_gram447_run32_eq : (box27686_9_gram447_run0.bind (run row27686Orientation.signs 32 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a38793849390738073)) = box27686_9_gram447_run32 := by decide +kernel

private def box27686_9_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram447_run32.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_9_gram447_run64 : Option (Grid 12) := box27686_9_gram447_run64Rows.map Grid.ofRows
private theorem box27686_9_gram447_run64_eq : (box27686_9_gram447_run32.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_9_gram447_run64 := by decide +kernel

private theorem box27686_9_gram447_run : box27686_9_gram446_left.bind (run row27686Orientation.signs 66 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a3879384939073807354715371a35140319840974084a7437587a375a370a38793849380735371a35140319840974084a7437587a375a380a370a3849354715371a051703150314031) = box27686_9_gram447_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a3879384939073807354715371a35140319840974084a7437587a375a370a38793849380735371a35140319840974084a7437587a375a380a370a3849354715371a051703150314031 box27686_9_gram447_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a38793849390738073 box27686_9_gram447_run32_eq (box27686_9_gram447_run64_eq))

private def box27686_9_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram447_run64 0 0 1 7 (-126512639180897) false).map Grid.toRows)
private def box27686_9_gram447_left : Option (Grid 12) := box27686_9_gram447_leftRows.map Grid.ofRows
private theorem box27686_9_gram447_left_eq : splitChild? row27686Orientation.signs box27686_9_gram447_run64 0 0 1 7 (-126512639180897) false = box27686_9_gram447_left := by decide +kernel

private def box27686_9_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram447_run64 0 0 1 7 (-126512639180897) true).map Grid.toRows)
private def box27686_9_gram447_right : Option (Grid 12) := box27686_9_gram447_rightRows.map Grid.ofRows
private theorem box27686_9_gram447_right_eq : splitChild? row27686Orientation.signs box27686_9_gram447_run64 0 0 1 7 (-126512639180897) true = box27686_9_gram447_right := by decide +kernel

private def box27686_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram447_left.bind (run row27686Orientation.signs 3 0x71a5a1757531))).map Grid.toRows)
private def box27686_9_gram448_run0 : Option (Grid 12) := box27686_9_gram448_run0Rows.map Grid.ofRows
private theorem box27686_9_gram448_run0_eq : (box27686_9_gram447_left.bind (run row27686Orientation.signs 3 0x71a5a1757531)) = box27686_9_gram448_run0 := by decide +kernel

private theorem box27686_9_gram448_run : box27686_9_gram447_left.bind (run row27686Orientation.signs 3 0x71a5a1757531) = box27686_9_gram448_run0 :=
  box27686_9_gram448_run0_eq

def box27686_9_gram448 : Tree 12 := .close 3 0x71a5a1757531
private theorem box27686_9_gram448_checked : box27686_9_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram448_run (by decide +kernel)

private def box27686_9_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram447_right.bind (run row27686Orientation.signs 32 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a27390735371a35132a09740b39887a375a387939873a27390735371a35132a0974087a375a38793a27390735371a35140313270974075a39073a471537143717031))).map Grid.toRows)
private def box27686_9_gram449_run0 : Option (Grid 12) := box27686_9_gram449_run0Rows.map Grid.ofRows
private theorem box27686_9_gram449_run0_eq : (box27686_9_gram447_right.bind (run row27686Orientation.signs 32 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a27390735371a35132a09740b39887a375a387939873a27390735371a35132a0974087a375a38793a27390735371a35140313270974075a39073a471537143717031)) = box27686_9_gram449_run0 := by decide +kernel

private def box27686_9_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram449_run0.bind (run row27686Orientation.signs 32 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a273))).map Grid.toRows)
private def box27686_9_gram449_run32 : Option (Grid 12) := box27686_9_gram449_run32Rows.map Grid.ofRows
private theorem box27686_9_gram449_run32_eq : (box27686_9_gram449_run0.bind (run row27686Orientation.signs 32 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a273)) = box27686_9_gram449_run32 := by decide +kernel

private def box27686_9_gram449_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram449_run32.bind (run row27686Orientation.signs 25 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193))).map Grid.toRows)
private def box27686_9_gram449_run64 : Option (Grid 12) := box27686_9_gram449_run64Rows.map Grid.ofRows
private theorem box27686_9_gram449_run64_eq : (box27686_9_gram449_run32.bind (run row27686Orientation.signs 25 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193)) = box27686_9_gram449_run64 := by decide +kernel

private theorem box27686_9_gram449_run : box27686_9_gram447_right.bind (run row27686Orientation.signs 89 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a27390735371a35132a09740b39887a375a387939873a27390735371a35132a0974087a375a38793a27390735371a35140313270974075a39073a471537143717031) = box27686_9_gram449_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a27390735371a35132a09740b39887a375a387939873a27390735371a35132a0974087a375a38793a27390735371a35140313270974075a39073a471537143717031 box27686_9_gram449_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a273 box27686_9_gram449_run32_eq (box27686_9_gram449_run64_eq))

def box27686_9_gram449 : Tree 12 := .close 89 0xb753b562b73232a0b3a9a9b8b2a852b6b265ba93b573b273a27382735273b78132a0a9b8b7a8b198b37587a375a3b1938193b783a273ba328271a35132a0a9409140b398b375b2659873b573a273527391735371a351a051503132a09740b7a8b39887a375a38793ba83a983b7839873a27390735371a35132a09740b39887a375a387939873a27390735371a35132a0974087a375a38793a27390735371a35140313270974075a39073a471537143717031
private theorem box27686_9_gram449_checked : box27686_9_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram449_run (by decide +kernel)

def box27686_9_gram447 : Tree 12 := .split 66 0x75a3a351537175a3a35198408493907380735371403198409740437587a375a370a3879384939073807354715371a35140319840974084a7437575a3879384939073807354715371a35140319840974084a7437587a375a370a38793849380735371a35140319840974084a7437587a375a380a370a3849354715371a051703150314031 1 7 (-126512639180897) box27686_9_gram448 box27686_9_gram449
private theorem box27686_9_gram447_checked : box27686_9_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram446_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram447_run box27686_9_gram447_left_eq box27686_9_gram447_right_eq box27686_9_gram448_checked box27686_9_gram449_checked

private def box27686_9_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram446_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531))).map Grid.toRows)
private def box27686_9_gram450_run0 : Option (Grid 12) := box27686_9_gram450_run0Rows.map Grid.ofRows
private theorem box27686_9_gram450_run0_eq : (box27686_9_gram446_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531)) = box27686_9_gram450_run0 := by decide +kernel

private theorem box27686_9_gram450_run : box27686_9_gram446_right.bind (run row27686Orientation.signs 5 0xa031a37575a353717531) = box27686_9_gram450_run0 :=
  box27686_9_gram450_run0_eq

def box27686_9_gram450 : Tree 12 := .close 5 0xa031a37575a353717531
private theorem box27686_9_gram450_checked : box27686_9_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram446_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram450_run (by decide +kernel)

def box27686_9_gram446 : Tree 12 := .split 38 0x437575a35471a3517351537175a3a351537175a35371a35175a3537175a3a351537175a35371a35175a35371a351984084a787a375a380a384939853a4715371a451a3517351a05150314031 3 7 (28102523673851) box27686_9_gram447 box27686_9_gram450
private theorem box27686_9_gram446_checked : box27686_9_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram445_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram446_run box27686_9_gram446_left_eq box27686_9_gram446_right_eq box27686_9_gram447_checked box27686_9_gram450_checked

private def box27686_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram445_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram451_run0 : Option (Grid 12) := box27686_9_gram451_run0Rows.map Grid.ofRows
private theorem box27686_9_gram451_run0_eq : (box27686_9_gram445_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram451_run0 := by decide +kernel

private theorem box27686_9_gram451_run : box27686_9_gram445_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram451_run0 :=
  box27686_9_gram451_run0_eq

def box27686_9_gram451 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram451_checked : box27686_9_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram451_run (by decide +kernel)

def box27686_9_gram445 : Tree 12 := .split 30 0x437575a395738573547153717351974087a375a3a351735153717051703150314031437575a3a35154715371735175a3a35173515073537143719741 1 10 (182236180419090) box27686_9_gram446 box27686_9_gram451
private theorem box27686_9_gram445_checked : box27686_9_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram445_run box27686_9_gram445_left_eq box27686_9_gram445_right_eq box27686_9_gram446_checked box27686_9_gram451_checked

def box27686_9_gram443 : Tree 12 := .split 6 0x954175a3917354a1a451a351 1 7 (-140985744704963) box27686_9_gram444 box27686_9_gram445
private theorem box27686_9_gram443_checked : box27686_9_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram443_run box27686_9_gram443_left_eq box27686_9_gram443_right_eq box27686_9_gram444_checked box27686_9_gram445_checked

def box27686_9_gram417 : Tree 12 := .split 2 0x71307031 1 10 (158837298165003) box27686_9_gram418 box27686_9_gram443
private theorem box27686_9_gram417_checked : box27686_9_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram417_run box27686_9_gram417_left_eq box27686_9_gram417_right_eq box27686_9_gram418_checked box27686_9_gram443_checked

private def box27686_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram416_right.bind (run row27686Orientation.signs 3 0x307171a57531))).map Grid.toRows)
private def box27686_9_gram452_run0 : Option (Grid 12) := box27686_9_gram452_run0Rows.map Grid.ofRows
private theorem box27686_9_gram452_run0_eq : (box27686_9_gram416_right.bind (run row27686Orientation.signs 3 0x307171a57531)) = box27686_9_gram452_run0 := by decide +kernel

private theorem box27686_9_gram452_run : box27686_9_gram416_right.bind (run row27686Orientation.signs 3 0x307171a57531) = box27686_9_gram452_run0 :=
  box27686_9_gram452_run0_eq

def box27686_9_gram452 : Tree 12 := .close 3 0x307171a57531
private theorem box27686_9_gram452_checked : box27686_9_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram452_run (by decide +kernel)

def box27686_9_gram416 : Tree 12 := .split 0 0x0 3 7 (61209304010476) box27686_9_gram417 box27686_9_gram452
theorem box27686_9_gram416_checked : box27686_9_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram368_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram416_run box27686_9_gram416_left_eq box27686_9_gram416_right_eq box27686_9_gram417_checked box27686_9_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
