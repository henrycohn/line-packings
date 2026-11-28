module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram147_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_21_gram181_run0 : Option (Grid 12) := box27686_21_gram181_run0Rows.map Grid.ofRows
private theorem box27686_21_gram181_run0_eq : (box27686_21_gram147_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_21_gram181_run0 := by decide +kernel

private theorem box27686_21_gram181_run : box27686_21_gram147_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_21_gram181_run0 :=
  box27686_21_gram181_run0_eq

private def box27686_21_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram181_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram181_left : Option (Grid 12) := box27686_21_gram181_leftRows.map Grid.ofRows
private theorem box27686_21_gram181_left_eq : splitChild? row27686Orientation.signs box27686_21_gram181_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram181_left := by decide +kernel

private def box27686_21_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram181_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram181_right : Option (Grid 12) := box27686_21_gram181_rightRows.map Grid.ofRows
private theorem box27686_21_gram181_right_eq : splitChild? row27686Orientation.signs box27686_21_gram181_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram181_right := by decide +kernel

private def box27686_21_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram181_left.bind (run row27686Orientation.signs 8 0x43709740a9745073a471437197417031))).map Grid.toRows)
private def box27686_21_gram182_run0 : Option (Grid 12) := box27686_21_gram182_run0Rows.map Grid.ofRows
private theorem box27686_21_gram182_run0_eq : (box27686_21_gram181_left.bind (run row27686Orientation.signs 8 0x43709740a9745073a471437197417031)) = box27686_21_gram182_run0 := by decide +kernel

private theorem box27686_21_gram182_run : box27686_21_gram181_left.bind (run row27686Orientation.signs 8 0x43709740a9745073a471437197417031) = box27686_21_gram182_run0 :=
  box27686_21_gram182_run0_eq

private def box27686_21_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram182_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram182_left : Option (Grid 12) := box27686_21_gram182_leftRows.map Grid.ofRows
private theorem box27686_21_gram182_left_eq : splitChild? row27686Orientation.signs box27686_21_gram182_run0 0 0 1 10 (139263774643868) false = box27686_21_gram182_left := by decide +kernel

private def box27686_21_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram182_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram182_right : Option (Grid 12) := box27686_21_gram182_rightRows.map Grid.ofRows
private theorem box27686_21_gram182_right_eq : splitChild? row27686Orientation.signs box27686_21_gram182_run0 0 0 1 10 (139263774643868) true = box27686_21_gram182_right := by decide +kernel

private def box27686_21_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram182_left.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_21_gram183_run0 : Option (Grid 12) := box27686_21_gram183_run0Rows.map Grid.ofRows
private theorem box27686_21_gram183_run0_eq : (box27686_21_gram182_left.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_21_gram183_run0 := by decide +kernel

private theorem box27686_21_gram183_run : box27686_21_gram182_left.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_21_gram183_run0 :=
  box27686_21_gram183_run0_eq

private def box27686_21_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram183_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram183_left : Option (Grid 12) := box27686_21_gram183_leftRows.map Grid.ofRows
private theorem box27686_21_gram183_left_eq : splitChild? row27686Orientation.signs box27686_21_gram183_run0 0 0 3 7 (6139022941609) false = box27686_21_gram183_left := by decide +kernel

private def box27686_21_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram183_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram183_right : Option (Grid 12) := box27686_21_gram183_rightRows.map Grid.ofRows
private theorem box27686_21_gram183_right_eq : splitChild? row27686Orientation.signs box27686_21_gram183_run0 0 0 3 7 (6139022941609) true = box27686_21_gram183_right := by decide +kernel

private def box27686_21_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram183_left.bind (run row27686Orientation.signs 6 0x8793987097409073807387a3))).map Grid.toRows)
private def box27686_21_gram184_run0 : Option (Grid 12) := box27686_21_gram184_run0Rows.map Grid.ofRows
private theorem box27686_21_gram184_run0_eq : (box27686_21_gram183_left.bind (run row27686Orientation.signs 6 0x8793987097409073807387a3)) = box27686_21_gram184_run0 := by decide +kernel

private theorem box27686_21_gram184_run : box27686_21_gram183_left.bind (run row27686Orientation.signs 6 0x8793987097409073807387a3) = box27686_21_gram184_run0 :=
  box27686_21_gram184_run0_eq

private def box27686_21_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram184_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram184_left : Option (Grid 12) := box27686_21_gram184_leftRows.map Grid.ofRows
private theorem box27686_21_gram184_left_eq : splitChild? row27686Orientation.signs box27686_21_gram184_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram184_left := by decide +kernel

private def box27686_21_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram184_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram184_right : Option (Grid 12) := box27686_21_gram184_rightRows.map Grid.ofRows
private theorem box27686_21_gram184_right_eq : splitChild? row27686Orientation.signs box27686_21_gram184_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram184_right := by decide +kernel

private def box27686_21_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram184_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870a3708073a471a3717031))).map Grid.toRows)
private def box27686_21_gram185_run0 : Option (Grid 12) := box27686_21_gram185_run0Rows.map Grid.ofRows
private theorem box27686_21_gram185_run0_eq : (box27686_21_gram184_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870a3708073a471a3717031)) = box27686_21_gram185_run0 := by decide +kernel

private theorem box27686_21_gram185_run : box27686_21_gram184_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870a3708073a471a3717031) = box27686_21_gram185_run0 :=
  box27686_21_gram185_run0_eq

def box27686_21_gram185 : Tree 12 := .close 9 0xa094a983a0739870a3708073a471a3717031
private theorem box27686_21_gram185_checked : box27686_21_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram185_run (by decide +kernel)

private def box27686_21_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram184_right.bind (run row27686Orientation.signs 18 0xa094a983a341a0414031a4909870974087a380a3a983a0739073a471a371437170319870))).map Grid.toRows)
private def box27686_21_gram186_run0 : Option (Grid 12) := box27686_21_gram186_run0Rows.map Grid.ofRows
private theorem box27686_21_gram186_run0_eq : (box27686_21_gram184_right.bind (run row27686Orientation.signs 18 0xa094a983a341a0414031a4909870974087a380a3a983a0739073a471a371437170319870)) = box27686_21_gram186_run0 := by decide +kernel

private theorem box27686_21_gram186_run : box27686_21_gram184_right.bind (run row27686Orientation.signs 18 0xa094a983a341a0414031a4909870974087a380a3a983a0739073a471a371437170319870) = box27686_21_gram186_run0 :=
  box27686_21_gram186_run0_eq

def box27686_21_gram186 : Tree 12 := .close 18 0xa094a983a341a0414031a4909870974087a380a3a983a0739073a471a371437170319870
private theorem box27686_21_gram186_checked : box27686_21_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram186_run (by decide +kernel)

def box27686_21_gram184 : Tree 12 := .split 6 0x8793987097409073807387a3 1 7 (-150695091889020) box27686_21_gram185 box27686_21_gram186
private theorem box27686_21_gram184_checked : box27686_21_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram184_run box27686_21_gram184_left_eq box27686_21_gram184_right_eq box27686_21_gram185_checked box27686_21_gram186_checked

private def box27686_21_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram183_right.bind (run row27686Orientation.signs 32 0x917497a3a98398739173a34197a0a490a37073a8a0978793a983a341a4909870a940974087a38793a983a07390738073a34140319870a370974087a39073807343717031))).map Grid.toRows)
private def box27686_21_gram187_run0 : Option (Grid 12) := box27686_21_gram187_run0Rows.map Grid.ofRows
private theorem box27686_21_gram187_run0_eq : (box27686_21_gram183_right.bind (run row27686Orientation.signs 32 0x917497a3a98398739173a34197a0a490a37073a8a0978793a983a341a4909870a940974087a38793a983a07390738073a34140319870a370974087a39073807343717031)) = box27686_21_gram187_run0 := by decide +kernel

private def box27686_21_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram187_run0.bind (run row27686Orientation.signs 2 0x917497a3))).map Grid.toRows)
private def box27686_21_gram187_run32 : Option (Grid 12) := box27686_21_gram187_run32Rows.map Grid.ofRows
private theorem box27686_21_gram187_run32_eq : (box27686_21_gram187_run0.bind (run row27686Orientation.signs 2 0x917497a3)) = box27686_21_gram187_run32 := by decide +kernel

private theorem box27686_21_gram187_run : box27686_21_gram183_right.bind (run row27686Orientation.signs 34 0x917497a3a98398739173a34197a0a490a37073a8a0978793a983a341a4909870a940974087a38793a983a07390738073a34140319870a370974087a39073807343717031) = box27686_21_gram187_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x917497a3a98398739173a34197a0a490a37073a8a0978793a983a341a4909870a940974087a38793a983a07390738073a34140319870a370974087a39073807343717031 box27686_21_gram187_run0_eq (box27686_21_gram187_run32_eq)

def box27686_21_gram187 : Tree 12 := .close 34 0x917497a3a98398739173a34197a0a490a37073a8a0978793a983a341a4909870a940974087a38793a983a07390738073a34140319870a370974087a39073807343717031
private theorem box27686_21_gram187_checked : box27686_21_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram187_run (by decide +kernel)

def box27686_21_gram183 : Tree 12 := .split 3 0x87a3a051a341 3 7 (6139022941609) box27686_21_gram184 box27686_21_gram187
private theorem box27686_21_gram183_checked : box27686_21_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram183_run box27686_21_gram183_left_eq box27686_21_gram183_right_eq box27686_21_gram184_checked box27686_21_gram187_checked

private def box27686_21_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram182_right.bind (run row27686Orientation.signs 5 0xa34187a3a451a351a051))).map Grid.toRows)
private def box27686_21_gram188_run0 : Option (Grid 12) := box27686_21_gram188_run0Rows.map Grid.ofRows
private theorem box27686_21_gram188_run0_eq : (box27686_21_gram182_right.bind (run row27686Orientation.signs 5 0xa34187a3a451a351a051)) = box27686_21_gram188_run0 := by decide +kernel

private theorem box27686_21_gram188_run : box27686_21_gram182_right.bind (run row27686Orientation.signs 5 0xa34187a3a451a351a051) = box27686_21_gram188_run0 :=
  box27686_21_gram188_run0_eq

private def box27686_21_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram188_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram188_left : Option (Grid 12) := box27686_21_gram188_leftRows.map Grid.ofRows
private theorem box27686_21_gram188_left_eq : splitChild? row27686Orientation.signs box27686_21_gram188_run0 0 0 3 7 (6139022941609) false = box27686_21_gram188_left := by decide +kernel

private def box27686_21_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram188_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram188_right : Option (Grid 12) := box27686_21_gram188_rightRows.map Grid.ofRows
private theorem box27686_21_gram188_right_eq : splitChild? row27686Orientation.signs box27686_21_gram188_run0 0 0 3 7 (6139022941609) true = box27686_21_gram188_right := by decide +kernel

private def box27686_21_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram188_left.bind (run row27686Orientation.signs 9 0x9870879380739870974087a3907380737031))).map Grid.toRows)
private def box27686_21_gram189_run0 : Option (Grid 12) := box27686_21_gram189_run0Rows.map Grid.ofRows
private theorem box27686_21_gram189_run0_eq : (box27686_21_gram188_left.bind (run row27686Orientation.signs 9 0x9870879380739870974087a3907380737031)) = box27686_21_gram189_run0 := by decide +kernel

private theorem box27686_21_gram189_run : box27686_21_gram188_left.bind (run row27686Orientation.signs 9 0x9870879380739870974087a3907380737031) = box27686_21_gram189_run0 :=
  box27686_21_gram189_run0_eq

private def box27686_21_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram189_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram189_left : Option (Grid 12) := box27686_21_gram189_leftRows.map Grid.ofRows
private theorem box27686_21_gram189_left_eq : splitChild? row27686Orientation.signs box27686_21_gram189_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram189_left := by decide +kernel

private def box27686_21_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram189_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram189_right : Option (Grid 12) := box27686_21_gram189_rightRows.map Grid.ofRows
private theorem box27686_21_gram189_right_eq : splitChild? row27686Orientation.signs box27686_21_gram189_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram189_right := by decide +kernel

private def box27686_21_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram189_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_21_gram190_run0 : Option (Grid 12) := box27686_21_gram190_run0Rows.map Grid.ofRows
private theorem box27686_21_gram190_run0_eq : (box27686_21_gram189_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_21_gram190_run0 := by decide +kernel

private theorem box27686_21_gram190_run : box27686_21_gram189_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_21_gram190_run0 :=
  box27686_21_gram190_run0_eq

def box27686_21_gram190 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_21_gram190_checked : box27686_21_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram190_run (by decide +kernel)

private def box27686_21_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram189_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b1938193987391739740b39887a39873a3414031a940a47143717031))).map Grid.toRows)
private def box27686_21_gram191_run0 : Option (Grid 12) := box27686_21_gram191_run0Rows.map Grid.ofRows
private theorem box27686_21_gram191_run0_eq : (box27686_21_gram189_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b1938193987391739740b39887a39873a3414031a940a47143717031)) = box27686_21_gram191_run0 := by decide +kernel

private theorem box27686_21_gram191_run : box27686_21_gram189_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b1938193987391739740b39887a39873a3414031a940a47143717031) = box27686_21_gram191_run0 :=
  box27686_21_gram191_run0_eq

def box27686_21_gram191 : Tree 12 := .close 19 0x40a9a9b8a073ba81b198b1938193987391739740b39887a39873a3414031a940a47143717031
private theorem box27686_21_gram191_checked : box27686_21_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram191_run (by decide +kernel)

def box27686_21_gram189 : Tree 12 := .split 9 0x9870879380739870974087a3907380737031 1 7 (-150695091889020) box27686_21_gram190 box27686_21_gram191
private theorem box27686_21_gram189_checked : box27686_21_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram188_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram189_run box27686_21_gram189_left_eq box27686_21_gram189_right_eq box27686_21_gram190_checked box27686_21_gram191_checked

private def box27686_21_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram188_right.bind (run row27686Orientation.signs 13 0x73a8a375879375a175319870974071a587a39073807375317031))).map Grid.toRows)
private def box27686_21_gram192_run0 : Option (Grid 12) := box27686_21_gram192_run0Rows.map Grid.ofRows
private theorem box27686_21_gram192_run0_eq : (box27686_21_gram188_right.bind (run row27686Orientation.signs 13 0x73a8a375879375a175319870974071a587a39073807375317031)) = box27686_21_gram192_run0 := by decide +kernel

private theorem box27686_21_gram192_run : box27686_21_gram188_right.bind (run row27686Orientation.signs 13 0x73a8a375879375a175319870974071a587a39073807375317031) = box27686_21_gram192_run0 :=
  box27686_21_gram192_run0_eq

def box27686_21_gram192 : Tree 12 := .close 13 0x73a8a375879375a175319870974071a587a39073807375317031
private theorem box27686_21_gram192_checked : box27686_21_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram192_run (by decide +kernel)

def box27686_21_gram188 : Tree 12 := .split 5 0xa34187a3a451a351a051 3 7 (6139022941609) box27686_21_gram189 box27686_21_gram192
private theorem box27686_21_gram188_checked : box27686_21_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram188_run box27686_21_gram188_left_eq box27686_21_gram188_right_eq box27686_21_gram189_checked box27686_21_gram192_checked

def box27686_21_gram182 : Tree 12 := .split 8 0x43709740a9745073a471437197417031 1 10 (139263774643868) box27686_21_gram183 box27686_21_gram188
private theorem box27686_21_gram182_checked : box27686_21_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram182_run box27686_21_gram182_left_eq box27686_21_gram182_right_eq box27686_21_gram183_checked box27686_21_gram188_checked

private def box27686_21_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram181_right.bind (run row27686Orientation.signs 7 0xa941437575a1a471547197417031))).map Grid.toRows)
private def box27686_21_gram193_run0 : Option (Grid 12) := box27686_21_gram193_run0Rows.map Grid.ofRows
private theorem box27686_21_gram193_run0_eq : (box27686_21_gram181_right.bind (run row27686Orientation.signs 7 0xa941437575a1a471547197417031)) = box27686_21_gram193_run0 := by decide +kernel

private theorem box27686_21_gram193_run : box27686_21_gram181_right.bind (run row27686Orientation.signs 7 0xa941437575a1a471547197417031) = box27686_21_gram193_run0 :=
  box27686_21_gram193_run0_eq

private def box27686_21_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram193_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram193_left : Option (Grid 12) := box27686_21_gram193_leftRows.map Grid.ofRows
private theorem box27686_21_gram193_left_eq : splitChild? row27686Orientation.signs box27686_21_gram193_run0 0 0 1 10 (139263774643868) false = box27686_21_gram193_left := by decide +kernel

private def box27686_21_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram193_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram193_right : Option (Grid 12) := box27686_21_gram193_rightRows.map Grid.ofRows
private theorem box27686_21_gram193_right_eq : splitChild? row27686Orientation.signs box27686_21_gram193_run0 0 0 1 10 (139263774643868) true = box27686_21_gram193_right := by decide +kernel

private def box27686_21_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram193_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_21_gram194_run0 : Option (Grid 12) := box27686_21_gram194_run0Rows.map Grid.ofRows
private theorem box27686_21_gram194_run0_eq : (box27686_21_gram193_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_21_gram194_run0 := by decide +kernel

private theorem box27686_21_gram194_run : box27686_21_gram193_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_21_gram194_run0 :=
  box27686_21_gram194_run0_eq

private def box27686_21_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram194_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram194_left : Option (Grid 12) := box27686_21_gram194_leftRows.map Grid.ofRows
private theorem box27686_21_gram194_left_eq : splitChild? row27686Orientation.signs box27686_21_gram194_run0 0 0 3 7 (6139022941609) false = box27686_21_gram194_left := by decide +kernel

private def box27686_21_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram194_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram194_right : Option (Grid 12) := box27686_21_gram194_rightRows.map Grid.ofRows
private theorem box27686_21_gram194_right_eq : splitChild? row27686Orientation.signs box27686_21_gram194_run0 0 0 3 7 (6139022941609) true = box27686_21_gram194_right := by decide +kernel

private def box27686_21_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram194_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_21_gram195_run0 : Option (Grid 12) := box27686_21_gram195_run0Rows.map Grid.ofRows
private theorem box27686_21_gram195_run0_eq : (box27686_21_gram194_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031)) = box27686_21_gram195_run0 := by decide +kernel

private theorem box27686_21_gram195_run : box27686_21_gram194_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031) = box27686_21_gram195_run0 :=
  box27686_21_gram195_run0_eq

private def box27686_21_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram195_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram195_left : Option (Grid 12) := box27686_21_gram195_leftRows.map Grid.ofRows
private theorem box27686_21_gram195_left_eq : splitChild? row27686Orientation.signs box27686_21_gram195_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram195_left := by decide +kernel

private def box27686_21_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram195_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram195_right : Option (Grid 12) := box27686_21_gram195_rightRows.map Grid.ofRows
private theorem box27686_21_gram195_right_eq : splitChild? row27686Orientation.signs box27686_21_gram195_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram195_right := by decide +kernel

private def box27686_21_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram195_left.bind (run row27686Orientation.signs 28 0xa094a0848493a98398738073a341a490a9409840974084a787938493a9839073a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram196_run0 : Option (Grid 12) := box27686_21_gram196_run0Rows.map Grid.ofRows
private theorem box27686_21_gram196_run0_eq : (box27686_21_gram195_left.bind (run row27686Orientation.signs 28 0xa094a0848493a98398738073a341a490a9409840974084a787938493a9839073a341a04140319870974087a390738073a471a37143717031)) = box27686_21_gram196_run0 := by decide +kernel

private theorem box27686_21_gram196_run : box27686_21_gram195_left.bind (run row27686Orientation.signs 28 0xa094a0848493a98398738073a341a490a9409840974084a787938493a9839073a341a04140319870974087a390738073a471a37143717031) = box27686_21_gram196_run0 :=
  box27686_21_gram196_run0_eq

def box27686_21_gram196 : Tree 12 := .close 28 0xa094a0848493a98398738073a341a490a9409840974084a787938493a9839073a341a04140319870974087a390738073a471a37143717031
private theorem box27686_21_gram196_checked : box27686_21_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram196_run (by decide +kernel)

private def box27686_21_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram195_right.bind (run row27686Orientation.signs 18 0x73a8879398739840974084a787938493907380739871403187a39173a471a37143717031))).map Grid.toRows)
private def box27686_21_gram197_run0 : Option (Grid 12) := box27686_21_gram197_run0Rows.map Grid.ofRows
private theorem box27686_21_gram197_run0_eq : (box27686_21_gram195_right.bind (run row27686Orientation.signs 18 0x73a8879398739840974084a787938493907380739871403187a39173a471a37143717031)) = box27686_21_gram197_run0 := by decide +kernel

private theorem box27686_21_gram197_run : box27686_21_gram195_right.bind (run row27686Orientation.signs 18 0x73a8879398739840974084a787938493907380739871403187a39173a471a37143717031) = box27686_21_gram197_run0 :=
  box27686_21_gram197_run0_eq

def box27686_21_gram197 : Tree 12 := .close 18 0x73a8879398739840974084a787938493907380739871403187a39173a471a37143717031
private theorem box27686_21_gram197_checked : box27686_21_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram197_run (by decide +kernel)

def box27686_21_gram195 : Tree 12 := .split 7 0x974087a3a3414031a37143717031 1 7 (-127832457398718) box27686_21_gram196 box27686_21_gram197
private theorem box27686_21_gram195_checked : box27686_21_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram195_run box27686_21_gram195_left_eq box27686_21_gram195_right_eq box27686_21_gram196_checked box27686_21_gram197_checked

private def box27686_21_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram194_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031))).map Grid.toRows)
private def box27686_21_gram198_run0 : Option (Grid 12) := box27686_21_gram198_run0Rows.map Grid.ofRows
private theorem box27686_21_gram198_run0_eq : (box27686_21_gram194_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031)) = box27686_21_gram198_run0 := by decide +kernel

private theorem box27686_21_gram198_run : box27686_21_gram194_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031) = box27686_21_gram198_run0 :=
  box27686_21_gram198_run0_eq

private def box27686_21_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram198_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram198_left : Option (Grid 12) := box27686_21_gram198_leftRows.map Grid.ofRows
private theorem box27686_21_gram198_left_eq : splitChild? row27686Orientation.signs box27686_21_gram198_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram198_left := by decide +kernel

private def box27686_21_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram198_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram198_right : Option (Grid 12) := box27686_21_gram198_rightRows.map Grid.ofRows
private theorem box27686_21_gram198_right_eq : splitChild? row27686Orientation.signs box27686_21_gram198_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram198_right := by decide +kernel

private def box27686_21_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram198_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram199_run0 : Option (Grid 12) := box27686_21_gram199_run0Rows.map Grid.ofRows
private theorem box27686_21_gram199_run0_eq : (box27686_21_gram198_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031)) = box27686_21_gram199_run0 := by decide +kernel

private theorem box27686_21_gram199_run : box27686_21_gram198_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031) = box27686_21_gram199_run0 :=
  box27686_21_gram199_run0_eq

def box27686_21_gram199 : Tree 12 := .close 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031
private theorem box27686_21_gram199_checked : box27686_21_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram198_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram199_run (by decide +kernel)

private def box27686_21_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram198_right.bind (run row27686Orientation.signs 27 0xa094a0848493a98398738073a341a490984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram200_run0 : Option (Grid 12) := box27686_21_gram200_run0Rows.map Grid.ofRows
private theorem box27686_21_gram200_run0_eq : (box27686_21_gram198_right.bind (run row27686Orientation.signs 27 0xa094a0848493a98398738073a341a490984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031)) = box27686_21_gram200_run0 := by decide +kernel

private theorem box27686_21_gram200_run : box27686_21_gram198_right.bind (run row27686Orientation.signs 27 0xa094a0848493a98398738073a341a490984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031) = box27686_21_gram200_run0 :=
  box27686_21_gram200_run0_eq

def box27686_21_gram200 : Tree 12 := .close 27 0xa094a0848493a98398738073a341a490984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031
private theorem box27686_21_gram200_checked : box27686_21_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram200_run (by decide +kernel)

def box27686_21_gram198 : Tree 12 := .split 6 0x974087a3a341403143717031 1 7 (-127832457398718) box27686_21_gram199 box27686_21_gram200
private theorem box27686_21_gram198_checked : box27686_21_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram194_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram198_run box27686_21_gram198_left_eq box27686_21_gram198_right_eq box27686_21_gram199_checked box27686_21_gram200_checked

def box27686_21_gram194 : Tree 12 := .split 3 0xa051507375a1 3 7 (6139022941609) box27686_21_gram195 box27686_21_gram198
private theorem box27686_21_gram194_checked : box27686_21_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram193_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram194_run box27686_21_gram194_left_eq box27686_21_gram194_right_eq box27686_21_gram195_checked box27686_21_gram198_checked

private def box27686_21_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram193_right.bind (run row27686Orientation.signs 3 0xa0515073a471))).map Grid.toRows)
private def box27686_21_gram201_run0 : Option (Grid 12) := box27686_21_gram201_run0Rows.map Grid.ofRows
private theorem box27686_21_gram201_run0_eq : (box27686_21_gram193_right.bind (run row27686Orientation.signs 3 0xa0515073a471)) = box27686_21_gram201_run0 := by decide +kernel

private theorem box27686_21_gram201_run : box27686_21_gram193_right.bind (run row27686Orientation.signs 3 0xa0515073a471) = box27686_21_gram201_run0 :=
  box27686_21_gram201_run0_eq

private def box27686_21_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram201_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram201_left : Option (Grid 12) := box27686_21_gram201_leftRows.map Grid.ofRows
private theorem box27686_21_gram201_left_eq : splitChild? row27686Orientation.signs box27686_21_gram201_run0 0 0 3 7 (6139022941609) false = box27686_21_gram201_left := by decide +kernel

private def box27686_21_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram201_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram201_right : Option (Grid 12) := box27686_21_gram201_rightRows.map Grid.ofRows
private theorem box27686_21_gram201_right_eq : splitChild? row27686Orientation.signs box27686_21_gram201_run0 0 0 3 7 (6139022941609) true = box27686_21_gram201_right := by decide +kernel

private def box27686_21_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram201_left.bind (run row27686Orientation.signs 5 0x87a39173a34197407031))).map Grid.toRows)
private def box27686_21_gram202_run0 : Option (Grid 12) := box27686_21_gram202_run0Rows.map Grid.ofRows
private theorem box27686_21_gram202_run0_eq : (box27686_21_gram201_left.bind (run row27686Orientation.signs 5 0x87a39173a34197407031)) = box27686_21_gram202_run0 := by decide +kernel

private theorem box27686_21_gram202_run : box27686_21_gram201_left.bind (run row27686Orientation.signs 5 0x87a39173a34197407031) = box27686_21_gram202_run0 :=
  box27686_21_gram202_run0_eq

private def box27686_21_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram202_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram202_left : Option (Grid 12) := box27686_21_gram202_leftRows.map Grid.ofRows
private theorem box27686_21_gram202_left_eq : splitChild? row27686Orientation.signs box27686_21_gram202_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram202_left := by decide +kernel

private def box27686_21_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram202_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram202_right : Option (Grid 12) := box27686_21_gram202_rightRows.map Grid.ofRows
private theorem box27686_21_gram202_right_eq : splitChild? row27686Orientation.signs box27686_21_gram202_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram202_right := by decide +kernel

private def box27686_21_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram202_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b397b7a8b573ba81b781b198b1938173b7a8b39887939873974098105273917390738073809140313270974087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_21_gram203_run0 : Option (Grid 12) := box27686_21_gram203_run0Rows.map Grid.ofRows
private theorem box27686_21_gram203_run0_eq : (box27686_21_gram202_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b397b7a8b573ba81b781b198b1938173b7a8b39887939873974098105273917390738073809140313270974087a3914375a1a37143717031)) = box27686_21_gram203_run0 := by decide +kernel

private def box27686_21_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram203_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_21_gram203_run32 : Option (Grid 12) := box27686_21_gram203_run32Rows.map Grid.ofRows
private theorem box27686_21_gram203_run32_eq : (box27686_21_gram203_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_21_gram203_run32 := by decide +kernel

private theorem box27686_21_gram203_run : box27686_21_gram202_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b397b7a8b573ba81b781b198b1938173b7a8b39887939873974098105273917390738073809140313270974087a3914375a1a37143717031) = box27686_21_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b397b7a8b573ba81b781b198b1938173b7a8b39887939873974098105273917390738073809140313270974087a3914375a1a37143717031 box27686_21_gram203_run0_eq (box27686_21_gram203_run32_eq)

def box27686_21_gram203 : Tree 12 := .close 33 0x52b6b265b573b273b753b397b7a8b573ba81b781b198b1938173b7a8b39887939873974098105273917390738073809140313270974087a3914375a1a37143717031
private theorem box27686_21_gram203_checked : box27686_21_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram203_run (by decide +kernel)

private def box27686_21_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram202_right.bind (run row27686Orientation.signs 23 0xb783b39887939873917390739840974090738073507384714031327084a787a3879384939871a471a37143717031))).map Grid.toRows)
private def box27686_21_gram204_run0 : Option (Grid 12) := box27686_21_gram204_run0Rows.map Grid.ofRows
private theorem box27686_21_gram204_run0_eq : (box27686_21_gram202_right.bind (run row27686Orientation.signs 23 0xb783b39887939873917390739840974090738073507384714031327084a787a3879384939871a471a37143717031)) = box27686_21_gram204_run0 := by decide +kernel

private theorem box27686_21_gram204_run : box27686_21_gram202_right.bind (run row27686Orientation.signs 23 0xb783b39887939873917390739840974090738073507384714031327084a787a3879384939871a471a37143717031) = box27686_21_gram204_run0 :=
  box27686_21_gram204_run0_eq

private def box27686_21_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram204_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram204_left : Option (Grid 12) := box27686_21_gram204_leftRows.map Grid.ofRows
private theorem box27686_21_gram204_left_eq : splitChild? row27686Orientation.signs box27686_21_gram204_run0 0 0 1 10 (150695091889019) false = box27686_21_gram204_left := by decide +kernel

private def box27686_21_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram204_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram204_right : Option (Grid 12) := box27686_21_gram204_rightRows.map Grid.ofRows
private theorem box27686_21_gram204_right_eq : splitChild? row27686Orientation.signs box27686_21_gram204_run0 0 0 1 10 (150695091889019) true = box27686_21_gram204_right := by decide +kernel

private def box27686_21_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram204_left.bind (run row27686Orientation.signs 32 0xb7535372b732b3a9a9b852b6b265b2a3ba93ba73b573b3a9b7a8b375b793ba83b783b573a940b3a9b79497a387a3a983a273a341a041a9405273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram205_run0 : Option (Grid 12) := box27686_21_gram205_run0Rows.map Grid.ofRows
private theorem box27686_21_gram205_run0_eq : (box27686_21_gram204_left.bind (run row27686Orientation.signs 32 0xb7535372b732b3a9a9b852b6b265b2a3ba93ba73b573b3a9b7a8b375b793ba83b783b573a940b3a9b79497a387a3a983a273a341a041a9405273a07375a1a471a051a341)) = box27686_21_gram205_run0 := by decide +kernel

private def box27686_21_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram205_run0.bind (run row27686Orientation.signs 2 0xb7535372))).map Grid.toRows)
private def box27686_21_gram205_run32 : Option (Grid 12) := box27686_21_gram205_run32Rows.map Grid.ofRows
private theorem box27686_21_gram205_run32_eq : (box27686_21_gram205_run0.bind (run row27686Orientation.signs 2 0xb7535372)) = box27686_21_gram205_run32 := by decide +kernel

private theorem box27686_21_gram205_run : box27686_21_gram204_left.bind (run row27686Orientation.signs 34 0xb7535372b732b3a9a9b852b6b265b2a3ba93ba73b573b3a9b7a8b375b793ba83b783b573a940b3a9b79497a387a3a983a273a341a041a9405273a07375a1a471a051a341) = box27686_21_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb7535372b732b3a9a9b852b6b265b2a3ba93ba73b573b3a9b7a8b375b793ba83b783b573a940b3a9b79497a387a3a983a273a341a041a9405273a07375a1a471a051a341 box27686_21_gram205_run0_eq (box27686_21_gram205_run32_eq)

def box27686_21_gram205 : Tree 12 := .close 34 0xb7535372b732b3a9a9b852b6b265b2a3ba93ba73b573b3a9b7a8b375b793ba83b783b573a940b3a9b79497a387a3a983a273a341a041a9405273a07375a1a471a051a341
private theorem box27686_21_gram205_checked : box27686_21_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram205_run (by decide +kernel)

private def box27686_21_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram204_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a8ba81a940b198b1939873b39887a3987352738173a34187a375a1a471a341a041))).map Grid.toRows)
private def box27686_21_gram206_run0 : Option (Grid 12) := box27686_21_gram206_run0Rows.map Grid.ofRows
private theorem box27686_21_gram206_run0_eq : (box27686_21_gram204_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a8ba81a940b198b1939873b39887a3987352738173a34187a375a1a471a341a041)) = box27686_21_gram206_run0 := by decide +kernel

private theorem box27686_21_gram206_run : box27686_21_gram204_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a8ba81a940b198b1939873b39887a3987352738173a34187a375a1a471a341a041) = box27686_21_gram206_run0 :=
  box27686_21_gram206_run0_eq

def box27686_21_gram206 : Tree 12 := .close 23 0x52b6b265b573b273b3a9a9b8b7a8ba81a940b198b1939873b39887a3987352738173a34187a375a1a471a341a041
private theorem box27686_21_gram206_checked : box27686_21_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram206_run (by decide +kernel)

def box27686_21_gram204 : Tree 12 := .split 23 0xb783b39887939873917390739840974090738073507384714031327084a787a3879384939871a471a37143717031 1 10 (150695091889019) box27686_21_gram205 box27686_21_gram206
private theorem box27686_21_gram204_checked : box27686_21_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram202_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram204_run box27686_21_gram204_left_eq box27686_21_gram204_right_eq box27686_21_gram205_checked box27686_21_gram206_checked

def box27686_21_gram202 : Tree 12 := .split 5 0x87a39173a34197407031 1 7 (-127832457398718) box27686_21_gram203 box27686_21_gram204
private theorem box27686_21_gram202_checked : box27686_21_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram201_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram202_run box27686_21_gram202_left_eq box27686_21_gram202_right_eq box27686_21_gram203_checked box27686_21_gram204_checked

private def box27686_21_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram201_right.bind (run row27686Orientation.signs 19 0x87938493984084a78793984084a7879384939870974090738073974087a3a341403143717031))).map Grid.toRows)
private def box27686_21_gram207_run0 : Option (Grid 12) := box27686_21_gram207_run0Rows.map Grid.ofRows
private theorem box27686_21_gram207_run0_eq : (box27686_21_gram201_right.bind (run row27686Orientation.signs 19 0x87938493984084a78793984084a7879384939870974090738073974087a3a341403143717031)) = box27686_21_gram207_run0 := by decide +kernel

private theorem box27686_21_gram207_run : box27686_21_gram201_right.bind (run row27686Orientation.signs 19 0x87938493984084a78793984084a7879384939870974090738073974087a3a341403143717031) = box27686_21_gram207_run0 :=
  box27686_21_gram207_run0_eq

private def box27686_21_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram207_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram207_left : Option (Grid 12) := box27686_21_gram207_leftRows.map Grid.ofRows
private theorem box27686_21_gram207_left_eq : splitChild? row27686Orientation.signs box27686_21_gram207_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram207_left := by decide +kernel

private def box27686_21_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram207_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram207_right : Option (Grid 12) := box27686_21_gram207_rightRows.map Grid.ofRows
private theorem box27686_21_gram207_right_eq : splitChild? row27686Orientation.signs box27686_21_gram207_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram207_right := by decide +kernel

private def box27686_21_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram207_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b19391739073b39881939873974087a352739173a073a341403132709840974084a787938493807375a1a47143713271753170319840))).map Grid.toRows)
private def box27686_21_gram208_run0 : Option (Grid 12) := box27686_21_gram208_run0Rows.map Grid.ofRows
private theorem box27686_21_gram208_run0_eq : (box27686_21_gram207_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b19391739073b39881939873974087a352739173a073a341403132709840974084a787938493807375a1a47143713271753170319840)) = box27686_21_gram208_run0 := by decide +kernel

private def box27686_21_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram208_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b753b781b3a9a9b8))).map Grid.toRows)
private def box27686_21_gram208_run32 : Option (Grid 12) := box27686_21_gram208_run32Rows.map Grid.ofRows
private theorem box27686_21_gram208_run32_eq : (box27686_21_gram208_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b753b781b3a9a9b8)) = box27686_21_gram208_run32 := by decide +kernel

private theorem box27686_21_gram208_run : box27686_21_gram207_left.bind (run row27686Orientation.signs 40 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b19391739073b39881939873974087a352739173a073a341403132709840974084a787938493807375a1a47143713271753170319840) = box27686_21_gram208_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b19391739073b39881939873974087a352739173a073a341403132709840974084a787938493807375a1a47143713271753170319840 box27686_21_gram208_run0_eq (box27686_21_gram208_run32_eq)

def box27686_21_gram208 : Tree 12 := .close 40 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b19391739073b39881939873974087a352739173a073a341403132709840974084a787938493807375a1a47143713271753170319840
private theorem box27686_21_gram208_checked : box27686_21_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram208_run (by decide +kernel)

private def box27686_21_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram207_right.bind (run row27686Orientation.signs 29 0xb193b783b3988793819398739173974087939073974087a39073a341403132709840974084a787a38793849390738073a471a371437170319840))).map Grid.toRows)
private def box27686_21_gram209_run0 : Option (Grid 12) := box27686_21_gram209_run0Rows.map Grid.ofRows
private theorem box27686_21_gram209_run0_eq : (box27686_21_gram207_right.bind (run row27686Orientation.signs 29 0xb193b783b3988793819398739173974087939073974087a39073a341403132709840974084a787a38793849390738073a471a371437170319840)) = box27686_21_gram209_run0 := by decide +kernel

private theorem box27686_21_gram209_run : box27686_21_gram207_right.bind (run row27686Orientation.signs 29 0xb193b783b3988793819398739173974087939073974087a39073a341403132709840974084a787a38793849390738073a471a371437170319840) = box27686_21_gram209_run0 :=
  box27686_21_gram209_run0_eq

private def box27686_21_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram209_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram209_left : Option (Grid 12) := box27686_21_gram209_leftRows.map Grid.ofRows
private theorem box27686_21_gram209_left_eq : splitChild? row27686Orientation.signs box27686_21_gram209_run0 0 0 1 10 (150695091889019) false = box27686_21_gram209_left := by decide +kernel

private def box27686_21_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram209_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram209_right : Option (Grid 12) := box27686_21_gram209_rightRows.map Grid.ofRows
private theorem box27686_21_gram209_right_eq : splitChild? row27686Orientation.signs box27686_21_gram209_run0 0 0 1 10 (150695091889019) true = box27686_21_gram209_right := by decide +kernel

private def box27686_21_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram209_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a341a471))).map Grid.toRows)
private def box27686_21_gram210_run0 : Option (Grid 12) := box27686_21_gram210_run0Rows.map Grid.ofRows
private theorem box27686_21_gram210_run0_eq : (box27686_21_gram209_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a341a471)) = box27686_21_gram210_run0 := by decide +kernel

private theorem box27686_21_gram210_run : box27686_21_gram209_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a341a471) = box27686_21_gram210_run0 :=
  box27686_21_gram210_run0_eq

def box27686_21_gram210 : Tree 12 := .close 8 0xa094a983a341a490a983a073a341a471
private theorem box27686_21_gram210_checked : box27686_21_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram209_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram210_run (by decide +kernel)

private def box27686_21_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram209_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a2735273b78132a0b3a9a9b8b7a8b198b375b193b783ba73a273a051a940b7a8b398ba73987350735371a341b7a887a3a07375a1ba81a471a051a341))).map Grid.toRows)
private def box27686_21_gram211_run0 : Option (Grid 12) := box27686_21_gram211_run0Rows.map Grid.ofRows
private theorem box27686_21_gram211_run0_eq : (box27686_21_gram209_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a2735273b78132a0b3a9a9b8b7a8b198b375b193b783ba73a273a051a940b7a8b398ba73987350735371a341b7a887a3a07375a1ba81a471a051a341)) = box27686_21_gram211_run0 := by decide +kernel

private def box27686_21_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram211_run0.bind (run row27686Orientation.signs 3 0x52b6b265b2a3))).map Grid.toRows)
private def box27686_21_gram211_run32 : Option (Grid 12) := box27686_21_gram211_run32Rows.map Grid.ofRows
private theorem box27686_21_gram211_run32_eq : (box27686_21_gram211_run0.bind (run row27686Orientation.signs 3 0x52b6b265b2a3)) = box27686_21_gram211_run32 := by decide +kernel

private theorem box27686_21_gram211_run : box27686_21_gram209_right.bind (run row27686Orientation.signs 35 0x52b6b265b2a3ba73b573a2735273b78132a0b3a9a9b8b7a8b198b375b193b783ba73a273a051a940b7a8b398ba73987350735371a341b7a887a3a07375a1ba81a471a051a341) = box27686_21_gram211_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b2a3ba73b573a2735273b78132a0b3a9a9b8b7a8b198b375b193b783ba73a273a051a940b7a8b398ba73987350735371a341b7a887a3a07375a1ba81a471a051a341 box27686_21_gram211_run0_eq (box27686_21_gram211_run32_eq)

def box27686_21_gram211 : Tree 12 := .close 35 0x52b6b265b2a3ba73b573a2735273b78132a0b3a9a9b8b7a8b198b375b193b783ba73a273a051a940b7a8b398ba73987350735371a341b7a887a3a07375a1ba81a471a051a341
private theorem box27686_21_gram211_checked : box27686_21_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram209_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram211_run (by decide +kernel)

def box27686_21_gram209 : Tree 12 := .split 29 0xb193b783b3988793819398739173974087939073974087a39073a341403132709840974084a787a38793849390738073a471a371437170319840 1 10 (150695091889019) box27686_21_gram210 box27686_21_gram211
private theorem box27686_21_gram209_checked : box27686_21_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram209_run box27686_21_gram209_left_eq box27686_21_gram209_right_eq box27686_21_gram210_checked box27686_21_gram211_checked

def box27686_21_gram207 : Tree 12 := .split 19 0x87938493984084a78793984084a7879384939870974090738073974087a3a341403143717031 1 7 (-127832457398718) box27686_21_gram208 box27686_21_gram209
private theorem box27686_21_gram207_checked : box27686_21_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram201_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram207_run box27686_21_gram207_left_eq box27686_21_gram207_right_eq box27686_21_gram208_checked box27686_21_gram209_checked

def box27686_21_gram201 : Tree 12 := .split 3 0xa0515073a471 3 7 (6139022941609) box27686_21_gram202 box27686_21_gram207
private theorem box27686_21_gram201_checked : box27686_21_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram201_run box27686_21_gram201_left_eq box27686_21_gram201_right_eq box27686_21_gram202_checked box27686_21_gram207_checked

def box27686_21_gram193 : Tree 12 := .split 7 0xa941437575a1a471547197417031 1 10 (139263774643868) box27686_21_gram194 box27686_21_gram201
private theorem box27686_21_gram193_checked : box27686_21_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram181_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram193_run box27686_21_gram193_left_eq box27686_21_gram193_right_eq box27686_21_gram194_checked box27686_21_gram201_checked

def box27686_21_gram181 : Tree 12 := .split 1 0x9173 1 7 (-139263774643869) box27686_21_gram182 box27686_21_gram193
theorem box27686_21_gram181_checked : box27686_21_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram181_run box27686_21_gram181_left_eq box27686_21_gram181_right_eq box27686_21_gram182_checked box27686_21_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
