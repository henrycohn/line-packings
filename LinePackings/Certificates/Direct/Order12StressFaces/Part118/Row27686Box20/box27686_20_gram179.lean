module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram179_run : box27686_20_gram147_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram147_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram147_right

private def box27686_20_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram147_right 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram179_left : Option (Grid 12) := box27686_20_gram179_leftRows.map Grid.ofRows
private theorem box27686_20_gram179_left_eq : splitChild? row27686Orientation.signs box27686_20_gram147_right 0 0 1 7 (-138943994674911) false = box27686_20_gram179_left := by decide +kernel

private def box27686_20_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram147_right 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram179_right : Option (Grid 12) := box27686_20_gram179_rightRows.map Grid.ofRows
private theorem box27686_20_gram179_right_eq : splitChild? row27686Orientation.signs box27686_20_gram147_right 0 0 1 7 (-138943994674911) true = box27686_20_gram179_right := by decide +kernel

private def box27686_20_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram179_left.bind (run row27686Orientation.signs 9 0x97404375a974507375a1a471974175317031))).map Grid.toRows)
private def box27686_20_gram180_run0 : Option (Grid 12) := box27686_20_gram180_run0Rows.map Grid.ofRows
private theorem box27686_20_gram180_run0_eq : (box27686_20_gram179_left.bind (run row27686Orientation.signs 9 0x97404375a974507375a1a471974175317031)) = box27686_20_gram180_run0 := by decide +kernel

private theorem box27686_20_gram180_run : box27686_20_gram179_left.bind (run row27686Orientation.signs 9 0x97404375a974507375a1a471974175317031) = box27686_20_gram180_run0 :=
  box27686_20_gram180_run0_eq

private def box27686_20_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram180_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram180_left : Option (Grid 12) := box27686_20_gram180_leftRows.map Grid.ofRows
private theorem box27686_20_gram180_left_eq : splitChild? row27686Orientation.signs box27686_20_gram180_run0 0 0 1 10 (138943994674910) false = box27686_20_gram180_left := by decide +kernel

private def box27686_20_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram180_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram180_right : Option (Grid 12) := box27686_20_gram180_rightRows.map Grid.ofRows
private theorem box27686_20_gram180_right_eq : splitChild? row27686Orientation.signs box27686_20_gram180_run0 0 0 1 10 (138943994674910) true = box27686_20_gram180_right := by decide +kernel

private def box27686_20_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram180_left.bind (run row27686Orientation.signs 4 0x87a3a471a051a341))).map Grid.toRows)
private def box27686_20_gram181_run0 : Option (Grid 12) := box27686_20_gram181_run0Rows.map Grid.ofRows
private theorem box27686_20_gram181_run0_eq : (box27686_20_gram180_left.bind (run row27686Orientation.signs 4 0x87a3a471a051a341)) = box27686_20_gram181_run0 := by decide +kernel

private theorem box27686_20_gram181_run : box27686_20_gram180_left.bind (run row27686Orientation.signs 4 0x87a3a471a051a341) = box27686_20_gram181_run0 :=
  box27686_20_gram181_run0_eq

private def box27686_20_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram181_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram181_left : Option (Grid 12) := box27686_20_gram181_leftRows.map Grid.ofRows
private theorem box27686_20_gram181_left_eq : splitChild? row27686Orientation.signs box27686_20_gram181_run0 0 0 3 7 (5707186192698) false = box27686_20_gram181_left := by decide +kernel

private def box27686_20_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram181_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram181_right : Option (Grid 12) := box27686_20_gram181_rightRows.map Grid.ofRows
private theorem box27686_20_gram181_right_eq : splitChild? row27686Orientation.signs box27686_20_gram181_run0 0 0 3 7 (5707186192698) true = box27686_20_gram181_right := by decide +kernel

private def box27686_20_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram181_left.bind (run row27686Orientation.signs 12 0x8793807398708793987097408073403187a3907343717031))).map Grid.toRows)
private def box27686_20_gram182_run0 : Option (Grid 12) := box27686_20_gram182_run0Rows.map Grid.ofRows
private theorem box27686_20_gram182_run0_eq : (box27686_20_gram181_left.bind (run row27686Orientation.signs 12 0x8793807398708793987097408073403187a3907343717031)) = box27686_20_gram182_run0 := by decide +kernel

private theorem box27686_20_gram182_run : box27686_20_gram181_left.bind (run row27686Orientation.signs 12 0x8793807398708793987097408073403187a3907343717031) = box27686_20_gram182_run0 :=
  box27686_20_gram182_run0_eq

private def box27686_20_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram182_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram182_left : Option (Grid 12) := box27686_20_gram182_leftRows.map Grid.ofRows
private theorem box27686_20_gram182_left_eq : splitChild? row27686Orientation.signs box27686_20_gram182_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram182_left := by decide +kernel

private def box27686_20_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram182_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram182_right : Option (Grid 12) := box27686_20_gram182_rightRows.map Grid.ofRows
private theorem box27686_20_gram182_right_eq : splitChild? row27686Orientation.signs box27686_20_gram182_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram182_right := by decide +kernel

private def box27686_20_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram182_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a9409740a983a07390738073a471a371437170319870))).map Grid.toRows)
private def box27686_20_gram183_run0 : Option (Grid 12) := box27686_20_gram183_run0Rows.map Grid.ofRows
private theorem box27686_20_gram183_run0_eq : (box27686_20_gram182_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a9409740a983a07390738073a471a371437170319870)) = box27686_20_gram183_run0 := by decide +kernel

private theorem box27686_20_gram183_run : box27686_20_gram182_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a9409740a983a07390738073a471a371437170319870) = box27686_20_gram183_run0 :=
  box27686_20_gram183_run0_eq

def box27686_20_gram183 : Tree 12 := .close 15 0xa983a341a4909870a9409740a983a07390738073a471a371437170319870
private theorem box27686_20_gram183_checked : box27686_20_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram183_run (by decide +kernel)

private def box27686_20_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram182_right.bind (run row27686Orientation.signs 17 0xa094a9839873a073a3414031a4909870974087a380a3a983a0739073a37143717031))).map Grid.toRows)
private def box27686_20_gram184_run0 : Option (Grid 12) := box27686_20_gram184_run0Rows.map Grid.ofRows
private theorem box27686_20_gram184_run0_eq : (box27686_20_gram182_right.bind (run row27686Orientation.signs 17 0xa094a9839873a073a3414031a4909870974087a380a3a983a0739073a37143717031)) = box27686_20_gram184_run0 := by decide +kernel

private theorem box27686_20_gram184_run : box27686_20_gram182_right.bind (run row27686Orientation.signs 17 0xa094a9839873a073a3414031a4909870974087a380a3a983a0739073a37143717031) = box27686_20_gram184_run0 :=
  box27686_20_gram184_run0_eq

def box27686_20_gram184 : Tree 12 := .close 17 0xa094a9839873a073a3414031a4909870974087a380a3a983a0739073a37143717031
private theorem box27686_20_gram184_checked : box27686_20_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram184_run (by decide +kernel)

def box27686_20_gram182 : Tree 12 := .split 12 0x8793807398708793987097408073403187a3907343717031 1 7 (-150397822255977) box27686_20_gram183 box27686_20_gram184
private theorem box27686_20_gram182_checked : box27686_20_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram182_run box27686_20_gram182_left_eq box27686_20_gram182_right_eq box27686_20_gram183_checked box27686_20_gram184_checked

private def box27686_20_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram181_right.bind (run row27686Orientation.signs 28 0xa094a9839873a0739073a341a490a37073a88793a9839870974087a38793a07390738073a34140319870a370974087a39073807343717031))).map Grid.toRows)
private def box27686_20_gram185_run0 : Option (Grid 12) := box27686_20_gram185_run0Rows.map Grid.ofRows
private theorem box27686_20_gram185_run0_eq : (box27686_20_gram181_right.bind (run row27686Orientation.signs 28 0xa094a9839873a0739073a341a490a37073a88793a9839870974087a38793a07390738073a34140319870a370974087a39073807343717031)) = box27686_20_gram185_run0 := by decide +kernel

private theorem box27686_20_gram185_run : box27686_20_gram181_right.bind (run row27686Orientation.signs 28 0xa094a9839873a0739073a341a490a37073a88793a9839870974087a38793a07390738073a34140319870a370974087a39073807343717031) = box27686_20_gram185_run0 :=
  box27686_20_gram185_run0_eq

def box27686_20_gram185 : Tree 12 := .close 28 0xa094a9839873a0739073a341a490a37073a88793a9839870974087a38793a07390738073a34140319870a370974087a39073807343717031
private theorem box27686_20_gram185_checked : box27686_20_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram181_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram185_run (by decide +kernel)

def box27686_20_gram181 : Tree 12 := .split 4 0x87a3a471a051a341 3 7 (5707186192698) box27686_20_gram182 box27686_20_gram185
private theorem box27686_20_gram181_checked : box27686_20_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram181_run box27686_20_gram181_left_eq box27686_20_gram181_right_eq box27686_20_gram182_checked box27686_20_gram185_checked

private def box27686_20_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram180_right.bind (run row27686Orientation.signs 8 0x87a380a3a3515371a04175a1a471a051))).map Grid.toRows)
private def box27686_20_gram186_run0 : Option (Grid 12) := box27686_20_gram186_run0Rows.map Grid.ofRows
private theorem box27686_20_gram186_run0_eq : (box27686_20_gram180_right.bind (run row27686Orientation.signs 8 0x87a380a3a3515371a04175a1a471a051)) = box27686_20_gram186_run0 := by decide +kernel

private theorem box27686_20_gram186_run : box27686_20_gram180_right.bind (run row27686Orientation.signs 8 0x87a380a3a3515371a04175a1a471a051) = box27686_20_gram186_run0 :=
  box27686_20_gram186_run0_eq

private def box27686_20_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram186_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram186_left : Option (Grid 12) := box27686_20_gram186_leftRows.map Grid.ofRows
private theorem box27686_20_gram186_left_eq : splitChild? row27686Orientation.signs box27686_20_gram186_run0 0 0 3 7 (5707186192698) false = box27686_20_gram186_left := by decide +kernel

private def box27686_20_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram186_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram186_right : Option (Grid 12) := box27686_20_gram186_rightRows.map Grid.ofRows
private theorem box27686_20_gram186_right_eq : splitChild? row27686Orientation.signs box27686_20_gram186_run0 0 0 3 7 (5707186192698) true = box27686_20_gram186_right := by decide +kernel

private def box27686_20_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram186_left.bind (run row27686Orientation.signs 8 0x9870879380739870974087a390737031))).map Grid.toRows)
private def box27686_20_gram187_run0 : Option (Grid 12) := box27686_20_gram187_run0Rows.map Grid.ofRows
private theorem box27686_20_gram187_run0_eq : (box27686_20_gram186_left.bind (run row27686Orientation.signs 8 0x9870879380739870974087a390737031)) = box27686_20_gram187_run0 := by decide +kernel

private theorem box27686_20_gram187_run : box27686_20_gram186_left.bind (run row27686Orientation.signs 8 0x9870879380739870974087a390737031) = box27686_20_gram187_run0 :=
  box27686_20_gram187_run0_eq

private def box27686_20_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram187_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram187_left : Option (Grid 12) := box27686_20_gram187_leftRows.map Grid.ofRows
private theorem box27686_20_gram187_left_eq : splitChild? row27686Orientation.signs box27686_20_gram187_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram187_left := by decide +kernel

private def box27686_20_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram187_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram187_right : Option (Grid 12) := box27686_20_gram187_rightRows.map Grid.ofRows
private theorem box27686_20_gram187_right_eq : splitChild? row27686Orientation.signs box27686_20_gram187_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram187_right := by decide +kernel

private def box27686_20_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram187_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_20_gram188_run0 : Option (Grid 12) := box27686_20_gram188_run0Rows.map Grid.ofRows
private theorem box27686_20_gram188_run0_eq : (box27686_20_gram187_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_20_gram188_run0 := by decide +kernel

private theorem box27686_20_gram188_run : box27686_20_gram187_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_20_gram188_run0 :=
  box27686_20_gram188_run0_eq

def box27686_20_gram188 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_20_gram188_checked : box27686_20_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram188_run (by decide +kernel)

private def box27686_20_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram187_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b193819398739173a9409740b39887a39873a3414031a47143717031))).map Grid.toRows)
private def box27686_20_gram189_run0 : Option (Grid 12) := box27686_20_gram189_run0Rows.map Grid.ofRows
private theorem box27686_20_gram189_run0_eq : (box27686_20_gram187_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b193819398739173a9409740b39887a39873a3414031a47143717031)) = box27686_20_gram189_run0 := by decide +kernel

private theorem box27686_20_gram189_run : box27686_20_gram187_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81b198b193819398739173a9409740b39887a39873a3414031a47143717031) = box27686_20_gram189_run0 :=
  box27686_20_gram189_run0_eq

def box27686_20_gram189 : Tree 12 := .close 19 0x40a9a9b8a073ba81b198b193819398739173a9409740b39887a39873a3414031a47143717031
private theorem box27686_20_gram189_checked : box27686_20_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram189_run (by decide +kernel)

def box27686_20_gram187 : Tree 12 := .split 8 0x9870879380739870974087a390737031 1 7 (-150397822255977) box27686_20_gram188 box27686_20_gram189
private theorem box27686_20_gram187_checked : box27686_20_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram187_run box27686_20_gram187_left_eq box27686_20_gram187_right_eq box27686_20_gram188_checked box27686_20_gram189_checked

private def box27686_20_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram186_right.bind (run row27686Orientation.signs 23 0x75a35371a3417531a49073a88793a9839873a073a34198709740a37587a387939073807353714371753170319870))).map Grid.toRows)
private def box27686_20_gram190_run0 : Option (Grid 12) := box27686_20_gram190_run0Rows.map Grid.ofRows
private theorem box27686_20_gram190_run0_eq : (box27686_20_gram186_right.bind (run row27686Orientation.signs 23 0x75a35371a3417531a49073a88793a9839873a073a34198709740a37587a387939073807353714371753170319870)) = box27686_20_gram190_run0 := by decide +kernel

private theorem box27686_20_gram190_run : box27686_20_gram186_right.bind (run row27686Orientation.signs 23 0x75a35371a3417531a49073a88793a9839873a073a34198709740a37587a387939073807353714371753170319870) = box27686_20_gram190_run0 :=
  box27686_20_gram190_run0_eq

def box27686_20_gram190 : Tree 12 := .close 23 0x75a35371a3417531a49073a88793a9839873a073a34198709740a37587a387939073807353714371753170319870
private theorem box27686_20_gram190_checked : box27686_20_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram190_run (by decide +kernel)

def box27686_20_gram186 : Tree 12 := .split 8 0x87a380a3a3515371a04175a1a471a051 3 7 (5707186192698) box27686_20_gram187 box27686_20_gram190
private theorem box27686_20_gram186_checked : box27686_20_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram186_run box27686_20_gram186_left_eq box27686_20_gram186_right_eq box27686_20_gram187_checked box27686_20_gram190_checked

def box27686_20_gram180 : Tree 12 := .split 9 0x97404375a974507375a1a471974175317031 1 10 (138943994674910) box27686_20_gram181 box27686_20_gram186
private theorem box27686_20_gram180_checked : box27686_20_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram180_run box27686_20_gram180_left_eq box27686_20_gram180_right_eq box27686_20_gram181_checked box27686_20_gram186_checked

private def box27686_20_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram179_right.bind (run row27686Orientation.signs 3 0xa97497417031))).map Grid.toRows)
private def box27686_20_gram191_run0 : Option (Grid 12) := box27686_20_gram191_run0Rows.map Grid.ofRows
private theorem box27686_20_gram191_run0_eq : (box27686_20_gram179_right.bind (run row27686Orientation.signs 3 0xa97497417031)) = box27686_20_gram191_run0 := by decide +kernel

private theorem box27686_20_gram191_run : box27686_20_gram179_right.bind (run row27686Orientation.signs 3 0xa97497417031) = box27686_20_gram191_run0 :=
  box27686_20_gram191_run0_eq

private def box27686_20_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram191_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram191_left : Option (Grid 12) := box27686_20_gram191_leftRows.map Grid.ofRows
private theorem box27686_20_gram191_left_eq : splitChild? row27686Orientation.signs box27686_20_gram191_run0 0 0 1 10 (138943994674910) false = box27686_20_gram191_left := by decide +kernel

private def box27686_20_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram191_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram191_right : Option (Grid 12) := box27686_20_gram191_rightRows.map Grid.ofRows
private theorem box27686_20_gram191_right_eq : splitChild? row27686Orientation.signs box27686_20_gram191_run0 0 0 1 10 (138943994674910) true = box27686_20_gram191_right := by decide +kernel

private def box27686_20_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram191_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_20_gram192_run0 : Option (Grid 12) := box27686_20_gram192_run0Rows.map Grid.ofRows
private theorem box27686_20_gram192_run0_eq : (box27686_20_gram191_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_20_gram192_run0 := by decide +kernel

private theorem box27686_20_gram192_run : box27686_20_gram191_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_20_gram192_run0 :=
  box27686_20_gram192_run0_eq

private def box27686_20_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram192_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram192_left : Option (Grid 12) := box27686_20_gram192_leftRows.map Grid.ofRows
private theorem box27686_20_gram192_left_eq : splitChild? row27686Orientation.signs box27686_20_gram192_run0 0 0 3 7 (5707186192698) false = box27686_20_gram192_left := by decide +kernel

private def box27686_20_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram192_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram192_right : Option (Grid 12) := box27686_20_gram192_rightRows.map Grid.ofRows
private theorem box27686_20_gram192_right_eq : splitChild? row27686Orientation.signs box27686_20_gram192_run0 0 0 3 7 (5707186192698) true = box27686_20_gram192_right := by decide +kernel

private def box27686_20_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram192_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371))).map Grid.toRows)
private def box27686_20_gram193_run0 : Option (Grid 12) := box27686_20_gram193_run0Rows.map Grid.ofRows
private theorem box27686_20_gram193_run0_eq : (box27686_20_gram192_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371)) = box27686_20_gram193_run0 := by decide +kernel

private theorem box27686_20_gram193_run : box27686_20_gram192_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371) = box27686_20_gram193_run0 :=
  box27686_20_gram193_run0_eq

private def box27686_20_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram193_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram193_left : Option (Grid 12) := box27686_20_gram193_leftRows.map Grid.ofRows
private theorem box27686_20_gram193_left_eq : splitChild? row27686Orientation.signs box27686_20_gram193_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram193_left := by decide +kernel

private def box27686_20_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram193_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram193_right : Option (Grid 12) := box27686_20_gram193_rightRows.map Grid.ofRows
private theorem box27686_20_gram193_right_eq : splitChild? row27686Orientation.signs box27686_20_gram193_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram193_right := by decide +kernel

private def box27686_20_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram193_left.bind (run row27686Orientation.signs 29 0xa094a0848493a98398738073a341a490a9409840974084a787a387938493a98390738073a341a04140319870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_20_gram194_run0 : Option (Grid 12) := box27686_20_gram194_run0Rows.map Grid.ofRows
private theorem box27686_20_gram194_run0_eq : (box27686_20_gram193_left.bind (run row27686Orientation.signs 29 0xa094a0848493a98398738073a341a490a9409840974084a787a387938493a98390738073a341a04140319870974087a38073a471a37143717031)) = box27686_20_gram194_run0 := by decide +kernel

private theorem box27686_20_gram194_run : box27686_20_gram193_left.bind (run row27686Orientation.signs 29 0xa094a0848493a98398738073a341a490a9409840974084a787a387938493a98390738073a341a04140319870974087a38073a471a37143717031) = box27686_20_gram194_run0 :=
  box27686_20_gram194_run0_eq

def box27686_20_gram194 : Tree 12 := .close 29 0xa094a0848493a98398738073a341a490a9409840974084a787a387938493a98390738073a341a04140319870974087a38073a471a37143717031
private theorem box27686_20_gram194_checked : box27686_20_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram194_run (by decide +kernel)

private def box27686_20_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram193_right.bind (run row27686Orientation.signs 17 0x73a887939840974084a787938493807398714031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram195_run0 : Option (Grid 12) := box27686_20_gram195_run0Rows.map Grid.ofRows
private theorem box27686_20_gram195_run0_eq : (box27686_20_gram193_right.bind (run row27686Orientation.signs 17 0x73a887939840974084a787938493807398714031974087a39143a471a37143717031)) = box27686_20_gram195_run0 := by decide +kernel

private theorem box27686_20_gram195_run : box27686_20_gram193_right.bind (run row27686Orientation.signs 17 0x73a887939840974084a787938493807398714031974087a39143a471a37143717031) = box27686_20_gram195_run0 :=
  box27686_20_gram195_run0_eq

def box27686_20_gram195 : Tree 12 := .close 17 0x73a887939840974084a787938493807398714031974087a39143a471a37143717031
private theorem box27686_20_gram195_checked : box27686_20_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram195_run (by decide +kernel)

def box27686_20_gram193 : Tree 12 := .split 4 0x403187a3a3714371 1 7 (-127490167093845) box27686_20_gram194 box27686_20_gram195
private theorem box27686_20_gram193_checked : box27686_20_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram193_run box27686_20_gram193_left_eq box27686_20_gram193_right_eq box27686_20_gram194_checked box27686_20_gram195_checked

private def box27686_20_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram192_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_20_gram196_run0 : Option (Grid 12) := box27686_20_gram196_run0Rows.map Grid.ofRows
private theorem box27686_20_gram196_run0_eq : (box27686_20_gram192_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031)) = box27686_20_gram196_run0 := by decide +kernel

private theorem box27686_20_gram196_run : box27686_20_gram192_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031) = box27686_20_gram196_run0 :=
  box27686_20_gram196_run0_eq

private def box27686_20_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram196_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram196_left : Option (Grid 12) := box27686_20_gram196_leftRows.map Grid.ofRows
private theorem box27686_20_gram196_left_eq : splitChild? row27686Orientation.signs box27686_20_gram196_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram196_left := by decide +kernel

private def box27686_20_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram196_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram196_right : Option (Grid 12) := box27686_20_gram196_rightRows.map Grid.ofRows
private theorem box27686_20_gram196_right_eq : splitChild? row27686Orientation.signs box27686_20_gram196_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram196_right := by decide +kernel

private def box27686_20_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_20_gram197_run0 : Option (Grid 12) := box27686_20_gram197_run0Rows.map Grid.ofRows
private theorem box27686_20_gram197_run0_eq : (box27686_20_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031)) = box27686_20_gram197_run0 := by decide +kernel

private theorem box27686_20_gram197_run : box27686_20_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031) = box27686_20_gram197_run0 :=
  box27686_20_gram197_run0_eq

def box27686_20_gram197 : Tree 12 := .close 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031
private theorem box27686_20_gram197_checked : box27686_20_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram197_run (by decide +kernel)

private def box27686_20_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram196_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram198_run0 : Option (Grid 12) := box27686_20_gram198_run0Rows.map Grid.ofRows
private theorem box27686_20_gram198_run0_eq : (box27686_20_gram196_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031)) = box27686_20_gram198_run0 := by decide +kernel

private theorem box27686_20_gram198_run : box27686_20_gram196_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031) = box27686_20_gram198_run0 :=
  box27686_20_gram198_run0_eq

def box27686_20_gram198 : Tree 12 := .close 27 0xa094a0848493a9838073a341a490a940984084a787a387938493a983a073907380739871a3414031974087a39143a471a37143717031
private theorem box27686_20_gram198_checked : box27686_20_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram198_run (by decide +kernel)

def box27686_20_gram196 : Tree 12 := .split 7 0x974087a3a3414031a37143717031 1 7 (-127490167093845) box27686_20_gram197 box27686_20_gram198
private theorem box27686_20_gram196_checked : box27686_20_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram196_run box27686_20_gram196_left_eq box27686_20_gram196_right_eq box27686_20_gram197_checked box27686_20_gram198_checked

def box27686_20_gram192 : Tree 12 := .split 3 0xa051507375a1 3 7 (5707186192698) box27686_20_gram193 box27686_20_gram196
private theorem box27686_20_gram192_checked : box27686_20_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram191_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram192_run box27686_20_gram192_left_eq box27686_20_gram192_right_eq box27686_20_gram193_checked box27686_20_gram196_checked

private def box27686_20_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471))).map Grid.toRows)
private def box27686_20_gram199_run0 : Option (Grid 12) := box27686_20_gram199_run0Rows.map Grid.ofRows
private theorem box27686_20_gram199_run0_eq : (box27686_20_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471)) = box27686_20_gram199_run0 := by decide +kernel

private theorem box27686_20_gram199_run : box27686_20_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471) = box27686_20_gram199_run0 :=
  box27686_20_gram199_run0_eq

private def box27686_20_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram199_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram199_left : Option (Grid 12) := box27686_20_gram199_leftRows.map Grid.ofRows
private theorem box27686_20_gram199_left_eq : splitChild? row27686Orientation.signs box27686_20_gram199_run0 0 0 3 7 (5707186192698) false = box27686_20_gram199_left := by decide +kernel

private def box27686_20_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram199_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram199_right : Option (Grid 12) := box27686_20_gram199_rightRows.map Grid.ofRows
private theorem box27686_20_gram199_right_eq : splitChild? row27686Orientation.signs box27686_20_gram199_run0 0 0 3 7 (5707186192698) true = box27686_20_gram199_right := by decide +kernel

private def box27686_20_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram199_left.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031))).map Grid.toRows)
private def box27686_20_gram200_run0 : Option (Grid 12) := box27686_20_gram200_run0Rows.map Grid.ofRows
private theorem box27686_20_gram200_run0_eq : (box27686_20_gram199_left.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031)) = box27686_20_gram200_run0 := by decide +kernel

private theorem box27686_20_gram200_run : box27686_20_gram199_left.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031) = box27686_20_gram200_run0 :=
  box27686_20_gram200_run0_eq

private def box27686_20_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram200_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram200_left : Option (Grid 12) := box27686_20_gram200_leftRows.map Grid.ofRows
private theorem box27686_20_gram200_left_eq : splitChild? row27686Orientation.signs box27686_20_gram200_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram200_left := by decide +kernel

private def box27686_20_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram200_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram200_right : Option (Grid 12) := box27686_20_gram200_rightRows.map Grid.ofRows
private theorem box27686_20_gram200_right_eq : splitChild? row27686Orientation.signs box27686_20_gram200_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram200_right := by decide +kernel

private def box27686_20_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram200_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273a341a490b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873a0515031974098105273917390738073537140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram201_run0 : Option (Grid 12) := box27686_20_gram201_run0Rows.map Grid.ofRows
private theorem box27686_20_gram201_run0_eq : (box27686_20_gram200_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273a341a490b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873a0515031974098105273917390738073537140313270974087a375a1a471a37143717031)) = box27686_20_gram201_run0 := by decide +kernel

private def box27686_20_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram201_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273))).map Grid.toRows)
private def box27686_20_gram201_run32 : Option (Grid 12) := box27686_20_gram201_run32Rows.map Grid.ofRows
private theorem box27686_20_gram201_run32_eq : (box27686_20_gram201_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273)) = box27686_20_gram201_run32 := by decide +kernel

private theorem box27686_20_gram201_run : box27686_20_gram200_left.bind (run row27686Orientation.signs 44 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273a341a490b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873a0515031974098105273917390738073537140313270974087a375a1a471a37143717031) = box27686_20_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273a341a490b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873a0515031974098105273917390738073537140313270974087a375a1a471a37143717031 box27686_20_gram201_run0_eq (box27686_20_gram201_run32_eq)

def box27686_20_gram201 : Tree 12 := .close 44 0xb265b573b273b753b39752b6b265b7a3b783ba73b573b273a341a490b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873a0515031974098105273917390738073537140313270974087a375a1a471a37143717031
private theorem box27686_20_gram201_checked : box27686_20_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram201_run (by decide +kernel)

private def box27686_20_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram200_right.bind (run row27686Orientation.signs 25 0xb193b783b398879398739173907398409740217390738073507384714031327084a787a38793849375a19871a37143717031))).map Grid.toRows)
private def box27686_20_gram202_run0 : Option (Grid 12) := box27686_20_gram202_run0Rows.map Grid.ofRows
private theorem box27686_20_gram202_run0_eq : (box27686_20_gram200_right.bind (run row27686Orientation.signs 25 0xb193b783b398879398739173907398409740217390738073507384714031327084a787a38793849375a19871a37143717031)) = box27686_20_gram202_run0 := by decide +kernel

private theorem box27686_20_gram202_run : box27686_20_gram200_right.bind (run row27686Orientation.signs 25 0xb193b783b398879398739173907398409740217390738073507384714031327084a787a38793849375a19871a37143717031) = box27686_20_gram202_run0 :=
  box27686_20_gram202_run0_eq

private def box27686_20_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram202_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram202_left : Option (Grid 12) := box27686_20_gram202_leftRows.map Grid.ofRows
private theorem box27686_20_gram202_left_eq : splitChild? row27686Orientation.signs box27686_20_gram202_run0 0 0 1 10 (150397822255976) false = box27686_20_gram202_left := by decide +kernel

private def box27686_20_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram202_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram202_right : Option (Grid 12) := box27686_20_gram202_rightRows.map Grid.ofRows
private theorem box27686_20_gram202_right_eq : splitChild? row27686Orientation.signs box27686_20_gram202_run0 0 0 1 10 (150397822255976) true = box27686_20_gram202_right := by decide +kernel

private def box27686_20_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram202_left.bind (run row27686Orientation.signs 30 0xa15252b6b265b2a3ba93ba73b573b3a9b7a8b375ba83b783b573a940b3a9b398b79497a3a9839873a2735273a341a041a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram203_run0 : Option (Grid 12) := box27686_20_gram203_run0Rows.map Grid.ofRows
private theorem box27686_20_gram203_run0_eq : (box27686_20_gram202_left.bind (run row27686Orientation.signs 30 0xa15252b6b265b2a3ba93ba73b573b3a9b7a8b375ba83b783b573a940b3a9b398b79497a3a9839873a2735273a341a041a94087a375a1a471a371a051)) = box27686_20_gram203_run0 := by decide +kernel

private theorem box27686_20_gram203_run : box27686_20_gram202_left.bind (run row27686Orientation.signs 30 0xa15252b6b265b2a3ba93ba73b573b3a9b7a8b375ba83b783b573a940b3a9b398b79497a3a9839873a2735273a341a041a94087a375a1a471a371a051) = box27686_20_gram203_run0 :=
  box27686_20_gram203_run0_eq

def box27686_20_gram203 : Tree 12 := .close 30 0xa15252b6b265b2a3ba93ba73b573b3a9b7a8b375ba83b783b573a940b3a9b398b79497a3a9839873a2735273a341a041a94087a375a1a471a371a051
private theorem box27686_20_gram203_checked : box27686_20_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram203_run (by decide +kernel)

private def box27686_20_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram202_right.bind (run row27686Orientation.signs 31 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a371))).map Grid.toRows)
private def box27686_20_gram204_run0 : Option (Grid 12) := box27686_20_gram204_run0Rows.map Grid.ofRows
private theorem box27686_20_gram204_run0_eq : (box27686_20_gram202_right.bind (run row27686Orientation.signs 31 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a371)) = box27686_20_gram204_run0 := by decide +kernel

private theorem box27686_20_gram204_run : box27686_20_gram202_right.bind (run row27686Orientation.signs 31 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a371) = box27686_20_gram204_run0 :=
  box27686_20_gram204_run0_eq

def box27686_20_gram204 : Tree 12 := .close 31 0xb265b573b273b753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b198b1939873ba81a0515031b39887a39873527381735371a34187a375a1a471a371
private theorem box27686_20_gram204_checked : box27686_20_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram204_run (by decide +kernel)

def box27686_20_gram202 : Tree 12 := .split 25 0xb193b783b398879398739173907398409740217390738073507384714031327084a787a38793849375a19871a37143717031 1 10 (150397822255976) box27686_20_gram203 box27686_20_gram204
private theorem box27686_20_gram202_checked : box27686_20_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram202_run box27686_20_gram202_left_eq box27686_20_gram202_right_eq box27686_20_gram203_checked box27686_20_gram204_checked

def box27686_20_gram200 : Tree 12 := .split 7 0x9173974087a3a341403143717031 1 7 (-127490167093845) box27686_20_gram201 box27686_20_gram202
private theorem box27686_20_gram200_checked : box27686_20_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram200_run box27686_20_gram200_left_eq box27686_20_gram200_right_eq box27686_20_gram201_checked box27686_20_gram202_checked

private def box27686_20_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram199_right.bind (run row27686Orientation.signs 20 0x8493984084a78793984084a787938493987087939870974090738073974087a3a341403143717031))).map Grid.toRows)
private def box27686_20_gram205_run0 : Option (Grid 12) := box27686_20_gram205_run0Rows.map Grid.ofRows
private theorem box27686_20_gram205_run0_eq : (box27686_20_gram199_right.bind (run row27686Orientation.signs 20 0x8493984084a78793984084a787938493987087939870974090738073974087a3a341403143717031)) = box27686_20_gram205_run0 := by decide +kernel

private theorem box27686_20_gram205_run : box27686_20_gram199_right.bind (run row27686Orientation.signs 20 0x8493984084a78793984084a787938493987087939870974090738073974087a3a341403143717031) = box27686_20_gram205_run0 :=
  box27686_20_gram205_run0_eq

private def box27686_20_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram205_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram205_left : Option (Grid 12) := box27686_20_gram205_leftRows.map Grid.ofRows
private theorem box27686_20_gram205_left_eq : splitChild? row27686Orientation.signs box27686_20_gram205_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram205_left := by decide +kernel

private def box27686_20_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram205_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram205_right : Option (Grid 12) := box27686_20_gram205_rightRows.map Grid.ofRows
private theorem box27686_20_gram205_right_eq : splitChild? row27686Orientation.signs box27686_20_gram205_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram205_right := by decide +kernel

private def box27686_20_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram205_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b193819391739073b3989873974087a35273a073a34140313270984084a787938493807375a1a4714371753170319840))).map Grid.toRows)
private def box27686_20_gram206_run0 : Option (Grid 12) := box27686_20_gram206_run0Rows.map Grid.ofRows
private theorem box27686_20_gram206_run0_eq : (box27686_20_gram205_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b193819391739073b3989873974087a35273a073a34140313270984084a787938493807375a1a4714371753170319840)) = box27686_20_gram206_run0 := by decide +kernel

private def box27686_20_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram206_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753))).map Grid.toRows)
private def box27686_20_gram206_run32 : Option (Grid 12) := box27686_20_gram206_run32Rows.map Grid.ofRows
private theorem box27686_20_gram206_run32_eq : (box27686_20_gram206_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753)) = box27686_20_gram206_run32 := by decide +kernel

private theorem box27686_20_gram206_run : box27686_20_gram205_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b193819391739073b3989873974087a35273a073a34140313270984084a787938493807375a1a4714371753170319840) = box27686_20_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b193819391739073b3989873974087a35273a073a34140313270984084a787938493807375a1a4714371753170319840 box27686_20_gram206_run0_eq (box27686_20_gram206_run32_eq)

def box27686_20_gram206 : Tree 12 := .close 37 0x52b6b265b573b273b753b781b3a9a9b8b7a8ba81a940b1988793b193819391739073b3989873974087a35273a073a34140313270984084a787938493807375a1a4714371753170319840
private theorem box27686_20_gram206_checked : box27686_20_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram205_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram206_run (by decide +kernel)

private def box27686_20_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram205_right.bind (run row27686Orientation.signs 29 0xb193b783b39887938193987391739740914087939073974087a3a34140313270984084a787a387938493907380735073a471a371437170319840))).map Grid.toRows)
private def box27686_20_gram207_run0 : Option (Grid 12) := box27686_20_gram207_run0Rows.map Grid.ofRows
private theorem box27686_20_gram207_run0_eq : (box27686_20_gram205_right.bind (run row27686Orientation.signs 29 0xb193b783b39887938193987391739740914087939073974087a3a34140313270984084a787a387938493907380735073a471a371437170319840)) = box27686_20_gram207_run0 := by decide +kernel

private theorem box27686_20_gram207_run : box27686_20_gram205_right.bind (run row27686Orientation.signs 29 0xb193b783b39887938193987391739740914087939073974087a3a34140313270984084a787a387938493907380735073a471a371437170319840) = box27686_20_gram207_run0 :=
  box27686_20_gram207_run0_eq

private def box27686_20_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram207_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram207_left : Option (Grid 12) := box27686_20_gram207_leftRows.map Grid.ofRows
private theorem box27686_20_gram207_left_eq : splitChild? row27686Orientation.signs box27686_20_gram207_run0 0 0 1 10 (150397822255976) false = box27686_20_gram207_left := by decide +kernel

private def box27686_20_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram207_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram207_right : Option (Grid 12) := box27686_20_gram207_rightRows.map Grid.ofRows
private theorem box27686_20_gram207_right_eq : splitChild? row27686Orientation.signs box27686_20_gram207_run0 0 0 1 10 (150397822255976) true = box27686_20_gram207_right := by decide +kernel

private def box27686_20_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram207_left.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a051a341))).map Grid.toRows)
private def box27686_20_gram208_run0 : Option (Grid 12) := box27686_20_gram208_run0Rows.map Grid.ofRows
private theorem box27686_20_gram208_run0_eq : (box27686_20_gram207_left.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a051a341)) = box27686_20_gram208_run0 := by decide +kernel

private theorem box27686_20_gram208_run : box27686_20_gram207_left.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a051a341) = box27686_20_gram208_run0 :=
  box27686_20_gram208_run0_eq

def box27686_20_gram208 : Tree 12 := .close 9 0xa094a983a341a490a983a073a471a051a341
private theorem box27686_20_gram208_checked : box27686_20_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram208_run (by decide +kernel)

private def box27686_20_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram207_right.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b3a9a9b8ba73a940b7a8b398ba739873a2735273a341a041b7a887a375a1ba81a471a051a341))).map Grid.toRows)
private def box27686_20_gram209_run0 : Option (Grid 12) := box27686_20_gram209_run0Rows.map Grid.ofRows
private theorem box27686_20_gram209_run0_eq : (box27686_20_gram207_right.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b3a9a9b8ba73a940b7a8b398ba739873a2735273a341a041b7a887a375a1ba81a471a051a341)) = box27686_20_gram209_run0 := by decide +kernel

private theorem box27686_20_gram209_run : box27686_20_gram207_right.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b573b3a9a9b8ba73a940b7a8b398ba739873a2735273a341a041b7a887a375a1ba81a471a051a341) = box27686_20_gram209_run0 :=
  box27686_20_gram209_run0_eq

def box27686_20_gram209 : Tree 12 := .close 23 0x52b6b265b2a3b573b3a9a9b8ba73a940b7a8b398ba739873a2735273a341a041b7a887a375a1ba81a471a051a341
private theorem box27686_20_gram209_checked : box27686_20_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram209_run (by decide +kernel)

def box27686_20_gram207 : Tree 12 := .split 29 0xb193b783b39887938193987391739740914087939073974087a3a34140313270984084a787a387938493907380735073a471a371437170319840 1 10 (150397822255976) box27686_20_gram208 box27686_20_gram209
private theorem box27686_20_gram207_checked : box27686_20_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram207_run box27686_20_gram207_left_eq box27686_20_gram207_right_eq box27686_20_gram208_checked box27686_20_gram209_checked

def box27686_20_gram205 : Tree 12 := .split 20 0x8493984084a78793984084a787938493987087939870974090738073974087a3a341403143717031 1 7 (-127490167093845) box27686_20_gram206 box27686_20_gram207
private theorem box27686_20_gram205_checked : box27686_20_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram205_run box27686_20_gram205_left_eq box27686_20_gram205_right_eq box27686_20_gram206_checked box27686_20_gram207_checked

def box27686_20_gram199 : Tree 12 := .split 3 0xa0515073a471 3 7 (5707186192698) box27686_20_gram200 box27686_20_gram205
private theorem box27686_20_gram199_checked : box27686_20_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram199_run box27686_20_gram199_left_eq box27686_20_gram199_right_eq box27686_20_gram200_checked box27686_20_gram205_checked

def box27686_20_gram191 : Tree 12 := .split 3 0xa97497417031 1 10 (138943994674910) box27686_20_gram192 box27686_20_gram199
private theorem box27686_20_gram191_checked : box27686_20_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram179_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram191_run box27686_20_gram191_left_eq box27686_20_gram191_right_eq box27686_20_gram192_checked box27686_20_gram199_checked

def box27686_20_gram179 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram180 box27686_20_gram191
theorem box27686_20_gram179_checked : box27686_20_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram179_run box27686_20_gram179_left_eq box27686_20_gram179_right_eq box27686_20_gram180_checked box27686_20_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
