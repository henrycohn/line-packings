module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram184_run : box19941_28_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram2_right

private def box19941_28_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram2_right 0 0 4 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram184_left : Option (Grid 12) := box19941_28_gram184_leftRows.map Grid.ofRows
private theorem box19941_28_gram184_left_eq : splitChild? row19941Orientation.signs box19941_28_gram2_right 0 0 4 11 (164053118406456) false = box19941_28_gram184_left := by decide +kernel

private def box19941_28_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram2_right 0 0 4 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram184_right : Option (Grid 12) := box19941_28_gram184_rightRows.map Grid.ofRows
private theorem box19941_28_gram184_right_eq : splitChild? row19941Orientation.signs box19941_28_gram2_right 0 0 4 11 (164053118406456) true = box19941_28_gram184_right := by decide +kernel

private theorem box19941_28_gram185_run : box19941_28_gram184_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram184_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram184_left

private def box19941_28_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram184_left 0 0 1 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram185_left : Option (Grid 12) := box19941_28_gram185_leftRows.map Grid.ofRows
private theorem box19941_28_gram185_left_eq : splitChild? row19941Orientation.signs box19941_28_gram184_left 0 0 1 11 (73869947641292) false = box19941_28_gram185_left := by decide +kernel

private def box19941_28_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram184_left 0 0 1 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram185_right : Option (Grid 12) := box19941_28_gram185_rightRows.map Grid.ofRows
private theorem box19941_28_gram185_right_eq : splitChild? row19941Orientation.signs box19941_28_gram184_left 0 0 1 11 (73869947641292) true = box19941_28_gram185_right := by decide +kernel

private theorem box19941_28_gram186_run : box19941_28_gram185_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram185_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram185_left

private def box19941_28_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram185_left 0 0 3 11 (-164053118406457) false).map Grid.toRows)
private def box19941_28_gram186_left : Option (Grid 12) := box19941_28_gram186_leftRows.map Grid.ofRows
private theorem box19941_28_gram186_left_eq : splitChild? row19941Orientation.signs box19941_28_gram185_left 0 0 3 11 (-164053118406457) false = box19941_28_gram186_left := by decide +kernel

private def box19941_28_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram185_left 0 0 3 11 (-164053118406457) true).map Grid.toRows)
private def box19941_28_gram186_right : Option (Grid 12) := box19941_28_gram186_rightRows.map Grid.ofRows
private theorem box19941_28_gram186_right_eq : splitChild? row19941Orientation.signs box19941_28_gram185_left 0 0 3 11 (-164053118406457) true = box19941_28_gram186_right := by decide +kernel

private def box19941_28_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram186_left.bind (run row19941Orientation.signs 4 0xb031b1a7a1b4b731))).map Grid.toRows)
private def box19941_28_gram187_run0 : Option (Grid 12) := box19941_28_gram187_run0Rows.map Grid.ofRows
private theorem box19941_28_gram187_run0_eq : (box19941_28_gram186_left.bind (run row19941Orientation.signs 4 0xb031b1a7a1b4b731)) = box19941_28_gram187_run0 := by decide +kernel

private theorem box19941_28_gram187_run : box19941_28_gram186_left.bind (run row19941Orientation.signs 4 0xb031b1a7a1b4b731) = box19941_28_gram187_run0 :=
  box19941_28_gram187_run0_eq

def box19941_28_gram187 : Tree 12 := .close 4 0xb031b1a7a1b4b731
private theorem box19941_28_gram187_checked : box19941_28_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram186_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram187_run (by decide +kernel)

private theorem box19941_28_gram188_run : box19941_28_gram186_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram186_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram186_right

private def box19941_28_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram186_right 0 0 1 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram188_left : Option (Grid 12) := box19941_28_gram188_leftRows.map Grid.ofRows
private theorem box19941_28_gram188_left_eq : splitChild? row19941Orientation.signs box19941_28_gram186_right 0 0 1 11 (51324154950001) false = box19941_28_gram188_left := by decide +kernel

private def box19941_28_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram186_right 0 0 1 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram188_right : Option (Grid 12) := box19941_28_gram188_rightRows.map Grid.ofRows
private theorem box19941_28_gram188_right_eq : splitChild? row19941Orientation.signs box19941_28_gram186_right 0 0 1 11 (51324154950001) true = box19941_28_gram188_right := by decide +kernel

private def box19941_28_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram188_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731))).map Grid.toRows)
private def box19941_28_gram189_run0 : Option (Grid 12) := box19941_28_gram189_run0Rows.map Grid.ofRows
private theorem box19941_28_gram189_run0_eq : (box19941_28_gram188_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731)) = box19941_28_gram189_run0 := by decide +kernel

private theorem box19941_28_gram189_run : box19941_28_gram188_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731) = box19941_28_gram189_run0 :=
  box19941_28_gram189_run0_eq

private def box19941_28_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram189_run0 0 0 3 11 (-141507325715166) false).map Grid.toRows)
private def box19941_28_gram189_left : Option (Grid 12) := box19941_28_gram189_leftRows.map Grid.ofRows
private theorem box19941_28_gram189_left_eq : splitChild? row19941Orientation.signs box19941_28_gram189_run0 0 0 3 11 (-141507325715166) false = box19941_28_gram189_left := by decide +kernel

private def box19941_28_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram189_run0 0 0 3 11 (-141507325715166) true).map Grid.toRows)
private def box19941_28_gram189_right : Option (Grid 12) := box19941_28_gram189_rightRows.map Grid.ofRows
private theorem box19941_28_gram189_right_eq : splitChild? row19941Orientation.signs box19941_28_gram189_run0 0 0 3 11 (-141507325715166) true = box19941_28_gram189_right := by decide +kernel

private def box19941_28_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram189_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731))).map Grid.toRows)
private def box19941_28_gram190_run0 : Option (Grid 12) := box19941_28_gram190_run0Rows.map Grid.ofRows
private theorem box19941_28_gram190_run0_eq : (box19941_28_gram189_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731)) = box19941_28_gram190_run0 := by decide +kernel

private theorem box19941_28_gram190_run : box19941_28_gram189_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731) = box19941_28_gram190_run0 :=
  box19941_28_gram190_run0_eq

def box19941_28_gram190 : Tree 12 := .close 6 0x72517541723174ba71bab731
private theorem box19941_28_gram190_checked : box19941_28_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram189_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram190_run (by decide +kernel)

private theorem box19941_28_gram191_run : box19941_28_gram189_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram189_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram189_right

private def box19941_28_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram189_right 0 0 4 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram191_left : Option (Grid 12) := box19941_28_gram191_leftRows.map Grid.ofRows
private theorem box19941_28_gram191_left_eq : splitChild? row19941Orientation.signs box19941_28_gram189_right 0 0 4 11 (141507325715165) false = box19941_28_gram191_left := by decide +kernel

private def box19941_28_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram189_right 0 0 4 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram191_right : Option (Grid 12) := box19941_28_gram191_rightRows.map Grid.ofRows
private theorem box19941_28_gram191_right_eq : splitChild? row19941Orientation.signs box19941_28_gram189_right 0 0 4 11 (141507325715165) true = box19941_28_gram191_right := by decide +kernel

private def box19941_28_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram191_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741))).map Grid.toRows)
private def box19941_28_gram192_run0 : Option (Grid 12) := box19941_28_gram192_run0Rows.map Grid.ofRows
private theorem box19941_28_gram192_run0_eq : (box19941_28_gram191_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741)) = box19941_28_gram192_run0 := by decide +kernel

private theorem box19941_28_gram192_run : box19941_28_gram191_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741) = box19941_28_gram192_run0 :=
  box19941_28_gram192_run0_eq

def box19941_28_gram192 : Tree 12 := .close 3 0xb1a7a1b4b741
private theorem box19941_28_gram192_checked : box19941_28_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram192_run (by decide +kernel)

private def box19941_28_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram191_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_28_gram193_run0 : Option (Grid 12) := box19941_28_gram193_run0Rows.map Grid.ofRows
private theorem box19941_28_gram193_run0_eq : (box19941_28_gram191_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_28_gram193_run0 := by decide +kernel

private theorem box19941_28_gram193_run : box19941_28_gram191_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_28_gram193_run0 :=
  box19941_28_gram193_run0_eq

def box19941_28_gram193 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_28_gram193_checked : box19941_28_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram193_run (by decide +kernel)

def box19941_28_gram191 : Tree 12 := .split 0 0x0 4 11 (141507325715165) box19941_28_gram192 box19941_28_gram193
private theorem box19941_28_gram191_checked : box19941_28_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram189_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram191_run box19941_28_gram191_left_eq box19941_28_gram191_right_eq box19941_28_gram192_checked box19941_28_gram193_checked

def box19941_28_gram189 : Tree 12 := .split 4 0x74baa1b454b1b731 3 11 (-141507325715166) box19941_28_gram190 box19941_28_gram191
private theorem box19941_28_gram189_checked : box19941_28_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram188_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram189_run box19941_28_gram189_left_eq box19941_28_gram189_right_eq box19941_28_gram190_checked box19941_28_gram191_checked

private def box19941_28_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram188_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_28_gram194_run0 : Option (Grid 12) := box19941_28_gram194_run0Rows.map Grid.ofRows
private theorem box19941_28_gram194_run0_eq : (box19941_28_gram188_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_28_gram194_run0 := by decide +kernel

private theorem box19941_28_gram194_run : box19941_28_gram188_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_28_gram194_run0 :=
  box19941_28_gram194_run0_eq

def box19941_28_gram194 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_28_gram194_checked : box19941_28_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram194_run (by decide +kernel)

def box19941_28_gram188 : Tree 12 := .split 0 0x0 1 11 (51324154950001) box19941_28_gram189 box19941_28_gram194
private theorem box19941_28_gram188_checked : box19941_28_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram188_run box19941_28_gram188_left_eq box19941_28_gram188_right_eq box19941_28_gram189_checked box19941_28_gram194_checked

def box19941_28_gram186 : Tree 12 := .split 0 0x0 3 11 (-164053118406457) box19941_28_gram187 box19941_28_gram188
private theorem box19941_28_gram186_checked : box19941_28_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram185_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram186_run box19941_28_gram186_left_eq box19941_28_gram186_right_eq box19941_28_gram187_checked box19941_28_gram188_checked

private def box19941_28_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram185_right.bind (run row19941Orientation.signs 13 0x84b964a797b4b9746571b741754174bab74174ba54b143b1b731))).map Grid.toRows)
private def box19941_28_gram195_run0 : Option (Grid 12) := box19941_28_gram195_run0Rows.map Grid.ofRows
private theorem box19941_28_gram195_run0_eq : (box19941_28_gram185_right.bind (run row19941Orientation.signs 13 0x84b964a797b4b9746571b741754174bab74174ba54b143b1b731)) = box19941_28_gram195_run0 := by decide +kernel

private theorem box19941_28_gram195_run : box19941_28_gram185_right.bind (run row19941Orientation.signs 13 0x84b964a797b4b9746571b741754174bab74174ba54b143b1b731) = box19941_28_gram195_run0 :=
  box19941_28_gram195_run0_eq

private def box19941_28_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram195_run0 0 0 3 11 (-156511604205713) false).map Grid.toRows)
private def box19941_28_gram195_left : Option (Grid 12) := box19941_28_gram195_leftRows.map Grid.ofRows
private theorem box19941_28_gram195_left_eq : splitChild? row19941Orientation.signs box19941_28_gram195_run0 0 0 3 11 (-156511604205713) false = box19941_28_gram195_left := by decide +kernel

private def box19941_28_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram195_run0 0 0 3 11 (-156511604205713) true).map Grid.toRows)
private def box19941_28_gram195_right : Option (Grid 12) := box19941_28_gram195_rightRows.map Grid.ofRows
private theorem box19941_28_gram195_right_eq : splitChild? row19941Orientation.signs box19941_28_gram195_run0 0 0 3 11 (-156511604205713) true = box19941_28_gram195_right := by decide +kernel

private def box19941_28_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram195_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram196_run0 : Option (Grid 12) := box19941_28_gram196_run0Rows.map Grid.ofRows
private theorem box19941_28_gram196_run0_eq : (box19941_28_gram195_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram196_run0 := by decide +kernel

private theorem box19941_28_gram196_run : box19941_28_gram195_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram196_run0 :=
  box19941_28_gram196_run0_eq

def box19941_28_gram196 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram196_checked : box19941_28_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram195_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram196_run (by decide +kernel)

private def box19941_28_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram195_right.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b6918691439164818741904184b993b886a797b46194b974a6749174b78380736152653270818471874164b963b89184b6748174a8b38471874064b9a3b7b67487b381b3b031))).map Grid.toRows)
private def box19941_28_gram197_run0 : Option (Grid 12) := box19941_28_gram197_run0Rows.map Grid.ofRows
private theorem box19941_28_gram197_run0_eq : (box19941_28_gram195_right.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b6918691439164818741904184b993b886a797b46194b974a6749174b78380736152653270818471874164b963b89184b6748174a8b38471874064b9a3b7b67487b381b3b031)) = box19941_28_gram197_run0 := by decide +kernel

private def box19941_28_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram197_run0.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b69186914391))).map Grid.toRows)
private def box19941_28_gram197_run32 : Option (Grid 12) := box19941_28_gram197_run32Rows.map Grid.ofRows
private theorem box19941_28_gram197_run32_eq : (box19941_28_gram197_run0.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b69186914391)) = box19941_28_gram197_run32 := by decide +kernel

private def box19941_28_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram197_run32.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a674))).map Grid.toRows)
private def box19941_28_gram197_run64 : Option (Grid 12) := box19941_28_gram197_run64Rows.map Grid.ofRows
private theorem box19941_28_gram197_run64_eq : (box19941_28_gram197_run32.bind (run row19941Orientation.signs 32 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a674)) = box19941_28_gram197_run64 := by decide +kernel

private def box19941_28_gram197_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram197_run64.bind (run row19941Orientation.signs 28 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310))).map Grid.toRows)
private def box19941_28_gram197_run96 : Option (Grid 12) := box19941_28_gram197_run96Rows.map Grid.ofRows
private theorem box19941_28_gram197_run96_eq : (box19941_28_gram197_run64.bind (run row19941Orientation.signs 28 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310)) = box19941_28_gram197_run96 := by decide +kernel

private theorem box19941_28_gram197_run : box19941_28_gram195_right.bind (run row19941Orientation.signs 124 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b6918691439164818741904184b993b886a797b46194b974a6749174b78380736152653270818471874164b963b89184b6748174a8b38471874064b9a3b7b67487b381b3b031) = box19941_28_gram197_run96 :=
  run_from_eq row19941Orientation.signs 32 92 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b6918691439164818741904184b993b886a797b46194b974a6749174b78380736152653270818471874164b963b89184b6748174a8b38471874064b9a3b7b67487b381b3b031 box19941_28_gram197_run0_eq (run_from_eq row19941Orientation.signs 32 60 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b69186914391 box19941_28_gram197_run32_eq (run_from_eq row19941Orientation.signs 32 28 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a674 box19941_28_gram197_run64_eq (box19941_28_gram197_run96_eq)))

def box19941_28_gram197 : Tree 12 := .close 124 0x9721719091809740723071302130321021968194709491749074906261526052653263916081926172614031502184b09740213061209310321061b960b9b6a72196b974917481749074b783807390626152653286914391b09160819271976172618741403184b061b993b863b8b6a772967094b974a67491748174b783b073807390626152653292b1b69186914391708160818741403184b964b961b993b863b8b6a7b26597b4b974a67491748174b783b6918691439164818741904184b993b886a797b46194b974a6749174b78380736152653270818471874164b963b89184b6748174a8b38471874064b9a3b7b67487b381b3b031
private theorem box19941_28_gram197_checked : box19941_28_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram195_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram197_run (by decide +kernel)

def box19941_28_gram195 : Tree 12 := .split 13 0x84b964a797b4b9746571b741754174bab74174ba54b143b1b731 3 11 (-156511604205713) box19941_28_gram196 box19941_28_gram197
private theorem box19941_28_gram195_checked : box19941_28_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram195_run box19941_28_gram195_left_eq box19941_28_gram195_right_eq box19941_28_gram196_checked box19941_28_gram197_checked

def box19941_28_gram185 : Tree 12 := .split 0 0x0 1 11 (73869947641292) box19941_28_gram186 box19941_28_gram195
private theorem box19941_28_gram185_checked : box19941_28_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram185_run box19941_28_gram185_left_eq box19941_28_gram185_right_eq box19941_28_gram186_checked box19941_28_gram195_checked

private def box19941_28_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram184_right.bind (run row19941Orientation.signs 15 0x879484b9b98484b9b98484b9b98474ba84b9b984b73184b993b4b9a4b1a4))).map Grid.toRows)
private def box19941_28_gram198_run0 : Option (Grid 12) := box19941_28_gram198_run0Rows.map Grid.ofRows
private theorem box19941_28_gram198_run0_eq : (box19941_28_gram184_right.bind (run row19941Orientation.signs 15 0x879484b9b98484b9b98484b9b98474ba84b9b984b73184b993b4b9a4b1a4)) = box19941_28_gram198_run0 := by decide +kernel

private theorem box19941_28_gram198_run : box19941_28_gram184_right.bind (run row19941Orientation.signs 15 0x879484b9b98484b9b98484b9b98474ba84b9b984b73184b993b4b9a4b1a4) = box19941_28_gram198_run0 :=
  box19941_28_gram198_run0_eq

private def box19941_28_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram198_run0 0 0 1 11 (76507231516296) false).map Grid.toRows)
private def box19941_28_gram198_left : Option (Grid 12) := box19941_28_gram198_leftRows.map Grid.ofRows
private theorem box19941_28_gram198_left_eq : splitChild? row19941Orientation.signs box19941_28_gram198_run0 0 0 1 11 (76507231516296) false = box19941_28_gram198_left := by decide +kernel

private def box19941_28_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram198_run0 0 0 1 11 (76507231516296) true).map Grid.toRows)
private def box19941_28_gram198_right : Option (Grid 12) := box19941_28_gram198_rightRows.map Grid.ofRows
private theorem box19941_28_gram198_right_eq : splitChild? row19941Orientation.signs box19941_28_gram198_run0 0 0 1 11 (76507231516296) true = box19941_28_gram198_right := by decide +kernel

private def box19941_28_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram198_left.bind (run row19941Orientation.signs 16 0x9073974174ba74b9b7a4b7839741874074ba84b974b991b4b984b3847084b731))).map Grid.toRows)
private def box19941_28_gram199_run0 : Option (Grid 12) := box19941_28_gram199_run0Rows.map Grid.ofRows
private theorem box19941_28_gram199_run0_eq : (box19941_28_gram198_left.bind (run row19941Orientation.signs 16 0x9073974174ba74b9b7a4b7839741874074ba84b974b991b4b984b3847084b731)) = box19941_28_gram199_run0 := by decide +kernel

private theorem box19941_28_gram199_run : box19941_28_gram198_left.bind (run row19941Orientation.signs 16 0x9073974174ba74b9b7a4b7839741874074ba84b974b991b4b984b3847084b731) = box19941_28_gram199_run0 :=
  box19941_28_gram199_run0_eq

def box19941_28_gram199 : Tree 12 := .close 16 0x9073974174ba74b9b7a4b7839741874074ba84b974b991b4b984b3847084b731
private theorem box19941_28_gram199_checked : box19941_28_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram198_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram199_run (by decide +kernel)

private def box19941_28_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram198_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731))).map Grid.toRows)
private def box19941_28_gram200_run0 : Option (Grid 12) := box19941_28_gram200_run0Rows.map Grid.ofRows
private theorem box19941_28_gram200_run0_eq : (box19941_28_gram198_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731)) = box19941_28_gram200_run0 := by decide +kernel

private theorem box19941_28_gram200_run : box19941_28_gram198_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731) = box19941_28_gram200_run0 :=
  box19941_28_gram200_run0_eq

def box19941_28_gram200 : Tree 12 := .close 3 0x74ba74b9b731
private theorem box19941_28_gram200_checked : box19941_28_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram198_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram200_run (by decide +kernel)

def box19941_28_gram198 : Tree 12 := .split 15 0x879484b9b98484b9b98484b9b98474ba84b9b984b73184b993b4b9a4b1a4 1 11 (76507231516296) box19941_28_gram199 box19941_28_gram200
private theorem box19941_28_gram198_checked : box19941_28_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram198_run box19941_28_gram198_left_eq box19941_28_gram198_right_eq box19941_28_gram199_checked box19941_28_gram200_checked

def box19941_28_gram184 : Tree 12 := .split 0 0x0 4 11 (164053118406456) box19941_28_gram185 box19941_28_gram198
theorem box19941_28_gram184_checked : box19941_28_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram184_run box19941_28_gram184_left_eq box19941_28_gram184_right_eq box19941_28_gram185_checked box19941_28_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
