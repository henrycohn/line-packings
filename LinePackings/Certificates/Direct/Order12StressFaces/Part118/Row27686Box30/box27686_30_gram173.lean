module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_30_gram173_run0 : Option (Grid 12) := box27686_30_gram173_run0Rows.map Grid.ofRows
private theorem box27686_30_gram173_run0_eq : (box27686_30_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_30_gram173_run0 := by decide +kernel

private theorem box27686_30_gram173_run : box27686_30_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_30_gram173_run0 :=
  box27686_30_gram173_run0_eq

private def box27686_30_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram173_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram173_left : Option (Grid 12) := box27686_30_gram173_leftRows.map Grid.ofRows
private theorem box27686_30_gram173_left_eq : splitChild? row27686Orientation.signs box27686_30_gram173_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram173_left := by decide +kernel

private def box27686_30_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram173_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram173_right : Option (Grid 12) := box27686_30_gram173_rightRows.map Grid.ofRows
private theorem box27686_30_gram173_right_eq : splitChild? row27686Orientation.signs box27686_30_gram173_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram173_right := by decide +kernel

private def box27686_30_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741))).map Grid.toRows)
private def box27686_30_gram174_run0 : Option (Grid 12) := box27686_30_gram174_run0Rows.map Grid.ofRows
private theorem box27686_30_gram174_run0_eq : (box27686_30_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741)) = box27686_30_gram174_run0 := by decide +kernel

private theorem box27686_30_gram174_run : box27686_30_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741) = box27686_30_gram174_run0 :=
  box27686_30_gram174_run0_eq

private def box27686_30_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram174_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram174_left : Option (Grid 12) := box27686_30_gram174_leftRows.map Grid.ofRows
private theorem box27686_30_gram174_left_eq : splitChild? row27686Orientation.signs box27686_30_gram174_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram174_left := by decide +kernel

private def box27686_30_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram174_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram174_right : Option (Grid 12) := box27686_30_gram174_rightRows.map Grid.ofRows
private theorem box27686_30_gram174_right_eq : splitChild? row27686Orientation.signs box27686_30_gram174_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram174_right := by decide +kernel

private def box27686_30_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram174_left.bind (run row27686Orientation.signs 8 0x97409073a04140319740507343717031))).map Grid.toRows)
private def box27686_30_gram175_run0 : Option (Grid 12) := box27686_30_gram175_run0Rows.map Grid.ofRows
private theorem box27686_30_gram175_run0_eq : (box27686_30_gram174_left.bind (run row27686Orientation.signs 8 0x97409073a04140319740507343717031)) = box27686_30_gram175_run0 := by decide +kernel

private theorem box27686_30_gram175_run : box27686_30_gram174_left.bind (run row27686Orientation.signs 8 0x97409073a04140319740507343717031) = box27686_30_gram175_run0 :=
  box27686_30_gram175_run0_eq

private def box27686_30_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram175_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram175_left : Option (Grid 12) := box27686_30_gram175_leftRows.map Grid.ofRows
private theorem box27686_30_gram175_left_eq : splitChild? row27686Orientation.signs box27686_30_gram175_run0 0 0 1 10 (130922616308685) false = box27686_30_gram175_left := by decide +kernel

private def box27686_30_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram175_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram175_right : Option (Grid 12) := box27686_30_gram175_rightRows.map Grid.ofRows
private theorem box27686_30_gram175_right_eq : splitChild? row27686Orientation.signs box27686_30_gram175_run0 0 0 1 10 (130922616308685) true = box27686_30_gram175_right := by decide +kernel

private def box27686_30_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram175_left.bind (run row27686Orientation.signs 21 0xa09790a4a094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram176_run0 : Option (Grid 12) := box27686_30_gram176_run0Rows.map Grid.ofRows
private theorem box27686_30_gram176_run0_eq : (box27686_30_gram175_left.bind (run row27686Orientation.signs 21 0xa09790a4a094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341)) = box27686_30_gram176_run0 := by decide +kernel

private theorem box27686_30_gram176_run : box27686_30_gram175_left.bind (run row27686Orientation.signs 21 0xa09790a4a094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341) = box27686_30_gram176_run0 :=
  box27686_30_gram176_run0_eq

def box27686_30_gram176 : Tree 12 := .close 21 0xa09790a4a094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341
private theorem box27686_30_gram176_checked : box27686_30_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram176_run (by decide +kernel)

private def box27686_30_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram175_right.bind (run row27686Orientation.signs 16 0x8793987087938073987087a380a38793a341a041987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_30_gram177_run0 : Option (Grid 12) := box27686_30_gram177_run0Rows.map Grid.ofRows
private theorem box27686_30_gram177_run0_eq : (box27686_30_gram175_right.bind (run row27686Orientation.signs 16 0x8793987087938073987087a380a38793a341a041987087a380a3a471a341a041)) = box27686_30_gram177_run0 := by decide +kernel

private theorem box27686_30_gram177_run : box27686_30_gram175_right.bind (run row27686Orientation.signs 16 0x8793987087938073987087a380a38793a341a041987087a380a3a471a341a041) = box27686_30_gram177_run0 :=
  box27686_30_gram177_run0_eq

private def box27686_30_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram177_run0 0 0 1 7 (-149411833167807) false).map Grid.toRows)
private def box27686_30_gram177_left : Option (Grid 12) := box27686_30_gram177_leftRows.map Grid.ofRows
private theorem box27686_30_gram177_left_eq : splitChild? row27686Orientation.signs box27686_30_gram177_run0 0 0 1 7 (-149411833167807) false = box27686_30_gram177_left := by decide +kernel

private def box27686_30_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram177_run0 0 0 1 7 (-149411833167807) true).map Grid.toRows)
private def box27686_30_gram177_right : Option (Grid 12) := box27686_30_gram177_rightRows.map Grid.ofRows
private theorem box27686_30_gram177_right_eq : splitChild? row27686Orientation.signs box27686_30_gram177_run0 0 0 1 7 (-149411833167807) true = box27686_30_gram177_right := by decide +kernel

private def box27686_30_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram177_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031))).map Grid.toRows)
private def box27686_30_gram178_run0 : Option (Grid 12) := box27686_30_gram178_run0Rows.map Grid.ofRows
private theorem box27686_30_gram178_run0_eq : (box27686_30_gram177_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031)) = box27686_30_gram178_run0 := by decide +kernel

private theorem box27686_30_gram178_run : box27686_30_gram177_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031) = box27686_30_gram178_run0 :=
  box27686_30_gram178_run0_eq

def box27686_30_gram178 : Tree 12 := .close 5 0x73a887939740a3717031
private theorem box27686_30_gram178_checked : box27686_30_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram178_run (by decide +kernel)

private def box27686_30_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram177_right.bind (run row27686Orientation.signs 7 0x73a88793a371974073a8a3717031))).map Grid.toRows)
private def box27686_30_gram179_run0 : Option (Grid 12) := box27686_30_gram179_run0Rows.map Grid.ofRows
private theorem box27686_30_gram179_run0_eq : (box27686_30_gram177_right.bind (run row27686Orientation.signs 7 0x73a88793a371974073a8a3717031)) = box27686_30_gram179_run0 := by decide +kernel

private theorem box27686_30_gram179_run : box27686_30_gram177_right.bind (run row27686Orientation.signs 7 0x73a88793a371974073a8a3717031) = box27686_30_gram179_run0 :=
  box27686_30_gram179_run0_eq

def box27686_30_gram179 : Tree 12 := .close 7 0x73a88793a371974073a8a3717031
private theorem box27686_30_gram179_checked : box27686_30_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram179_run (by decide +kernel)

def box27686_30_gram177 : Tree 12 := .split 16 0x8793987087938073987087a380a38793a341a041987087a380a3a471a341a041 1 7 (-149411833167807) box27686_30_gram178 box27686_30_gram179
private theorem box27686_30_gram177_checked : box27686_30_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram177_run box27686_30_gram177_left_eq box27686_30_gram177_right_eq box27686_30_gram178_checked box27686_30_gram179_checked

def box27686_30_gram175 : Tree 12 := .split 8 0x97409073a04140319740507343717031 1 10 (130922616308685) box27686_30_gram176 box27686_30_gram177
private theorem box27686_30_gram175_checked : box27686_30_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram175_run box27686_30_gram175_left_eq box27686_30_gram175_right_eq box27686_30_gram176_checked box27686_30_gram177_checked

private def box27686_30_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031))).map Grid.toRows)
private def box27686_30_gram180_run0 : Option (Grid 12) := box27686_30_gram180_run0Rows.map Grid.ofRows
private theorem box27686_30_gram180_run0_eq : (box27686_30_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031)) = box27686_30_gram180_run0 := by decide +kernel

private theorem box27686_30_gram180_run : box27686_30_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031) = box27686_30_gram180_run0 :=
  box27686_30_gram180_run0_eq

private def box27686_30_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram180_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram180_left : Option (Grid 12) := box27686_30_gram180_leftRows.map Grid.ofRows
private theorem box27686_30_gram180_left_eq : splitChild? row27686Orientation.signs box27686_30_gram180_run0 0 0 1 10 (130922616308685) false = box27686_30_gram180_left := by decide +kernel

private def box27686_30_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram180_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram180_right : Option (Grid 12) := box27686_30_gram180_rightRows.map Grid.ofRows
private theorem box27686_30_gram180_right_eq : splitChild? row27686Orientation.signs box27686_30_gram180_run0 0 0 1 10 (130922616308685) true = box27686_30_gram180_right := by decide +kernel

private def box27686_30_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram180_left.bind (run row27686Orientation.signs 18 0x73a88793a341a4909870a94087a38793a9838073a341a041987087a38073a471a051a341))).map Grid.toRows)
private def box27686_30_gram181_run0 : Option (Grid 12) := box27686_30_gram181_run0Rows.map Grid.ofRows
private theorem box27686_30_gram181_run0_eq : (box27686_30_gram180_left.bind (run row27686Orientation.signs 18 0x73a88793a341a4909870a94087a38793a9838073a341a041987087a38073a471a051a341)) = box27686_30_gram181_run0 := by decide +kernel

private theorem box27686_30_gram181_run : box27686_30_gram180_left.bind (run row27686Orientation.signs 18 0x73a88793a341a4909870a94087a38793a9838073a341a041987087a38073a471a051a341) = box27686_30_gram181_run0 :=
  box27686_30_gram181_run0_eq

def box27686_30_gram181 : Tree 12 := .close 18 0x73a88793a341a4909870a94087a38793a9838073a341a041987087a38073a471a051a341
private theorem box27686_30_gram181_checked : box27686_30_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram181_run (by decide +kernel)

private def box27686_30_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram180_right.bind (run row27686Orientation.signs 5 0x9870807387a3a051a341))).map Grid.toRows)
private def box27686_30_gram182_run0 : Option (Grid 12) := box27686_30_gram182_run0Rows.map Grid.ofRows
private theorem box27686_30_gram182_run0_eq : (box27686_30_gram180_right.bind (run row27686Orientation.signs 5 0x9870807387a3a051a341)) = box27686_30_gram182_run0 := by decide +kernel

private theorem box27686_30_gram182_run : box27686_30_gram180_right.bind (run row27686Orientation.signs 5 0x9870807387a3a051a341) = box27686_30_gram182_run0 :=
  box27686_30_gram182_run0_eq

private def box27686_30_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram182_run0 0 0 1 7 (-149411833167807) false).map Grid.toRows)
private def box27686_30_gram182_left : Option (Grid 12) := box27686_30_gram182_leftRows.map Grid.ofRows
private theorem box27686_30_gram182_left_eq : splitChild? row27686Orientation.signs box27686_30_gram182_run0 0 0 1 7 (-149411833167807) false = box27686_30_gram182_left := by decide +kernel

private def box27686_30_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram182_run0 0 0 1 7 (-149411833167807) true).map Grid.toRows)
private def box27686_30_gram182_right : Option (Grid 12) := box27686_30_gram182_rightRows.map Grid.ofRows
private theorem box27686_30_gram182_right_eq : splitChild? row27686Orientation.signs box27686_30_gram182_run0 0 0 1 7 (-149411833167807) true = box27686_30_gram182_right := by decide +kernel

private def box27686_30_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram182_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371))).map Grid.toRows)
private def box27686_30_gram183_run0 : Option (Grid 12) := box27686_30_gram183_run0Rows.map Grid.ofRows
private theorem box27686_30_gram183_run0_eq : (box27686_30_gram182_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371)) = box27686_30_gram183_run0 := by decide +kernel

private theorem box27686_30_gram183_run : box27686_30_gram182_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371) = box27686_30_gram183_run0 :=
  box27686_30_gram183_run0_eq

def box27686_30_gram183 : Tree 12 := .close 6 0xa094a983a341a041a4714371
private theorem box27686_30_gram183_checked : box27686_30_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram183_run (by decide +kernel)

private def box27686_30_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram182_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371))).map Grid.toRows)
private def box27686_30_gram184_run0 : Option (Grid 12) := box27686_30_gram184_run0Rows.map Grid.ofRows
private theorem box27686_30_gram184_run0_eq : (box27686_30_gram182_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371)) = box27686_30_gram184_run0 := by decide +kernel

private theorem box27686_30_gram184_run : box27686_30_gram182_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371) = box27686_30_gram184_run0 :=
  box27686_30_gram184_run0_eq

def box27686_30_gram184 : Tree 12 := .close 7 0xa094a983a341a0414031a4714371
private theorem box27686_30_gram184_checked : box27686_30_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram184_run (by decide +kernel)

def box27686_30_gram182 : Tree 12 := .split 5 0x9870807387a3a051a341 1 7 (-149411833167807) box27686_30_gram183 box27686_30_gram184
private theorem box27686_30_gram182_checked : box27686_30_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram182_run box27686_30_gram182_left_eq box27686_30_gram182_right_eq box27686_30_gram183_checked box27686_30_gram184_checked

def box27686_30_gram180 : Tree 12 := .split 8 0x8793987090738073974087a350737031 1 10 (130922616308685) box27686_30_gram181 box27686_30_gram182
private theorem box27686_30_gram180_checked : box27686_30_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram180_run box27686_30_gram180_left_eq box27686_30_gram180_right_eq box27686_30_gram181_checked box27686_30_gram182_checked

def box27686_30_gram174 : Tree 12 := .split 5 0xa3414031a47143719741 3 7 (-13386241291612) box27686_30_gram175 box27686_30_gram180
private theorem box27686_30_gram174_checked : box27686_30_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram173_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram174_run box27686_30_gram174_left_eq box27686_30_gram174_right_eq box27686_30_gram175_checked box27686_30_gram180_checked

private def box27686_30_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram173_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371))).map Grid.toRows)
private def box27686_30_gram185_run0 : Option (Grid 12) := box27686_30_gram185_run0Rows.map Grid.ofRows
private theorem box27686_30_gram185_run0_eq : (box27686_30_gram173_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371)) = box27686_30_gram185_run0 := by decide +kernel

private theorem box27686_30_gram185_run : box27686_30_gram173_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371) = box27686_30_gram185_run0 :=
  box27686_30_gram185_run0_eq

private def box27686_30_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram185_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram185_left : Option (Grid 12) := box27686_30_gram185_leftRows.map Grid.ofRows
private theorem box27686_30_gram185_left_eq : splitChild? row27686Orientation.signs box27686_30_gram185_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram185_left := by decide +kernel

private def box27686_30_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram185_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram185_right : Option (Grid 12) := box27686_30_gram185_rightRows.map Grid.ofRows
private theorem box27686_30_gram185_right_eq : splitChild? row27686Orientation.signs box27686_30_gram185_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram185_right := by decide +kernel

private def box27686_30_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram185_left.bind (run row27686Orientation.signs 8 0x97409173907340319740507343717031))).map Grid.toRows)
private def box27686_30_gram186_run0 : Option (Grid 12) := box27686_30_gram186_run0Rows.map Grid.ofRows
private theorem box27686_30_gram186_run0_eq : (box27686_30_gram185_left.bind (run row27686Orientation.signs 8 0x97409173907340319740507343717031)) = box27686_30_gram186_run0 := by decide +kernel

private theorem box27686_30_gram186_run : box27686_30_gram185_left.bind (run row27686Orientation.signs 8 0x97409173907340319740507343717031) = box27686_30_gram186_run0 :=
  box27686_30_gram186_run0_eq

private def box27686_30_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram186_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram186_left : Option (Grid 12) := box27686_30_gram186_leftRows.map Grid.ofRows
private theorem box27686_30_gram186_left_eq : splitChild? row27686Orientation.signs box27686_30_gram186_run0 0 0 1 10 (130922616308685) false = box27686_30_gram186_left := by decide +kernel

private def box27686_30_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram186_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram186_right : Option (Grid 12) := box27686_30_gram186_rightRows.map Grid.ofRows
private theorem box27686_30_gram186_right_eq : splitChild? row27686Orientation.signs box27686_30_gram186_run0 0 0 1 10 (130922616308685) true = box27686_30_gram186_right := by decide +kernel

private def box27686_30_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram186_left.bind (run row27686Orientation.signs 15 0x84939840849398408493847184a78793987087a380a38091a341a041a471))).map Grid.toRows)
private def box27686_30_gram187_run0 : Option (Grid 12) := box27686_30_gram187_run0Rows.map Grid.ofRows
private theorem box27686_30_gram187_run0_eq : (box27686_30_gram186_left.bind (run row27686Orientation.signs 15 0x84939840849398408493847184a78793987087a380a38091a341a041a471)) = box27686_30_gram187_run0 := by decide +kernel

private theorem box27686_30_gram187_run : box27686_30_gram186_left.bind (run row27686Orientation.signs 15 0x84939840849398408493847184a78793987087a380a38091a341a041a471) = box27686_30_gram187_run0 :=
  box27686_30_gram187_run0_eq

private def box27686_30_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram187_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram187_left : Option (Grid 12) := box27686_30_gram187_leftRows.map Grid.ofRows
private theorem box27686_30_gram187_left_eq : splitChild? row27686Orientation.signs box27686_30_gram187_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram187_left := by decide +kernel

private def box27686_30_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram187_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram187_right : Option (Grid 12) := box27686_30_gram187_rightRows.map Grid.ofRows
private theorem box27686_30_gram187_right_eq : splitChild? row27686Orientation.signs box27686_30_gram187_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram187_right := by decide +kernel

private def box27686_30_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram187_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a073a471a37143719840))).map Grid.toRows)
private def box27686_30_gram188_run0 : Option (Grid 12) := box27686_30_gram188_run0Rows.map Grid.ofRows
private theorem box27686_30_gram188_run0_eq : (box27686_30_gram187_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a073a471a37143719840)) = box27686_30_gram188_run0 := by decide +kernel

private theorem box27686_30_gram188_run : box27686_30_gram187_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a073a471a37143719840) = box27686_30_gram188_run0 :=
  box27686_30_gram188_run0_eq

def box27686_30_gram188 : Tree 12 := .close 11 0x40a880a4a09480a38493a983a073a471a37143719840
private theorem box27686_30_gram188_checked : box27686_30_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram188_run (by decide +kernel)

private def box27686_30_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram187_right.bind (run row27686Orientation.signs 18 0xa094a08480a38493a9839873a341a0414031a490a940a09487a3a983a073a471a3714371))).map Grid.toRows)
private def box27686_30_gram189_run0 : Option (Grid 12) := box27686_30_gram189_run0Rows.map Grid.ofRows
private theorem box27686_30_gram189_run0_eq : (box27686_30_gram187_right.bind (run row27686Orientation.signs 18 0xa094a08480a38493a9839873a341a0414031a490a940a09487a3a983a073a471a3714371)) = box27686_30_gram189_run0 := by decide +kernel

private theorem box27686_30_gram189_run : box27686_30_gram187_right.bind (run row27686Orientation.signs 18 0xa094a08480a38493a9839873a341a0414031a490a940a09487a3a983a073a471a3714371) = box27686_30_gram189_run0 :=
  box27686_30_gram189_run0_eq

def box27686_30_gram189 : Tree 12 := .close 18 0xa094a08480a38493a9839873a341a0414031a490a940a09487a3a983a073a471a3714371
private theorem box27686_30_gram189_checked : box27686_30_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram189_run (by decide +kernel)

def box27686_30_gram187 : Tree 12 := .split 15 0x84939840849398408493847184a78793987087a380a38091a341a041a471 1 7 (-129600781605794) box27686_30_gram188 box27686_30_gram189
private theorem box27686_30_gram187_checked : box27686_30_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram187_run box27686_30_gram187_left_eq box27686_30_gram187_right_eq box27686_30_gram188_checked box27686_30_gram189_checked

private def box27686_30_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram186_right.bind (run row27686Orientation.signs 12 0x8493847184a78793987087a380a38091a341a041a471a051))).map Grid.toRows)
private def box27686_30_gram190_run0 : Option (Grid 12) := box27686_30_gram190_run0Rows.map Grid.ofRows
private theorem box27686_30_gram190_run0_eq : (box27686_30_gram186_right.bind (run row27686Orientation.signs 12 0x8493847184a78793987087a380a38091a341a041a471a051)) = box27686_30_gram190_run0 := by decide +kernel

private theorem box27686_30_gram190_run : box27686_30_gram186_right.bind (run row27686Orientation.signs 12 0x8493847184a78793987087a380a38091a341a041a471a051) = box27686_30_gram190_run0 :=
  box27686_30_gram190_run0_eq

private def box27686_30_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram190_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram190_left : Option (Grid 12) := box27686_30_gram190_leftRows.map Grid.ofRows
private theorem box27686_30_gram190_left_eq : splitChild? row27686Orientation.signs box27686_30_gram190_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram190_left := by decide +kernel

private def box27686_30_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram190_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram190_right : Option (Grid 12) := box27686_30_gram190_rightRows.map Grid.ofRows
private theorem box27686_30_gram190_right_eq : splitChild? row27686Orientation.signs box27686_30_gram190_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram190_right := by decide +kernel

private def box27686_30_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram190_left.bind (run row27686Orientation.signs 32 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b1988793b193ba83b7839073a9409740b3a9b39897a38793a9839873917390735371a341a0414031a9409840974087a38493907375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_30_gram191_run0 : Option (Grid 12) := box27686_30_gram191_run0Rows.map Grid.ofRows
private theorem box27686_30_gram191_run0_eq : (box27686_30_gram190_left.bind (run row27686Orientation.signs 32 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b1988793b193ba83b7839073a9409740b3a9b39897a38793a9839873917390735371a341a0414031a9409840974087a38493907375a1a4718471a371437170319840)) = box27686_30_gram191_run0 := by decide +kernel

private def box27686_30_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram191_run0.bind (run row27686Orientation.signs 23 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b198))).map Grid.toRows)
private def box27686_30_gram191_run32 : Option (Grid 12) := box27686_30_gram191_run32Rows.map Grid.ofRows
private theorem box27686_30_gram191_run32_eq : (box27686_30_gram191_run0.bind (run row27686Orientation.signs 23 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b198)) = box27686_30_gram191_run32 := by decide +kernel

private theorem box27686_30_gram191_run : box27686_30_gram190_left.bind (run row27686Orientation.signs 55 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b1988793b193ba83b7839073a9409740b3a9b39897a38793a9839873917390735371a341a0414031a9409840974087a38493907375a1a4718471a371437170319840) = box27686_30_gram191_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b1988793b193ba83b7839073a9409740b3a9b39897a38793a9839873917390735371a341a0414031a9409840974087a38493907375a1a4718471a371437170319840 box27686_30_gram191_run0_eq (box27686_30_gram191_run32_eq)

def box27686_30_gram191 : Tree 12 := .close 55 0xb397b37597a3b793b753b3a9a9b8b7a8b375ba93b793b573b3a9a9b8b7a8b375b783b573ba81a940b3a9b7a8b1988793b193ba83b7839073a9409740b3a9b39897a38793a9839873917390735371a341a0414031a9409840974087a38493907375a1a4718471a371437170319840
private theorem box27686_30_gram191_checked : box27686_30_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram191_run (by decide +kernel)

private def box27686_30_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram190_right.bind (run row27686Orientation.signs 20 0xa9409740b39887939873a041403198409740914084a787a38793849375a1a471a371437170319840))).map Grid.toRows)
private def box27686_30_gram192_run0 : Option (Grid 12) := box27686_30_gram192_run0Rows.map Grid.ofRows
private theorem box27686_30_gram192_run0_eq : (box27686_30_gram190_right.bind (run row27686Orientation.signs 20 0xa9409740b39887939873a041403198409740914084a787a38793849375a1a471a371437170319840)) = box27686_30_gram192_run0 := by decide +kernel

private theorem box27686_30_gram192_run : box27686_30_gram190_right.bind (run row27686Orientation.signs 20 0xa9409740b39887939873a041403198409740914084a787a38793849375a1a471a371437170319840) = box27686_30_gram192_run0 :=
  box27686_30_gram192_run0_eq

private def box27686_30_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram192_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram192_left : Option (Grid 12) := box27686_30_gram192_leftRows.map Grid.ofRows
private theorem box27686_30_gram192_left_eq : splitChild? row27686Orientation.signs box27686_30_gram192_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram192_left := by decide +kernel

private def box27686_30_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram192_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram192_right : Option (Grid 12) := box27686_30_gram192_rightRows.map Grid.ofRows
private theorem box27686_30_gram192_right_eq : splitChild? row27686Orientation.signs box27686_30_gram192_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram192_right := by decide +kernel

private def box27686_30_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram192_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b7939873b573b17391739740b7a8b375b783b573ba81b781b3a9b398b198b79497a387a38793b193a983987391738173a37153717031))).map Grid.toRows)
private def box27686_30_gram193_run0 : Option (Grid 12) := box27686_30_gram193_run0Rows.map Grid.ofRows
private theorem box27686_30_gram193_run0_eq : (box27686_30_gram192_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b7939873b573b17391739740b7a8b375b783b573ba81b781b3a9b398b198b79497a387a38793b193a983987391738173a37153717031)) = box27686_30_gram193_run0 := by decide +kernel

private def box27686_30_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram193_run0.bind (run row27686Orientation.signs 4 0xb753b791b3a9a9b8))).map Grid.toRows)
private def box27686_30_gram193_run32 : Option (Grid 12) := box27686_30_gram193_run32Rows.map Grid.ofRows
private theorem box27686_30_gram193_run32_eq : (box27686_30_gram193_run0.bind (run row27686Orientation.signs 4 0xb753b791b3a9a9b8)) = box27686_30_gram193_run32 := by decide +kernel

private theorem box27686_30_gram193_run : box27686_30_gram192_left.bind (run row27686Orientation.signs 36 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b7939873b573b17391739740b7a8b375b783b573ba81b781b3a9b398b198b79497a387a38793b193a983987391738173a37153717031) = box27686_30_gram193_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b7939873b573b17391739740b7a8b375b783b573ba81b781b3a9b398b198b79497a387a38793b193a983987391738173a37153717031 box27686_30_gram193_run0_eq (box27686_30_gram193_run32_eq)

def box27686_30_gram193 : Tree 12 := .close 36 0xb753b791b3a9a9b8a3b8ba98b1a5b375ba93b7939873b573b17391739740b7a8b375b783b573ba81b781b3a9b398b198b79497a387a38793b193a983987391738173a37153717031
private theorem box27686_30_gram193_checked : box27686_30_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram192_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram193_run (by decide +kernel)

private def box27686_30_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram192_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8a3b8b7a8b3a8ba98b375ba93b793b573ba81a940b3a9b198b375b7839873b573917381739073b781a9409740b3a9b79497a387a38793b193a983a073a37153717031))).map Grid.toRows)
private def box27686_30_gram194_run0 : Option (Grid 12) := box27686_30_gram194_run0Rows.map Grid.ofRows
private theorem box27686_30_gram194_run0_eq : (box27686_30_gram192_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8a3b8b7a8b3a8ba98b375ba93b793b573ba81a940b3a9b198b375b7839873b573917381739073b781a9409740b3a9b79497a387a38793b193a983a073a37153717031)) = box27686_30_gram194_run0 := by decide +kernel

private def box27686_30_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram194_run0.bind (run row27686Orientation.signs 5 0xb793b753b3a9a9b8a3b8))).map Grid.toRows)
private def box27686_30_gram194_run32 : Option (Grid 12) := box27686_30_gram194_run32Rows.map Grid.ofRows
private theorem box27686_30_gram194_run32_eq : (box27686_30_gram194_run0.bind (run row27686Orientation.signs 5 0xb793b753b3a9a9b8a3b8)) = box27686_30_gram194_run32 := by decide +kernel

private theorem box27686_30_gram194_run : box27686_30_gram192_right.bind (run row27686Orientation.signs 37 0xb793b753b3a9a9b8a3b8b7a8b3a8ba98b375ba93b793b573ba81a940b3a9b198b375b7839873b573917381739073b781a9409740b3a9b79497a387a38793b193a983a073a37153717031) = box27686_30_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb793b753b3a9a9b8a3b8b7a8b3a8ba98b375ba93b793b573ba81a940b3a9b198b375b7839873b573917381739073b781a9409740b3a9b79497a387a38793b193a983a073a37153717031 box27686_30_gram194_run0_eq (box27686_30_gram194_run32_eq)

def box27686_30_gram194 : Tree 12 := .close 37 0xb793b753b3a9a9b8a3b8b7a8b3a8ba98b375ba93b793b573ba81a940b3a9b198b375b7839873b573917381739073b781a9409740b3a9b79497a387a38793b193a983a073a37153717031
private theorem box27686_30_gram194_checked : box27686_30_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram192_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram194_run (by decide +kernel)

def box27686_30_gram192 : Tree 12 := .split 20 0xa9409740b39887939873a041403198409740914084a787a38793849375a1a471a371437170319840 3 7 (-19252040791285) box27686_30_gram193 box27686_30_gram194
private theorem box27686_30_gram192_checked : box27686_30_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram190_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram192_run box27686_30_gram192_left_eq box27686_30_gram192_right_eq box27686_30_gram193_checked box27686_30_gram194_checked

def box27686_30_gram190 : Tree 12 := .split 12 0x8493847184a78793987087a380a38091a341a041a471a051 1 7 (-129600781605794) box27686_30_gram191 box27686_30_gram192
private theorem box27686_30_gram190_checked : box27686_30_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram190_run box27686_30_gram190_left_eq box27686_30_gram190_right_eq box27686_30_gram191_checked box27686_30_gram192_checked

def box27686_30_gram186 : Tree 12 := .split 8 0x97409173907340319740507343717031 1 10 (130922616308685) box27686_30_gram187 box27686_30_gram190
private theorem box27686_30_gram186_checked : box27686_30_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram186_run box27686_30_gram186_left_eq box27686_30_gram186_right_eq box27686_30_gram187_checked box27686_30_gram190_checked

private def box27686_30_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram185_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_30_gram195_run0 : Option (Grid 12) := box27686_30_gram195_run0Rows.map Grid.ofRows
private theorem box27686_30_gram195_run0_eq : (box27686_30_gram185_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_30_gram195_run0 := by decide +kernel

private theorem box27686_30_gram195_run : box27686_30_gram185_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_30_gram195_run0 :=
  box27686_30_gram195_run0_eq

private def box27686_30_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram195_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram195_left : Option (Grid 12) := box27686_30_gram195_leftRows.map Grid.ofRows
private theorem box27686_30_gram195_left_eq : splitChild? row27686Orientation.signs box27686_30_gram195_run0 0 0 1 10 (130922616308685) false = box27686_30_gram195_left := by decide +kernel

private def box27686_30_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram195_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram195_right : Option (Grid 12) := box27686_30_gram195_rightRows.map Grid.ofRows
private theorem box27686_30_gram195_right_eq : splitChild? row27686Orientation.signs box27686_30_gram195_run0 0 0 1 10 (130922616308685) true = box27686_30_gram195_right := by decide +kernel

private theorem box27686_30_gram196_run : box27686_30_gram195_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram195_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram195_left

private def box27686_30_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram195_left 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram196_left : Option (Grid 12) := box27686_30_gram196_leftRows.map Grid.ofRows
private theorem box27686_30_gram196_left_eq : splitChild? row27686Orientation.signs box27686_30_gram195_left 0 0 1 7 (-129600781605794) false = box27686_30_gram196_left := by decide +kernel

private def box27686_30_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram195_left 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram196_right : Option (Grid 12) := box27686_30_gram196_rightRows.map Grid.ofRows
private theorem box27686_30_gram196_right_eq : splitChild? row27686Orientation.signs box27686_30_gram195_left 0 0 1 7 (-129600781605794) true = box27686_30_gram196_right := by decide +kernel

private def box27686_30_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram196_left.bind (run row27686Orientation.signs 11 0xa094a9834031987087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram197_run0 : Option (Grid 12) := box27686_30_gram197_run0Rows.map Grid.ofRows
private theorem box27686_30_gram197_run0_eq : (box27686_30_gram196_left.bind (run row27686Orientation.signs 11 0xa094a9834031987087a380a3a073a471a37143717031)) = box27686_30_gram197_run0 := by decide +kernel

private theorem box27686_30_gram197_run : box27686_30_gram196_left.bind (run row27686Orientation.signs 11 0xa094a9834031987087a380a3a073a471a37143717031) = box27686_30_gram197_run0 :=
  box27686_30_gram197_run0_eq

def box27686_30_gram197 : Tree 12 := .close 11 0xa094a9834031987087a380a3a073a471a37143717031
private theorem box27686_30_gram197_checked : box27686_30_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram197_run (by decide +kernel)

private def box27686_30_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram198_run0 : Option (Grid 12) := box27686_30_gram198_run0Rows.map Grid.ofRows
private theorem box27686_30_gram198_run0_eq : (box27686_30_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031)) = box27686_30_gram198_run0 := by decide +kernel

private theorem box27686_30_gram198_run : box27686_30_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031) = box27686_30_gram198_run0 :=
  box27686_30_gram198_run0_eq

def box27686_30_gram198 : Tree 12 := .close 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031
private theorem box27686_30_gram198_checked : box27686_30_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram198_run (by decide +kernel)

def box27686_30_gram196 : Tree 12 := .split 0 0x0 1 7 (-129600781605794) box27686_30_gram197 box27686_30_gram198
private theorem box27686_30_gram196_checked : box27686_30_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram196_run box27686_30_gram196_left_eq box27686_30_gram196_right_eq box27686_30_gram197_checked box27686_30_gram198_checked

private def box27686_30_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_30_gram199_run0 : Option (Grid 12) := box27686_30_gram199_run0Rows.map Grid.ofRows
private theorem box27686_30_gram199_run0_eq : (box27686_30_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_30_gram199_run0 := by decide +kernel

private theorem box27686_30_gram199_run : box27686_30_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_30_gram199_run0 :=
  box27686_30_gram199_run0_eq

private def box27686_30_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram199_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram199_left : Option (Grid 12) := box27686_30_gram199_leftRows.map Grid.ofRows
private theorem box27686_30_gram199_left_eq : splitChild? row27686Orientation.signs box27686_30_gram199_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram199_left := by decide +kernel

private def box27686_30_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram199_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram199_right : Option (Grid 12) := box27686_30_gram199_rightRows.map Grid.ofRows
private theorem box27686_30_gram199_right_eq : splitChild? row27686Orientation.signs box27686_30_gram199_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram199_right := by decide +kernel

private def box27686_30_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram199_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a9839873a341a490a9409840974084a78793a9839073a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram200_run0 : Option (Grid 12) := box27686_30_gram200_run0Rows.map Grid.ofRows
private theorem box27686_30_gram200_run0_eq : (box27686_30_gram199_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a9839873a341a490a9409840974084a78793a9839073a341a04140319870974087a390738073a471a37143717031)) = box27686_30_gram200_run0 := by decide +kernel

private theorem box27686_30_gram200_run : box27686_30_gram199_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a9839873a341a490a9409840974084a78793a9839073a341a04140319870974087a390738073a471a37143717031) = box27686_30_gram200_run0 :=
  box27686_30_gram200_run0_eq

def box27686_30_gram200 : Tree 12 := .close 26 0xa09790a4a094a9839873a341a490a9409840974084a78793a9839073a341a04140319870974087a390738073a471a37143717031
private theorem box27686_30_gram200_checked : box27686_30_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram200_run (by decide +kernel)

private def box27686_30_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram199_right.bind (run row27686Orientation.signs 32 0xb7a3b783b173b3a9b7a8b783ba81a940b198b193917381739073b3a9b39897a38793a9839873a9409840974087a3879384939073807398718471a341a041403184a78793914375a19871a47143717031))).map Grid.toRows)
private def box27686_30_gram201_run0 : Option (Grid 12) := box27686_30_gram201_run0Rows.map Grid.ofRows
private theorem box27686_30_gram201_run0_eq : (box27686_30_gram199_right.bind (run row27686Orientation.signs 32 0xb7a3b783b173b3a9b7a8b783ba81a940b198b193917381739073b3a9b39897a38793a9839873a9409840974087a3879384939073807398718471a341a041403184a78793914375a19871a47143717031)) = box27686_30_gram201_run0 := by decide +kernel

private def box27686_30_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram201_run0.bind (run row27686Orientation.signs 8 0xb7a3b783b173b3a9b7a8b783ba81a940))).map Grid.toRows)
private def box27686_30_gram201_run32 : Option (Grid 12) := box27686_30_gram201_run32Rows.map Grid.ofRows
private theorem box27686_30_gram201_run32_eq : (box27686_30_gram201_run0.bind (run row27686Orientation.signs 8 0xb7a3b783b173b3a9b7a8b783ba81a940)) = box27686_30_gram201_run32 := by decide +kernel

private theorem box27686_30_gram201_run : box27686_30_gram199_right.bind (run row27686Orientation.signs 40 0xb7a3b783b173b3a9b7a8b783ba81a940b198b193917381739073b3a9b39897a38793a9839873a9409840974087a3879384939073807398718471a341a041403184a78793914375a19871a47143717031) = box27686_30_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb7a3b783b173b3a9b7a8b783ba81a940b198b193917381739073b3a9b39897a38793a9839873a9409840974087a3879384939073807398718471a341a041403184a78793914375a19871a47143717031 box27686_30_gram201_run0_eq (box27686_30_gram201_run32_eq)

private def box27686_30_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram201_run32 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram201_left : Option (Grid 12) := box27686_30_gram201_leftRows.map Grid.ofRows
private theorem box27686_30_gram201_left_eq : splitChild? row27686Orientation.signs box27686_30_gram201_run32 0 0 3 7 (-7520441791939) false = box27686_30_gram201_left := by decide +kernel

private def box27686_30_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram201_run32 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram201_right : Option (Grid 12) := box27686_30_gram201_rightRows.map Grid.ofRows
private theorem box27686_30_gram201_right_eq : splitChild? row27686Orientation.signs box27686_30_gram201_run32 0 0 3 7 (-7520441791939) true = box27686_30_gram201_right := by decide +kernel

private def box27686_30_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram201_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6b2658793ba739873b573b27352732173b732a341a4903270a9409740b3a9b7a8b375b26587a38793a983b783b5735273a0739073ba81a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram202_run0 : Option (Grid 12) := box27686_30_gram202_run0Rows.map Grid.ofRows
private theorem box27686_30_gram202_run0_eq : (box27686_30_gram201_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6b2658793ba739873b573b27352732173b732a341a4903270a9409740b3a9b7a8b375b26587a38793a983b783b5735273a0739073ba81a3715371437170313270)) = box27686_30_gram202_run0 := by decide +kernel

private def box27686_30_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram202_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6))).map Grid.toRows)
private def box27686_30_gram202_run32 : Option (Grid 12) := box27686_30_gram202_run32Rows.map Grid.ofRows
private theorem box27686_30_gram202_run32_eq : (box27686_30_gram202_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6)) = box27686_30_gram202_run32 := by decide +kernel

private theorem box27686_30_gram202_run : box27686_30_gram201_left.bind (run row27686Orientation.signs 46 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6b2658793ba739873b573b27352732173b732a341a4903270a9409740b3a9b7a8b375b26587a38793a983b783b5735273a0739073ba81a3715371437170313270) = box27686_30_gram202_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6b2658793ba739873b573b27352732173b732a341a4903270a9409740b3a9b7a8b375b26587a38793a983b783b5735273a0739073ba81a3715371437170313270 box27686_30_gram202_run0_eq (box27686_30_gram202_run32_eq)

def box27686_30_gram202 : Tree 12 := .close 46 0xa152a25152b6b265b573b273a273b732a341a490b3a9a9b8b7a852b6b2658793ba739873b573b27352732173b732a341a4903270a9409740b3a9b7a8b375b26587a38793a983b783b5735273a0739073ba81a3715371437170313270
private theorem box27686_30_gram202_checked : box27686_30_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram202_run (by decide +kernel)

private def box27686_30_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram201_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983ba73b5735273b732a341a4903270a9409740b3a9b265a983b5735273a0739073a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram203_run0 : Option (Grid 12) := box27686_30_gram203_run0Rows.map Grid.ofRows
private theorem box27686_30_gram203_run0_eq : (box27686_30_gram201_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983ba73b5735273b732a341a4903270a9409740b3a9b265a983b5735273a0739073a3715371437170313270)) = box27686_30_gram203_run0 := by decide +kernel

private theorem box27686_30_gram203_run : box27686_30_gram201_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983ba73b5735273b732a341a4903270a9409740b3a9b265a983b5735273a0739073a3715371437170313270) = box27686_30_gram203_run0 :=
  box27686_30_gram203_run0_eq

def box27686_30_gram203 : Tree 12 := .close 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983ba73b5735273b732a341a4903270a9409740b3a9b265a983b5735273a0739073a3715371437170313270
private theorem box27686_30_gram203_checked : box27686_30_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram203_run (by decide +kernel)

def box27686_30_gram201 : Tree 12 := .split 40 0xb7a3b783b173b3a9b7a8b783ba81a940b198b193917381739073b3a9b39897a38793a9839873a9409840974087a3879384939073807398718471a341a041403184a78793914375a19871a47143717031 3 7 (-7520441791939) box27686_30_gram202 box27686_30_gram203
private theorem box27686_30_gram201_checked : box27686_30_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram201_run box27686_30_gram201_left_eq box27686_30_gram201_right_eq box27686_30_gram202_checked box27686_30_gram203_checked

def box27686_30_gram199 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129600781605794) box27686_30_gram200 box27686_30_gram201
private theorem box27686_30_gram199_checked : box27686_30_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram199_run box27686_30_gram199_left_eq box27686_30_gram199_right_eq box27686_30_gram200_checked box27686_30_gram201_checked

def box27686_30_gram195 : Tree 12 := .split 4 0x9173974050737031 1 10 (130922616308685) box27686_30_gram196 box27686_30_gram199
private theorem box27686_30_gram195_checked : box27686_30_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram195_run box27686_30_gram195_left_eq box27686_30_gram195_right_eq box27686_30_gram196_checked box27686_30_gram199_checked

def box27686_30_gram185 : Tree 12 := .split 5 0x97314031914375a14371 3 7 (-13386241291612) box27686_30_gram186 box27686_30_gram195
private theorem box27686_30_gram185_checked : box27686_30_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram185_run box27686_30_gram185_left_eq box27686_30_gram185_right_eq box27686_30_gram186_checked box27686_30_gram195_checked

def box27686_30_gram173 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139506307386800) box27686_30_gram174 box27686_30_gram185
theorem box27686_30_gram173_checked : box27686_30_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram173_run box27686_30_gram173_left_eq box27686_30_gram173_right_eq box27686_30_gram174_checked box27686_30_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
