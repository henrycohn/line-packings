module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_29_gram173_run0 : Option (Grid 12) := box27686_29_gram173_run0Rows.map Grid.ofRows
private theorem box27686_29_gram173_run0_eq : (box27686_29_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_29_gram173_run0 := by decide +kernel

private theorem box27686_29_gram173_run : box27686_29_gram172_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_29_gram173_run0 :=
  box27686_29_gram173_run0_eq

private def box27686_29_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram173_run0 0 0 1 7 (-139518174666795) false).map Grid.toRows)
private def box27686_29_gram173_left : Option (Grid 12) := box27686_29_gram173_leftRows.map Grid.ofRows
private theorem box27686_29_gram173_left_eq : splitChild? row27686Orientation.signs box27686_29_gram173_run0 0 0 1 7 (-139518174666795) false = box27686_29_gram173_left := by decide +kernel

private def box27686_29_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram173_run0 0 0 1 7 (-139518174666795) true).map Grid.toRows)
private def box27686_29_gram173_right : Option (Grid 12) := box27686_29_gram173_rightRows.map Grid.ofRows
private theorem box27686_29_gram173_right_eq : splitChild? row27686Orientation.signs box27686_29_gram173_run0 0 0 1 7 (-139518174666795) true = box27686_29_gram173_right := by decide +kernel

private def box27686_29_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741))).map Grid.toRows)
private def box27686_29_gram174_run0 : Option (Grid 12) := box27686_29_gram174_run0Rows.map Grid.ofRows
private theorem box27686_29_gram174_run0_eq : (box27686_29_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741)) = box27686_29_gram174_run0 := by decide +kernel

private theorem box27686_29_gram174_run : box27686_29_gram173_left.bind (run row27686Orientation.signs 5 0xa3414031a47143719741) = box27686_29_gram174_run0 :=
  box27686_29_gram174_run0_eq

private def box27686_29_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram174_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram174_left : Option (Grid 12) := box27686_29_gram174_leftRows.map Grid.ofRows
private theorem box27686_29_gram174_left_eq : splitChild? row27686Orientation.signs box27686_29_gram174_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram174_left := by decide +kernel

private def box27686_29_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram174_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram174_right : Option (Grid 12) := box27686_29_gram174_rightRows.map Grid.ofRows
private theorem box27686_29_gram174_right_eq : splitChild? row27686Orientation.signs box27686_29_gram174_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram174_right := by decide +kernel

private def box27686_29_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram174_left.bind (run row27686Orientation.signs 7 0x97409073a0419740507343717031))).map Grid.toRows)
private def box27686_29_gram175_run0 : Option (Grid 12) := box27686_29_gram175_run0Rows.map Grid.ofRows
private theorem box27686_29_gram175_run0_eq : (box27686_29_gram174_left.bind (run row27686Orientation.signs 7 0x97409073a0419740507343717031)) = box27686_29_gram175_run0 := by decide +kernel

private theorem box27686_29_gram175_run : box27686_29_gram174_left.bind (run row27686Orientation.signs 7 0x97409073a0419740507343717031) = box27686_29_gram175_run0 :=
  box27686_29_gram175_run0_eq

private def box27686_29_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram175_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram175_left : Option (Grid 12) := box27686_29_gram175_leftRows.map Grid.ofRows
private theorem box27686_29_gram175_left_eq : splitChild? row27686Orientation.signs box27686_29_gram175_run0 0 0 1 10 (130578416770589) false = box27686_29_gram175_left := by decide +kernel

private def box27686_29_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram175_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram175_right : Option (Grid 12) := box27686_29_gram175_rightRows.map Grid.ofRows
private theorem box27686_29_gram175_right_eq : splitChild? row27686Orientation.signs box27686_29_gram175_run0 0 0 1 10 (130578416770589) true = box27686_29_gram175_right := by decide +kernel

private def box27686_29_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram175_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram176_run0 : Option (Grid 12) := box27686_29_gram176_run0Rows.map Grid.ofRows
private theorem box27686_29_gram176_run0_eq : (box27686_29_gram175_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341)) = box27686_29_gram176_run0 := by decide +kernel

private theorem box27686_29_gram176_run : box27686_29_gram175_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341) = box27686_29_gram176_run0 :=
  box27686_29_gram176_run0_eq

def box27686_29_gram176 : Tree 12 := .close 19 0xa094a983a341a4909870a94087a380a38793a9838073a341a041987087a380a3a471a051a341
private theorem box27686_29_gram176_checked : box27686_29_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram176_run (by decide +kernel)

private def box27686_29_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram175_right.bind (run row27686Orientation.signs 11 0x8793987080738793987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_29_gram177_run0 : Option (Grid 12) := box27686_29_gram177_run0Rows.map Grid.ofRows
private theorem box27686_29_gram177_run0_eq : (box27686_29_gram175_right.bind (run row27686Orientation.signs 11 0x8793987080738793987087a380a3a341a041a471a051)) = box27686_29_gram177_run0 := by decide +kernel

private theorem box27686_29_gram177_run : box27686_29_gram175_right.bind (run row27686Orientation.signs 11 0x8793987080738793987087a380a3a341a041a471a051) = box27686_29_gram177_run0 :=
  box27686_29_gram177_run0_eq

private def box27686_29_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram177_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram177_left : Option (Grid 12) := box27686_29_gram177_leftRows.map Grid.ofRows
private theorem box27686_29_gram177_left_eq : splitChild? row27686Orientation.signs box27686_29_gram177_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram177_left := by decide +kernel

private def box27686_29_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram177_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram177_right : Option (Grid 12) := box27686_29_gram177_rightRows.map Grid.ofRows
private theorem box27686_29_gram177_right_eq : splitChild? row27686Orientation.signs box27686_29_gram177_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram177_right := by decide +kernel

private def box27686_29_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram177_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a9839073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram178_run0 : Option (Grid 12) := box27686_29_gram178_run0Rows.map Grid.ofRows
private theorem box27686_29_gram178_run0_eq : (box27686_29_gram177_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a9839073a471a37143717031)) = box27686_29_gram178_run0 := by decide +kernel

private theorem box27686_29_gram178_run : box27686_29_gram177_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a9839073a471a37143717031) = box27686_29_gram178_run0 :=
  box27686_29_gram178_run0_eq

def box27686_29_gram178 : Tree 12 := .close 11 0xa094a983a341a041a490a9839073a471a37143717031
private theorem box27686_29_gram178_checked : box27686_29_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram178_run (by decide +kernel)

private def box27686_29_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram177_right.bind (run row27686Orientation.signs 7 0xa094a983a371a04173a8a471a371))).map Grid.toRows)
private def box27686_29_gram179_run0 : Option (Grid 12) := box27686_29_gram179_run0Rows.map Grid.ofRows
private theorem box27686_29_gram179_run0_eq : (box27686_29_gram177_right.bind (run row27686Orientation.signs 7 0xa094a983a371a04173a8a471a371)) = box27686_29_gram179_run0 := by decide +kernel

private theorem box27686_29_gram179_run : box27686_29_gram177_right.bind (run row27686Orientation.signs 7 0xa094a983a371a04173a8a471a371) = box27686_29_gram179_run0 :=
  box27686_29_gram179_run0_eq

def box27686_29_gram179 : Tree 12 := .close 7 0xa094a983a371a04173a8a471a371
private theorem box27686_29_gram179_checked : box27686_29_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram179_run (by decide +kernel)

def box27686_29_gram177 : Tree 12 := .split 11 0x8793987080738793987087a380a3a341a041a471a051 1 7 (-149613125398606) box27686_29_gram178 box27686_29_gram179
private theorem box27686_29_gram177_checked : box27686_29_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram177_run box27686_29_gram177_left_eq box27686_29_gram177_right_eq box27686_29_gram178_checked box27686_29_gram179_checked

def box27686_29_gram175 : Tree 12 := .split 7 0x97409073a0419740507343717031 1 10 (130578416770589) box27686_29_gram176 box27686_29_gram177
private theorem box27686_29_gram175_checked : box27686_29_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram175_run box27686_29_gram175_left_eq box27686_29_gram175_right_eq box27686_29_gram176_checked box27686_29_gram177_checked

private def box27686_29_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031))).map Grid.toRows)
private def box27686_29_gram180_run0 : Option (Grid 12) := box27686_29_gram180_run0Rows.map Grid.ofRows
private theorem box27686_29_gram180_run0_eq : (box27686_29_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031)) = box27686_29_gram180_run0 := by decide +kernel

private theorem box27686_29_gram180_run : box27686_29_gram174_right.bind (run row27686Orientation.signs 8 0x8793987090738073974087a350737031) = box27686_29_gram180_run0 :=
  box27686_29_gram180_run0_eq

private def box27686_29_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram180_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram180_left : Option (Grid 12) := box27686_29_gram180_leftRows.map Grid.ofRows
private theorem box27686_29_gram180_left_eq : splitChild? row27686Orientation.signs box27686_29_gram180_run0 0 0 1 10 (130578416770589) false = box27686_29_gram180_left := by decide +kernel

private def box27686_29_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram180_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram180_right : Option (Grid 12) := box27686_29_gram180_rightRows.map Grid.ofRows
private theorem box27686_29_gram180_right_eq : splitChild? row27686Orientation.signs box27686_29_gram180_run0 0 0 1 10 (130578416770589) true = box27686_29_gram180_right := by decide +kernel

private def box27686_29_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram180_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a341a4909870a94087a38793a9838073a341a041987087a387938073a471a051a3419870))).map Grid.toRows)
private def box27686_29_gram181_run0 : Option (Grid 12) := box27686_29_gram181_run0Rows.map Grid.ofRows
private theorem box27686_29_gram181_run0_eq : (box27686_29_gram180_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a341a4909870a94087a38793a9838073a341a041987087a387938073a471a051a3419870)) = box27686_29_gram181_run0 := by decide +kernel

private theorem box27686_29_gram181_run : box27686_29_gram180_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a341a4909870a94087a38793a9838073a341a041987087a387938073a471a051a3419870) = box27686_29_gram181_run0 :=
  box27686_29_gram181_run0_eq

def box27686_29_gram181 : Tree 12 := .close 22 0xa09790a4a094a983a341a4909870a94087a38793a9838073a341a041987087a387938073a471a051a3419870
private theorem box27686_29_gram181_checked : box27686_29_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram181_run (by decide +kernel)

private def box27686_29_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram180_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_29_gram182_run0 : Option (Grid 12) := box27686_29_gram182_run0Rows.map Grid.ofRows
private theorem box27686_29_gram182_run0_eq : (box27686_29_gram180_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_29_gram182_run0 := by decide +kernel

private theorem box27686_29_gram182_run : box27686_29_gram180_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_29_gram182_run0 :=
  box27686_29_gram182_run0_eq

private def box27686_29_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram182_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram182_left : Option (Grid 12) := box27686_29_gram182_leftRows.map Grid.ofRows
private theorem box27686_29_gram182_left_eq : splitChild? row27686Orientation.signs box27686_29_gram182_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram182_left := by decide +kernel

private def box27686_29_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram182_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram182_right : Option (Grid 12) := box27686_29_gram182_rightRows.map Grid.ofRows
private theorem box27686_29_gram182_right_eq : splitChild? row27686Orientation.signs box27686_29_gram182_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram182_right := by decide +kernel

private def box27686_29_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram182_left.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319870a4714371))).map Grid.toRows)
private def box27686_29_gram183_run0 : Option (Grid 12) := box27686_29_gram183_run0Rows.map Grid.ofRows
private theorem box27686_29_gram183_run0_eq : (box27686_29_gram182_left.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319870a4714371)) = box27686_29_gram183_run0 := by decide +kernel

private theorem box27686_29_gram183_run : box27686_29_gram182_left.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319870a4714371) = box27686_29_gram183_run0 :=
  box27686_29_gram183_run0_eq

def box27686_29_gram183 : Tree 12 := .close 8 0xa094a983a341a04140319870a4714371
private theorem box27686_29_gram183_checked : box27686_29_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram183_run (by decide +kernel)

private def box27686_29_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram182_right.bind (run row27686Orientation.signs 14 0xa094a983a341a0414031984084a787a387938493a471a37143719870))).map Grid.toRows)
private def box27686_29_gram184_run0 : Option (Grid 12) := box27686_29_gram184_run0Rows.map Grid.ofRows
private theorem box27686_29_gram184_run0_eq : (box27686_29_gram182_right.bind (run row27686Orientation.signs 14 0xa094a983a341a0414031984084a787a387938493a471a37143719870)) = box27686_29_gram184_run0 := by decide +kernel

private theorem box27686_29_gram184_run : box27686_29_gram182_right.bind (run row27686Orientation.signs 14 0xa094a983a341a0414031984084a787a387938493a471a37143719870) = box27686_29_gram184_run0 :=
  box27686_29_gram184_run0_eq

def box27686_29_gram184 : Tree 12 := .close 14 0xa094a983a341a0414031984084a787a387938493a471a37143719870
private theorem box27686_29_gram184_checked : box27686_29_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram184_run (by decide +kernel)

def box27686_29_gram182 : Tree 12 := .split 1 0xa051 1 7 (-149613125398606) box27686_29_gram183 box27686_29_gram184
private theorem box27686_29_gram182_checked : box27686_29_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram182_run box27686_29_gram182_left_eq box27686_29_gram182_right_eq box27686_29_gram183_checked box27686_29_gram184_checked

def box27686_29_gram180 : Tree 12 := .split 8 0x8793987090738073974087a350737031 1 10 (130578416770589) box27686_29_gram181 box27686_29_gram182
private theorem box27686_29_gram180_checked : box27686_29_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram180_run box27686_29_gram180_left_eq box27686_29_gram180_right_eq box27686_29_gram181_checked box27686_29_gram182_checked

def box27686_29_gram174 : Tree 12 := .split 5 0xa3414031a47143719741 3 7 (-13858654528021) box27686_29_gram175 box27686_29_gram180
private theorem box27686_29_gram174_checked : box27686_29_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram173_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram174_run box27686_29_gram174_left_eq box27686_29_gram174_right_eq box27686_29_gram175_checked box27686_29_gram180_checked

private def box27686_29_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram173_right.bind (run row27686Orientation.signs 3 0x974191434371))).map Grid.toRows)
private def box27686_29_gram185_run0 : Option (Grid 12) := box27686_29_gram185_run0Rows.map Grid.ofRows
private theorem box27686_29_gram185_run0_eq : (box27686_29_gram173_right.bind (run row27686Orientation.signs 3 0x974191434371)) = box27686_29_gram185_run0 := by decide +kernel

private theorem box27686_29_gram185_run : box27686_29_gram173_right.bind (run row27686Orientation.signs 3 0x974191434371) = box27686_29_gram185_run0 :=
  box27686_29_gram185_run0_eq

private def box27686_29_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram185_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram185_left : Option (Grid 12) := box27686_29_gram185_leftRows.map Grid.ofRows
private theorem box27686_29_gram185_left_eq : splitChild? row27686Orientation.signs box27686_29_gram185_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram185_left := by decide +kernel

private def box27686_29_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram185_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram185_right : Option (Grid 12) := box27686_29_gram185_rightRows.map Grid.ofRows
private theorem box27686_29_gram185_right_eq : splitChild? row27686Orientation.signs box27686_29_gram185_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram185_right := by decide +kernel

private def box27686_29_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram185_left.bind (run row27686Orientation.signs 7 0x9073974091734031974043717031))).map Grid.toRows)
private def box27686_29_gram186_run0 : Option (Grid 12) := box27686_29_gram186_run0Rows.map Grid.ofRows
private theorem box27686_29_gram186_run0_eq : (box27686_29_gram185_left.bind (run row27686Orientation.signs 7 0x9073974091734031974043717031)) = box27686_29_gram186_run0 := by decide +kernel

private theorem box27686_29_gram186_run : box27686_29_gram185_left.bind (run row27686Orientation.signs 7 0x9073974091734031974043717031) = box27686_29_gram186_run0 :=
  box27686_29_gram186_run0_eq

private def box27686_29_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram186_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram186_left : Option (Grid 12) := box27686_29_gram186_leftRows.map Grid.ofRows
private theorem box27686_29_gram186_left_eq : splitChild? row27686Orientation.signs box27686_29_gram186_run0 0 0 1 10 (130578416770589) false = box27686_29_gram186_left := by decide +kernel

private def box27686_29_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram186_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram186_right : Option (Grid 12) := box27686_29_gram186_rightRows.map Grid.ofRows
private theorem box27686_29_gram186_right_eq : splitChild? row27686Orientation.signs box27686_29_gram186_run0 0 0 1 10 (130578416770589) true = box27686_29_gram186_right := by decide +kernel

private def box27686_29_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram186_left.bind (run row27686Orientation.signs 27 0x97a39073807387938493a983984097a38493a983984084938471984084a78793849380919870a94087a380a38091a341a041a471a051))).map Grid.toRows)
private def box27686_29_gram187_run0 : Option (Grid 12) := box27686_29_gram187_run0Rows.map Grid.ofRows
private theorem box27686_29_gram187_run0_eq : (box27686_29_gram186_left.bind (run row27686Orientation.signs 27 0x97a39073807387938493a983984097a38493a983984084938471984084a78793849380919870a94087a380a38091a341a041a471a051)) = box27686_29_gram187_run0 := by decide +kernel

private theorem box27686_29_gram187_run : box27686_29_gram186_left.bind (run row27686Orientation.signs 27 0x97a39073807387938493a983984097a38493a983984084938471984084a78793849380919870a94087a380a38091a341a041a471a051) = box27686_29_gram187_run0 :=
  box27686_29_gram187_run0_eq

private def box27686_29_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram187_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram187_left : Option (Grid 12) := box27686_29_gram187_leftRows.map Grid.ofRows
private theorem box27686_29_gram187_left_eq : splitChild? row27686Orientation.signs box27686_29_gram187_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram187_left := by decide +kernel

private def box27686_29_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram187_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram187_right : Option (Grid 12) := box27686_29_gram187_rightRows.map Grid.ofRows
private theorem box27686_29_gram187_right_eq : splitChild? row27686Orientation.signs box27686_29_gram187_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram187_right := by decide +kernel

private def box27686_29_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram187_left.bind (run row27686Orientation.signs 12 0x30a880a7a09480a38793a983a073a471a371703198409740))).map Grid.toRows)
private def box27686_29_gram188_run0 : Option (Grid 12) := box27686_29_gram188_run0Rows.map Grid.ofRows
private theorem box27686_29_gram188_run0_eq : (box27686_29_gram187_left.bind (run row27686Orientation.signs 12 0x30a880a7a09480a38793a983a073a471a371703198409740)) = box27686_29_gram188_run0 := by decide +kernel

private theorem box27686_29_gram188_run : box27686_29_gram187_left.bind (run row27686Orientation.signs 12 0x30a880a7a09480a38793a983a073a471a371703198409740) = box27686_29_gram188_run0 :=
  box27686_29_gram188_run0_eq

def box27686_29_gram188 : Tree 12 := .close 12 0x30a880a7a09480a38793a983a073a471a371703198409740
private theorem box27686_29_gram188_checked : box27686_29_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram188_run (by decide +kernel)

private def box27686_29_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram187_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a94040a990a4a094a9839073a471a371437170319840))).map Grid.toRows)
private def box27686_29_gram189_run0 : Option (Grid 12) := box27686_29_gram189_run0Rows.map Grid.ofRows
private theorem box27686_29_gram189_run0_eq : (box27686_29_gram187_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a94040a990a4a094a9839073a471a371437170319840)) = box27686_29_gram189_run0 := by decide +kernel

private theorem box27686_29_gram189_run : box27686_29_gram187_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a94040a990a4a094a9839073a471a371437170319840) = box27686_29_gram189_run0 :=
  box27686_29_gram189_run0_eq

def box27686_29_gram189 : Tree 12 := .close 16 0xa983a34198a0a490a370a94040a990a4a094a9839073a471a371437170319840
private theorem box27686_29_gram189_checked : box27686_29_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram189_run (by decide +kernel)

def box27686_29_gram187 : Tree 12 := .split 27 0x97a39073807387938493a983984097a38493a983984084938471984084a78793849380919870a94087a380a38091a341a041a471a051 1 7 (-129423223934984) box27686_29_gram188 box27686_29_gram189
private theorem box27686_29_gram187_checked : box27686_29_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram187_run box27686_29_gram187_left_eq box27686_29_gram187_right_eq box27686_29_gram188_checked box27686_29_gram189_checked

private def box27686_29_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram186_right.bind (run row27686Orientation.signs 11 0x84a7879384938091987087a380a38091a341a041a471))).map Grid.toRows)
private def box27686_29_gram190_run0 : Option (Grid 12) := box27686_29_gram190_run0Rows.map Grid.ofRows
private theorem box27686_29_gram190_run0_eq : (box27686_29_gram186_right.bind (run row27686Orientation.signs 11 0x84a7879384938091987087a380a38091a341a041a471)) = box27686_29_gram190_run0 := by decide +kernel

private theorem box27686_29_gram190_run : box27686_29_gram186_right.bind (run row27686Orientation.signs 11 0x84a7879384938091987087a380a38091a341a041a471) = box27686_29_gram190_run0 :=
  box27686_29_gram190_run0_eq

private def box27686_29_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram190_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram190_left : Option (Grid 12) := box27686_29_gram190_leftRows.map Grid.ofRows
private theorem box27686_29_gram190_left_eq : splitChild? row27686Orientation.signs box27686_29_gram190_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram190_left := by decide +kernel

private def box27686_29_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram190_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram190_right : Option (Grid 12) := box27686_29_gram190_rightRows.map Grid.ofRows
private theorem box27686_29_gram190_right_eq : splitChild? row27686Orientation.signs box27686_29_gram190_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram190_right := by decide +kernel

private def box27686_29_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram190_left.bind (run row27686Orientation.signs 22 0x73a8a37173a88793974073a887939873a34140319840974087a380a384939073a4718471a371437170319840))).map Grid.toRows)
private def box27686_29_gram191_run0 : Option (Grid 12) := box27686_29_gram191_run0Rows.map Grid.ofRows
private theorem box27686_29_gram191_run0_eq : (box27686_29_gram190_left.bind (run row27686Orientation.signs 22 0x73a8a37173a88793974073a887939873a34140319840974087a380a384939073a4718471a371437170319840)) = box27686_29_gram191_run0 := by decide +kernel

private theorem box27686_29_gram191_run : box27686_29_gram190_left.bind (run row27686Orientation.signs 22 0x73a8a37173a88793974073a887939873a34140319840974087a380a384939073a4718471a371437170319840) = box27686_29_gram191_run0 :=
  box27686_29_gram191_run0_eq

def box27686_29_gram191 : Tree 12 := .close 22 0x73a8a37173a88793974073a887939873a34140319840974087a380a384939073a4718471a371437170319840
private theorem box27686_29_gram191_checked : box27686_29_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram191_run (by decide +kernel)

private def box27686_29_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram190_right.bind (run row27686Orientation.signs 26 0xa940b398879398739073a05150415031974087a3879390735371a341a04140319840974080a375a154a1a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram192_run0 : Option (Grid 12) := box27686_29_gram192_run0Rows.map Grid.ofRows
private theorem box27686_29_gram192_run0_eq : (box27686_29_gram190_right.bind (run row27686Orientation.signs 26 0xa940b398879398739073a05150415031974087a3879390735371a341a04140319840974080a375a154a1a4718471a37143717031)) = box27686_29_gram192_run0 := by decide +kernel

private theorem box27686_29_gram192_run : box27686_29_gram190_right.bind (run row27686Orientation.signs 26 0xa940b398879398739073a05150415031974087a3879390735371a341a04140319840974080a375a154a1a4718471a37143717031) = box27686_29_gram192_run0 :=
  box27686_29_gram192_run0_eq

private def box27686_29_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram192_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram192_left : Option (Grid 12) := box27686_29_gram192_leftRows.map Grid.ofRows
private theorem box27686_29_gram192_left_eq : splitChild? row27686Orientation.signs box27686_29_gram192_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram192_left := by decide +kernel

private def box27686_29_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram192_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram192_right : Option (Grid 12) := box27686_29_gram192_rightRows.map Grid.ofRows
private theorem box27686_29_gram192_right_eq : splitChild? row27686Orientation.signs box27686_29_gram192_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram192_right := by decide +kernel

private def box27686_29_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram192_left.bind (run row27686Orientation.signs 29 0x52b6b273b753b3a9b7a8b2658793b5735273ba81b781a9409740b3a9b198b79497a387a3b193a983987391738173a0739073a371537170313270))).map Grid.toRows)
private def box27686_29_gram193_run0 : Option (Grid 12) := box27686_29_gram193_run0Rows.map Grid.ofRows
private theorem box27686_29_gram193_run0_eq : (box27686_29_gram192_left.bind (run row27686Orientation.signs 29 0x52b6b273b753b3a9b7a8b2658793b5735273ba81b781a9409740b3a9b198b79497a387a3b193a983987391738173a0739073a371537170313270)) = box27686_29_gram193_run0 := by decide +kernel

private theorem box27686_29_gram193_run : box27686_29_gram192_left.bind (run row27686Orientation.signs 29 0x52b6b273b753b3a9b7a8b2658793b5735273ba81b781a9409740b3a9b198b79497a387a3b193a983987391738173a0739073a371537170313270) = box27686_29_gram193_run0 :=
  box27686_29_gram193_run0_eq

def box27686_29_gram193 : Tree 12 := .close 29 0x52b6b273b753b3a9b7a8b2658793b5735273ba81b781a9409740b3a9b198b79497a387a3b193a983987391738173a0739073a371537170313270
private theorem box27686_29_gram193_checked : box27686_29_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram192_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram193_run (by decide +kernel)

private def box27686_29_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram192_right.bind (run row27686Orientation.signs 32 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9b7a8b375b2658793b7839873b5735273917321739073ba81b7813270a9409740b3a9b198b79497a387a38793b193a983987391738173a0739073a37153717031))).map Grid.toRows)
private def box27686_29_gram194_run0 : Option (Grid 12) := box27686_29_gram194_run0Rows.map Grid.ofRows
private theorem box27686_29_gram194_run0_eq : (box27686_29_gram192_right.bind (run row27686Orientation.signs 32 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9b7a8b375b2658793b7839873b5735273917321739073ba81b7813270a9409740b3a9b198b79497a387a38793b193a983987391738173a0739073a37153717031)) = box27686_29_gram194_run0 := by decide +kernel

private def box27686_29_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram194_run0.bind (run row27686Orientation.signs 20 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9))).map Grid.toRows)
private def box27686_29_gram194_run32 : Option (Grid 12) := box27686_29_gram194_run32Rows.map Grid.ofRows
private theorem box27686_29_gram194_run32_eq : (box27686_29_gram194_run0.bind (run row27686Orientation.signs 20 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9)) = box27686_29_gram194_run32 := by decide +kernel

private theorem box27686_29_gram194_run : box27686_29_gram192_right.bind (run row27686Orientation.signs 52 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9b7a8b375b2658793b7839873b5735273917321739073ba81b7813270a9409740b3a9b198b79497a387a38793b193a983987391738173a0739073a37153717031) = box27686_29_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9b7a8b375b2658793b7839873b5735273917321739073ba81b7813270a9409740b3a9b198b79497a387a38793b193a983987391738173a0739073a37153717031 box27686_29_gram194_run0_eq (box27686_29_gram194_run32_eq)

def box27686_29_gram194 : Tree 12 := .close 52 0xb253b562b231b3a9a9b8a3b8b3a8ba9852b6b1a5b375b265ba93b793b193b573b273b732a940b3a9b7a8b375b2658793b7839873b5735273917321739073ba81b7813270a9409740b3a9b198b79497a387a38793b193a983987391738173a0739073a37153717031
private theorem box27686_29_gram194_checked : box27686_29_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram192_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram194_run (by decide +kernel)

def box27686_29_gram192 : Tree 12 := .split 26 0xa940b398879398739073a05150415031974087a3879390735371a341a04140319840974080a375a154a1a4718471a37143717031 3 7 (-19732024956193) box27686_29_gram193 box27686_29_gram194
private theorem box27686_29_gram192_checked : box27686_29_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram190_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram192_run box27686_29_gram192_left_eq box27686_29_gram192_right_eq box27686_29_gram193_checked box27686_29_gram194_checked

def box27686_29_gram190 : Tree 12 := .split 11 0x84a7879384938091987087a380a38091a341a041a471 1 7 (-129423223934984) box27686_29_gram191 box27686_29_gram192
private theorem box27686_29_gram190_checked : box27686_29_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram190_run box27686_29_gram190_left_eq box27686_29_gram190_right_eq box27686_29_gram191_checked box27686_29_gram192_checked

def box27686_29_gram186 : Tree 12 := .split 7 0x9073974091734031974043717031 1 10 (130578416770589) box27686_29_gram187 box27686_29_gram190
private theorem box27686_29_gram186_checked : box27686_29_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram186_run box27686_29_gram186_left_eq box27686_29_gram186_right_eq box27686_29_gram187_checked box27686_29_gram190_checked

private def box27686_29_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram185_right.bind (run row27686Orientation.signs 6 0x917397409073974050737031))).map Grid.toRows)
private def box27686_29_gram195_run0 : Option (Grid 12) := box27686_29_gram195_run0Rows.map Grid.ofRows
private theorem box27686_29_gram195_run0_eq : (box27686_29_gram185_right.bind (run row27686Orientation.signs 6 0x917397409073974050737031)) = box27686_29_gram195_run0 := by decide +kernel

private theorem box27686_29_gram195_run : box27686_29_gram185_right.bind (run row27686Orientation.signs 6 0x917397409073974050737031) = box27686_29_gram195_run0 :=
  box27686_29_gram195_run0_eq

private def box27686_29_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram195_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram195_left : Option (Grid 12) := box27686_29_gram195_leftRows.map Grid.ofRows
private theorem box27686_29_gram195_left_eq : splitChild? row27686Orientation.signs box27686_29_gram195_run0 0 0 1 10 (130578416770589) false = box27686_29_gram195_left := by decide +kernel

private def box27686_29_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram195_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram195_right : Option (Grid 12) := box27686_29_gram195_rightRows.map Grid.ofRows
private theorem box27686_29_gram195_right_eq : splitChild? row27686Orientation.signs box27686_29_gram195_run0 0 0 1 10 (130578416770589) true = box27686_29_gram195_right := by decide +kernel

private theorem box27686_29_gram196_run : box27686_29_gram195_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram195_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram195_left

private def box27686_29_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram195_left 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram196_left : Option (Grid 12) := box27686_29_gram196_leftRows.map Grid.ofRows
private theorem box27686_29_gram196_left_eq : splitChild? row27686Orientation.signs box27686_29_gram195_left 0 0 1 7 (-129423223934984) false = box27686_29_gram196_left := by decide +kernel

private def box27686_29_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram195_left 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram196_right : Option (Grid 12) := box27686_29_gram196_rightRows.map Grid.ofRows
private theorem box27686_29_gram196_right_eq : splitChild? row27686Orientation.signs box27686_29_gram195_left 0 0 1 7 (-129423223934984) true = box27686_29_gram196_right := by decide +kernel

private def box27686_29_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram196_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031987087a380a3a073a471a371))).map Grid.toRows)
private def box27686_29_gram197_run0 : Option (Grid 12) := box27686_29_gram197_run0Rows.map Grid.ofRows
private theorem box27686_29_gram197_run0_eq : (box27686_29_gram196_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031987087a380a3a073a471a371)) = box27686_29_gram197_run0 := by decide +kernel

private theorem box27686_29_gram197_run : box27686_29_gram196_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031987087a380a3a073a471a371) = box27686_29_gram197_run0 :=
  box27686_29_gram197_run0_eq

def box27686_29_gram197 : Tree 12 := .close 11 0xa094a983a341a0414031987087a380a3a073a471a371
private theorem box27686_29_gram197_checked : box27686_29_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram197_run (by decide +kernel)

private def box27686_29_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram198_run0 : Option (Grid 12) := box27686_29_gram198_run0Rows.map Grid.ofRows
private theorem box27686_29_gram198_run0_eq : (box27686_29_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031)) = box27686_29_gram198_run0 := by decide +kernel

private theorem box27686_29_gram198_run : box27686_29_gram196_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031) = box27686_29_gram198_run0 :=
  box27686_29_gram198_run0_eq

def box27686_29_gram198 : Tree 12 := .close 17 0xa094a0848493a983987380738091a341981087a380a39173a073a471a37143717031
private theorem box27686_29_gram198_checked : box27686_29_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram198_run (by decide +kernel)

def box27686_29_gram196 : Tree 12 := .split 0 0x0 1 7 (-129423223934984) box27686_29_gram197 box27686_29_gram198
private theorem box27686_29_gram196_checked : box27686_29_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram196_run box27686_29_gram196_left_eq box27686_29_gram196_right_eq box27686_29_gram197_checked box27686_29_gram198_checked

private def box27686_29_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_29_gram199_run0 : Option (Grid 12) := box27686_29_gram199_run0Rows.map Grid.ofRows
private theorem box27686_29_gram199_run0_eq : (box27686_29_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_29_gram199_run0 := by decide +kernel

private theorem box27686_29_gram199_run : box27686_29_gram195_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_29_gram199_run0 :=
  box27686_29_gram199_run0_eq

private def box27686_29_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram199_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram199_left : Option (Grid 12) := box27686_29_gram199_leftRows.map Grid.ofRows
private theorem box27686_29_gram199_left_eq : splitChild? row27686Orientation.signs box27686_29_gram199_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram199_left := by decide +kernel

private def box27686_29_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram199_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram199_right : Option (Grid 12) := box27686_29_gram199_rightRows.map Grid.ofRows
private theorem box27686_29_gram199_right_eq : splitChild? row27686Orientation.signs box27686_29_gram199_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram199_right := by decide +kernel

private def box27686_29_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram199_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a940984084a787938493a9839073a341a04140319870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram200_run0 : Option (Grid 12) := box27686_29_gram200_run0Rows.map Grid.ofRows
private theorem box27686_29_gram200_run0_eq : (box27686_29_gram199_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a940984084a787938493a9839073a341a04140319870974087a38073a471a37143717031)) = box27686_29_gram200_run0 := by decide +kernel

private theorem box27686_29_gram200_run : box27686_29_gram199_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a940984084a787938493a9839073a341a04140319870974087a38073a471a37143717031) = box27686_29_gram200_run0 :=
  box27686_29_gram200_run0_eq

def box27686_29_gram200 : Tree 12 := .close 22 0xa094a983a341a490a940984084a787938493a9839073a341a04140319870974087a38073a471a37143717031
private theorem box27686_29_gram200_checked : box27686_29_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram200_run (by decide +kernel)

private def box27686_29_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram199_right.bind (run row27686Orientation.signs 32 0xb173b3a9b7a8b7838173ba81a940b3a9b1988793b1939073a9409740b3a9b39897a3a983987391739073a9409840974087a380738471a341a041403184a787a38793849375a19871a471a37143717031))).map Grid.toRows)
private def box27686_29_gram201_run0 : Option (Grid 12) := box27686_29_gram201_run0Rows.map Grid.ofRows
private theorem box27686_29_gram201_run0_eq : (box27686_29_gram199_right.bind (run row27686Orientation.signs 32 0xb173b3a9b7a8b7838173ba81a940b3a9b1988793b1939073a9409740b3a9b39897a3a983987391739073a9409840974087a380738471a341a041403184a787a38793849375a19871a471a37143717031)) = box27686_29_gram201_run0 := by decide +kernel

private def box27686_29_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram201_run0.bind (run row27686Orientation.signs 8 0xb173b3a9b7a8b7838173ba81a940b3a9))).map Grid.toRows)
private def box27686_29_gram201_run32 : Option (Grid 12) := box27686_29_gram201_run32Rows.map Grid.ofRows
private theorem box27686_29_gram201_run32_eq : (box27686_29_gram201_run0.bind (run row27686Orientation.signs 8 0xb173b3a9b7a8b7838173ba81a940b3a9)) = box27686_29_gram201_run32 := by decide +kernel

private theorem box27686_29_gram201_run : box27686_29_gram199_right.bind (run row27686Orientation.signs 40 0xb173b3a9b7a8b7838173ba81a940b3a9b1988793b1939073a9409740b3a9b39897a3a983987391739073a9409840974087a380738471a341a041403184a787a38793849375a19871a471a37143717031) = box27686_29_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb173b3a9b7a8b7838173ba81a940b3a9b1988793b1939073a9409740b3a9b39897a3a983987391739073a9409840974087a380738471a341a041403184a787a38793849375a19871a471a37143717031 box27686_29_gram201_run0_eq (box27686_29_gram201_run32_eq)

private def box27686_29_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram201_run32 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram201_left : Option (Grid 12) := box27686_29_gram201_leftRows.map Grid.ofRows
private theorem box27686_29_gram201_left_eq : splitChild? row27686Orientation.signs box27686_29_gram201_run32 0 0 3 7 (-7985284099849) false = box27686_29_gram201_left := by decide +kernel

private def box27686_29_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram201_run32 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram201_right : Option (Grid 12) := box27686_29_gram201_rightRows.map Grid.ofRows
private theorem box27686_29_gram201_right_eq : splitChild? row27686Orientation.signs box27686_29_gram201_run32 0 0 3 7 (-7985284099849) true = box27686_29_gram201_right := by decide +kernel

private def box27686_29_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram201_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b265ba739873b573b2735273b732a341a4903270a9409740b3a9b7a8b26587a38793a983b5735273a0739073ba81a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram202_run0 : Option (Grid 12) := box27686_29_gram202_run0Rows.map Grid.ofRows
private theorem box27686_29_gram202_run0_eq : (box27686_29_gram201_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b265ba739873b573b2735273b732a341a4903270a9409740b3a9b7a8b26587a38793a983b5735273a0739073ba81a3715371437170313270)) = box27686_29_gram202_run0 := by decide +kernel

private def box27686_29_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram202_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b732b3a9))).map Grid.toRows)
private def box27686_29_gram202_run32 : Option (Grid 12) := box27686_29_gram202_run32Rows.map Grid.ofRows
private theorem box27686_29_gram202_run32_eq : (box27686_29_gram202_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b732b3a9)) = box27686_29_gram202_run32 := by decide +kernel

private theorem box27686_29_gram202_run : box27686_29_gram201_left.bind (run row27686Orientation.signs 38 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b265ba739873b573b2735273b732a341a4903270a9409740b3a9b7a8b26587a38793a983b5735273a0739073ba81a3715371437170313270) = box27686_29_gram202_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b265ba739873b573b2735273b732a341a4903270a9409740b3a9b7a8b26587a38793a983b5735273a0739073ba81a3715371437170313270 box27686_29_gram202_run0_eq (box27686_29_gram202_run32_eq)

def box27686_29_gram202 : Tree 12 := .close 38 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b265ba739873b573b2735273b732a341a4903270a9409740b3a9b7a8b26587a38793a983b5735273a0739073ba81a3715371437170313270
private theorem box27686_29_gram202_checked : box27686_29_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram202_run (by decide +kernel)

private def box27686_29_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram201_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573b273a2735273917381732173a0738073b732a3414031a4903270a9409740b3a9b7a8b26597a387a38793a983b5735273a0739073ba81a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram203_run0 : Option (Grid 12) := box27686_29_gram203_run0Rows.map Grid.ofRows
private theorem box27686_29_gram203_run0_eq : (box27686_29_gram201_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573b273a2735273917381732173a0738073b732a3414031a4903270a9409740b3a9b7a8b26597a387a38793a983b5735273a0739073ba81a3715371437170313270)) = box27686_29_gram203_run0 := by decide +kernel

private def box27686_29_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram203_run0.bind (run row27686Orientation.signs 27 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573))).map Grid.toRows)
private def box27686_29_gram203_run32 : Option (Grid 12) := box27686_29_gram203_run32Rows.map Grid.ofRows
private theorem box27686_29_gram203_run32_eq : (box27686_29_gram203_run0.bind (run row27686Orientation.signs 27 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573)) = box27686_29_gram203_run32 := by decide +kernel

private theorem box27686_29_gram203_run : box27686_29_gram201_right.bind (run row27686Orientation.signs 59 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573b273a2735273917381732173a0738073b732a3414031a4903270a9409740b3a9b7a8b26597a387a38793a983b5735273a0739073ba81a3715371437170313270) = box27686_29_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573b273a2735273917381732173a0738073b732a3414031a4903270a9409740b3a9b7a8b26597a387a38793a983b5735273a0739073ba81a3715371437170313270 box27686_29_gram203_run0_eq (box27686_29_gram203_run32_eq)

def box27686_29_gram203 : Tree 12 := .close 59 0xb25353b2b562b352b281b57182a032a0b1a9a9b8b7a8b3a8ba98b198a38752b6b1a5b265a094917497a387a38793a983ba739873b573b273a2735273917381732173a0738073b732a3414031a4903270a9409740b3a9b7a8b26597a387a38793a983b5735273a0739073ba81a3715371437170313270
private theorem box27686_29_gram203_checked : box27686_29_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram203_run (by decide +kernel)

def box27686_29_gram201 : Tree 12 := .split 40 0xb173b3a9b7a8b7838173ba81a940b3a9b1988793b1939073a9409740b3a9b39897a3a983987391739073a9409840974087a380738471a341a041403184a787a38793849375a19871a471a37143717031 3 7 (-7985284099849) box27686_29_gram202 box27686_29_gram203
private theorem box27686_29_gram201_checked : box27686_29_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram201_run box27686_29_gram201_left_eq box27686_29_gram201_right_eq box27686_29_gram202_checked box27686_29_gram203_checked

def box27686_29_gram199 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129423223934984) box27686_29_gram200 box27686_29_gram201
private theorem box27686_29_gram199_checked : box27686_29_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram199_run box27686_29_gram199_left_eq box27686_29_gram199_right_eq box27686_29_gram200_checked box27686_29_gram201_checked

def box27686_29_gram195 : Tree 12 := .split 6 0x917397409073974050737031 1 10 (130578416770589) box27686_29_gram196 box27686_29_gram199
private theorem box27686_29_gram195_checked : box27686_29_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram195_run box27686_29_gram195_left_eq box27686_29_gram195_right_eq box27686_29_gram196_checked box27686_29_gram199_checked

def box27686_29_gram185 : Tree 12 := .split 3 0x974191434371 3 7 (-13858654528021) box27686_29_gram186 box27686_29_gram195
private theorem box27686_29_gram185_checked : box27686_29_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram185_run box27686_29_gram185_left_eq box27686_29_gram185_right_eq box27686_29_gram186_checked box27686_29_gram195_checked

def box27686_29_gram173 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139518174666795) box27686_29_gram174 box27686_29_gram185
theorem box27686_29_gram173_checked : box27686_29_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram173_run box27686_29_gram173_left_eq box27686_29_gram173_right_eq box27686_29_gram174_checked box27686_29_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
