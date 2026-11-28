module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram168_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_25_gram169_run0 : Option (Grid 12) := box27686_25_gram169_run0Rows.map Grid.ofRows
private theorem box27686_25_gram169_run0_eq : (box27686_25_gram168_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_25_gram169_run0 := by decide +kernel

private theorem box27686_25_gram169_run : box27686_25_gram168_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_25_gram169_run0 :=
  box27686_25_gram169_run0_eq

private def box27686_25_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram169_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram169_left : Option (Grid 12) := box27686_25_gram169_leftRows.map Grid.ofRows
private theorem box27686_25_gram169_left_eq : splitChild? row27686Orientation.signs box27686_25_gram169_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram169_left := by decide +kernel

private def box27686_25_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram169_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram169_right : Option (Grid 12) := box27686_25_gram169_rightRows.map Grid.ofRows
private theorem box27686_25_gram169_right_eq : splitChild? row27686Orientation.signs box27686_25_gram169_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram169_right := by decide +kernel

private def box27686_25_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram169_left.bind (run row27686Orientation.signs 8 0xa341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_25_gram170_run0 : Option (Grid 12) := box27686_25_gram170_run0Rows.map Grid.ofRows
private theorem box27686_25_gram170_run0_eq : (box27686_25_gram169_left.bind (run row27686Orientation.signs 8 0xa341a04140319740a471437197417031)) = box27686_25_gram170_run0 := by decide +kernel

private theorem box27686_25_gram170_run : box27686_25_gram169_left.bind (run row27686Orientation.signs 8 0xa341a04140319740a471437197417031) = box27686_25_gram170_run0 :=
  box27686_25_gram170_run0_eq

private def box27686_25_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram170_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram170_left : Option (Grid 12) := box27686_25_gram170_leftRows.map Grid.ofRows
private theorem box27686_25_gram170_left_eq : splitChild? row27686Orientation.signs box27686_25_gram170_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram170_left := by decide +kernel

private def box27686_25_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram170_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram170_right : Option (Grid 12) := box27686_25_gram170_rightRows.map Grid.ofRows
private theorem box27686_25_gram170_right_eq : splitChild? row27686Orientation.signs box27686_25_gram170_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram170_right := by decide +kernel

private def box27686_25_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram170_left.bind (run row27686Orientation.signs 11 0x9870974087a380a39073809197409173507343717031))).map Grid.toRows)
private def box27686_25_gram171_run0 : Option (Grid 12) := box27686_25_gram171_run0Rows.map Grid.ofRows
private theorem box27686_25_gram171_run0_eq : (box27686_25_gram170_left.bind (run row27686Orientation.signs 11 0x9870974087a380a39073809197409173507343717031)) = box27686_25_gram171_run0 := by decide +kernel

private theorem box27686_25_gram171_run : box27686_25_gram170_left.bind (run row27686Orientation.signs 11 0x9870974087a380a39073809197409173507343717031) = box27686_25_gram171_run0 :=
  box27686_25_gram171_run0_eq

private def box27686_25_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram171_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram171_left : Option (Grid 12) := box27686_25_gram171_leftRows.map Grid.ofRows
private theorem box27686_25_gram171_left_eq : splitChild? row27686Orientation.signs box27686_25_gram171_run0 0 0 1 10 (129203739988456) false = box27686_25_gram171_left := by decide +kernel

private def box27686_25_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram171_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram171_right : Option (Grid 12) := box27686_25_gram171_rightRows.map Grid.ofRows
private theorem box27686_25_gram171_right_eq : splitChild? row27686Orientation.signs box27686_25_gram171_run0 0 0 1 10 (129203739988456) true = box27686_25_gram171_right := by decide +kernel

private def box27686_25_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram171_left.bind (run row27686Orientation.signs 15 0xa09790a4a09497a3a983a341a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_25_gram172_run0 : Option (Grid 12) := box27686_25_gram172_run0Rows.map Grid.ofRows
private theorem box27686_25_gram172_run0_eq : (box27686_25_gram171_left.bind (run row27686Orientation.signs 15 0xa09790a4a09497a3a983a341a4909870a94087a380a3a983a471a051a341)) = box27686_25_gram172_run0 := by decide +kernel

private theorem box27686_25_gram172_run : box27686_25_gram171_left.bind (run row27686Orientation.signs 15 0xa09790a4a09497a3a983a341a4909870a94087a380a3a983a471a051a341) = box27686_25_gram172_run0 :=
  box27686_25_gram172_run0_eq

def box27686_25_gram172 : Tree 12 := .close 15 0xa09790a4a09497a3a983a341a4909870a94087a380a3a983a471a051a341
private theorem box27686_25_gram172_checked : box27686_25_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram172_run (by decide +kernel)

private def box27686_25_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram171_right.bind (run row27686Orientation.signs 26 0x73a88793a341a49073a8a983a341a4908793a983a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_25_gram173_run0 : Option (Grid 12) := box27686_25_gram173_run0Rows.map Grid.ofRows
private theorem box27686_25_gram173_run0_eq : (box27686_25_gram171_right.bind (run row27686Orientation.signs 26 0x73a88793a341a49073a8a983a341a4908793a983a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041)) = box27686_25_gram173_run0 := by decide +kernel

private theorem box27686_25_gram173_run : box27686_25_gram171_right.bind (run row27686Orientation.signs 26 0x73a88793a341a49073a8a983a341a4908793a983a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041) = box27686_25_gram173_run0 :=
  box27686_25_gram173_run0_eq

def box27686_25_gram173 : Tree 12 := .close 26 0x73a88793a341a49073a8a983a341a4908793a983a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041
private theorem box27686_25_gram173_checked : box27686_25_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram173_run (by decide +kernel)

def box27686_25_gram171 : Tree 12 := .split 11 0x9870974087a380a39073809197409173507343717031 1 10 (129203739988456) box27686_25_gram172 box27686_25_gram173
private theorem box27686_25_gram171_checked : box27686_25_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram171_run box27686_25_gram171_left_eq box27686_25_gram171_right_eq box27686_25_gram172_checked box27686_25_gram173_checked

private def box27686_25_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram170_right.bind (run row27686Orientation.signs 10 0x98708793987090738073974087a3907350737031))).map Grid.toRows)
private def box27686_25_gram174_run0 : Option (Grid 12) := box27686_25_gram174_run0Rows.map Grid.ofRows
private theorem box27686_25_gram174_run0_eq : (box27686_25_gram170_right.bind (run row27686Orientation.signs 10 0x98708793987090738073974087a3907350737031)) = box27686_25_gram174_run0 := by decide +kernel

private theorem box27686_25_gram174_run : box27686_25_gram170_right.bind (run row27686Orientation.signs 10 0x98708793987090738073974087a3907350737031) = box27686_25_gram174_run0 :=
  box27686_25_gram174_run0_eq

private def box27686_25_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram174_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram174_left : Option (Grid 12) := box27686_25_gram174_leftRows.map Grid.ofRows
private theorem box27686_25_gram174_left_eq : splitChild? row27686Orientation.signs box27686_25_gram174_run0 0 0 1 10 (129203739988456) false = box27686_25_gram174_left := by decide +kernel

private def box27686_25_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram174_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram174_right : Option (Grid 12) := box27686_25_gram174_rightRows.map Grid.ofRows
private theorem box27686_25_gram174_right_eq : splitChild? row27686Orientation.signs box27686_25_gram174_run0 0 0 1 10 (129203739988456) true = box27686_25_gram174_right := by decide +kernel

private def box27686_25_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram174_left.bind (run row27686Orientation.signs 22 0xa9839873a34197a0a4909870a94087a38793a9838073a341a041a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_25_gram175_run0 : Option (Grid 12) := box27686_25_gram175_run0Rows.map Grid.ofRows
private theorem box27686_25_gram175_run0_eq : (box27686_25_gram174_left.bind (run row27686Orientation.signs 22 0xa9839873a34197a0a4909870a94087a38793a9838073a341a041a4909870a94087a380a3a983a471a051a341)) = box27686_25_gram175_run0 := by decide +kernel

private theorem box27686_25_gram175_run : box27686_25_gram174_left.bind (run row27686Orientation.signs 22 0xa9839873a34197a0a4909870a94087a38793a9838073a341a041a4909870a94087a380a3a983a471a051a341) = box27686_25_gram175_run0 :=
  box27686_25_gram175_run0_eq

def box27686_25_gram175 : Tree 12 := .close 22 0xa9839873a34197a0a4909870a94087a38793a9838073a341a041a4909870a94087a380a3a983a471a051a341
private theorem box27686_25_gram175_checked : box27686_25_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram175_run (by decide +kernel)

private def box27686_25_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram174_right.bind (run row27686Orientation.signs 14 0x879380739870879387a3a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_25_gram176_run0 : Option (Grid 12) := box27686_25_gram176_run0Rows.map Grid.ofRows
private theorem box27686_25_gram176_run0_eq : (box27686_25_gram174_right.bind (run row27686Orientation.signs 14 0x879380739870879387a3a341a041987087a380a3a471a051a341a041)) = box27686_25_gram176_run0 := by decide +kernel

private theorem box27686_25_gram176_run : box27686_25_gram174_right.bind (run row27686Orientation.signs 14 0x879380739870879387a3a341a041987087a380a3a471a051a341a041) = box27686_25_gram176_run0 :=
  box27686_25_gram176_run0_eq

private def box27686_25_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram176_run0 0 0 1 7 (-150393653584589) false).map Grid.toRows)
private def box27686_25_gram176_left : Option (Grid 12) := box27686_25_gram176_leftRows.map Grid.ofRows
private theorem box27686_25_gram176_left_eq : splitChild? row27686Orientation.signs box27686_25_gram176_run0 0 0 1 7 (-150393653584589) false = box27686_25_gram176_left := by decide +kernel

private def box27686_25_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram176_run0 0 0 1 7 (-150393653584589) true).map Grid.toRows)
private def box27686_25_gram176_right : Option (Grid 12) := box27686_25_gram176_rightRows.map Grid.ofRows
private theorem box27686_25_gram176_right_eq : splitChild? row27686Orientation.signs box27686_25_gram176_run0 0 0 1 7 (-150393653584589) true = box27686_25_gram176_right := by decide +kernel

private def box27686_25_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram176_left.bind (run row27686Orientation.signs 9 0x80a7a0948793a9838073a471a37170319870))).map Grid.toRows)
private def box27686_25_gram177_run0 : Option (Grid 12) := box27686_25_gram177_run0Rows.map Grid.ofRows
private theorem box27686_25_gram177_run0_eq : (box27686_25_gram176_left.bind (run row27686Orientation.signs 9 0x80a7a0948793a9838073a471a37170319870)) = box27686_25_gram177_run0 := by decide +kernel

private theorem box27686_25_gram177_run : box27686_25_gram176_left.bind (run row27686Orientation.signs 9 0x80a7a0948793a9838073a471a37170319870) = box27686_25_gram177_run0 :=
  box27686_25_gram177_run0_eq

def box27686_25_gram177 : Tree 12 := .close 9 0x80a7a0948793a9838073a471a37170319870
private theorem box27686_25_gram177_checked : box27686_25_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram176_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram177_run (by decide +kernel)

private def box27686_25_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram176_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a471a37170319870))).map Grid.toRows)
private def box27686_25_gram178_run0 : Option (Grid 12) := box27686_25_gram178_run0Rows.map Grid.ofRows
private theorem box27686_25_gram178_run0_eq : (box27686_25_gram176_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a471a37170319870)) = box27686_25_gram178_run0 := by decide +kernel

private theorem box27686_25_gram178_run : box27686_25_gram176_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a471a37170319870) = box27686_25_gram178_run0 :=
  box27686_25_gram178_run0_eq

def box27686_25_gram178 : Tree 12 := .close 8 0xa09790a4a094a983a471a37170319870
private theorem box27686_25_gram178_checked : box27686_25_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram176_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram178_run (by decide +kernel)

def box27686_25_gram176 : Tree 12 := .split 14 0x879380739870879387a3a341a041987087a380a3a471a051a341a041 1 7 (-150393653584589) box27686_25_gram177 box27686_25_gram178
private theorem box27686_25_gram176_checked : box27686_25_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram176_run box27686_25_gram176_left_eq box27686_25_gram176_right_eq box27686_25_gram177_checked box27686_25_gram178_checked

def box27686_25_gram174 : Tree 12 := .split 10 0x98708793987090738073974087a3907350737031 1 10 (129203739988456) box27686_25_gram175 box27686_25_gram176
private theorem box27686_25_gram174_checked : box27686_25_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram174_run box27686_25_gram174_left_eq box27686_25_gram174_right_eq box27686_25_gram175_checked box27686_25_gram176_checked

def box27686_25_gram170 : Tree 12 := .split 8 0xa341a04140319740a471437197417031 3 7 (-15735491598025) box27686_25_gram171 box27686_25_gram174
private theorem box27686_25_gram170_checked : box27686_25_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram170_run box27686_25_gram170_left_eq box27686_25_gram170_right_eq box27686_25_gram171_checked box27686_25_gram174_checked

private def box27686_25_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram169_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371))).map Grid.toRows)
private def box27686_25_gram179_run0 : Option (Grid 12) := box27686_25_gram179_run0Rows.map Grid.ofRows
private theorem box27686_25_gram179_run0_eq : (box27686_25_gram169_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371)) = box27686_25_gram179_run0 := by decide +kernel

private theorem box27686_25_gram179_run : box27686_25_gram169_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371) = box27686_25_gram179_run0 :=
  box27686_25_gram179_run0_eq

private def box27686_25_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram179_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram179_left : Option (Grid 12) := box27686_25_gram179_leftRows.map Grid.ofRows
private theorem box27686_25_gram179_left_eq : splitChild? row27686Orientation.signs box27686_25_gram179_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram179_left := by decide +kernel

private def box27686_25_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram179_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram179_right : Option (Grid 12) := box27686_25_gram179_rightRows.map Grid.ofRows
private theorem box27686_25_gram179_right_eq : splitChild? row27686Orientation.signs box27686_25_gram179_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram179_right := by decide +kernel

private def box27686_25_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram179_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031))).map Grid.toRows)
private def box27686_25_gram180_run0 : Option (Grid 12) := box27686_25_gram180_run0Rows.map Grid.ofRows
private theorem box27686_25_gram180_run0_eq : (box27686_25_gram179_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031)) = box27686_25_gram180_run0 := by decide +kernel

private theorem box27686_25_gram180_run : box27686_25_gram179_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031) = box27686_25_gram180_run0 :=
  box27686_25_gram180_run0_eq

private def box27686_25_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram180_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram180_left : Option (Grid 12) := box27686_25_gram180_leftRows.map Grid.ofRows
private theorem box27686_25_gram180_left_eq : splitChild? row27686Orientation.signs box27686_25_gram180_run0 0 0 1 10 (129203739988456) false = box27686_25_gram180_left := by decide +kernel

private def box27686_25_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram180_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram180_right : Option (Grid 12) := box27686_25_gram180_rightRows.map Grid.ofRows
private theorem box27686_25_gram180_right_eq : splitChild? row27686Orientation.signs box27686_25_gram180_run0 0 0 1 10 (129203739988456) true = box27686_25_gram180_right := by decide +kernel

private def box27686_25_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram180_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a9839873a3417031a49073a88793a9839073a091a341a490984097a38493a98390738471a341a490984084a797a387a380a387938493a98380919871a341a041a94087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram181_run0 : Option (Grid 12) := box27686_25_gram181_run0Rows.map Grid.ofRows
private theorem box27686_25_gram181_run0_eq : (box27686_25_gram180_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a9839873a3417031a49073a88793a9839073a091a341a490984097a38493a98390738471a341a490984084a797a387a380a387938493a98380919871a341a041a94087a3a471a051a341)) = box27686_25_gram181_run0 := by decide +kernel

private def box27686_25_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram181_run0.bind (run row27686Orientation.signs 10 0x30a7a387a09487a38793a9839873a3417031a490))).map Grid.toRows)
private def box27686_25_gram181_run32 : Option (Grid 12) := box27686_25_gram181_run32Rows.map Grid.ofRows
private theorem box27686_25_gram181_run32_eq : (box27686_25_gram181_run0.bind (run row27686Orientation.signs 10 0x30a7a387a09487a38793a9839873a3417031a490)) = box27686_25_gram181_run32 := by decide +kernel

private theorem box27686_25_gram181_run : box27686_25_gram180_left.bind (run row27686Orientation.signs 42 0x30a7a387a09487a38793a9839873a3417031a49073a88793a9839073a091a341a490984097a38493a98390738471a341a490984084a797a387a380a387938493a98380919871a341a041a94087a3a471a051a341) = box27686_25_gram181_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x30a7a387a09487a38793a9839873a3417031a49073a88793a9839073a091a341a490984097a38493a98390738471a341a490984084a797a387a380a387938493a98380919871a341a041a94087a3a471a051a341 box27686_25_gram181_run0_eq (box27686_25_gram181_run32_eq)

def box27686_25_gram181 : Tree 12 := .close 42 0x30a7a387a09487a38793a9839873a3417031a49073a88793a9839073a091a341a490984097a38493a98390738471a341a490984084a797a387a380a387938493a98380919871a341a041a94087a3a471a051a341
private theorem box27686_25_gram181_checked : box27686_25_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram181_run (by decide +kernel)

private def box27686_25_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram180_right.bind (run row27686Orientation.signs 18 0x9840849398408471a94084a787a380a38793849380919871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram182_run0 : Option (Grid 12) := box27686_25_gram182_run0Rows.map Grid.ofRows
private theorem box27686_25_gram182_run0_eq : (box27686_25_gram180_right.bind (run row27686Orientation.signs 18 0x9840849398408471a94084a787a380a38793849380919871a341a04187a3a471a051a341)) = box27686_25_gram182_run0 := by decide +kernel

private theorem box27686_25_gram182_run : box27686_25_gram180_right.bind (run row27686Orientation.signs 18 0x9840849398408471a94084a787a380a38793849380919871a341a04187a3a471a051a341) = box27686_25_gram182_run0 :=
  box27686_25_gram182_run0_eq

private def box27686_25_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram182_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram182_left : Option (Grid 12) := box27686_25_gram182_leftRows.map Grid.ofRows
private theorem box27686_25_gram182_left_eq : splitChild? row27686Orientation.signs box27686_25_gram182_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram182_left := by decide +kernel

private def box27686_25_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram182_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram182_right : Option (Grid 12) := box27686_25_gram182_rightRows.map Grid.ofRows
private theorem box27686_25_gram182_right_eq : splitChild? row27686Orientation.signs box27686_25_gram182_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram182_right := by decide +kernel

private def box27686_25_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram182_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909840a9839073a4718471a37143717031))).map Grid.toRows)
private def box27686_25_gram183_run0 : Option (Grid 12) := box27686_25_gram183_run0Rows.map Grid.ofRows
private theorem box27686_25_gram183_run0_eq : (box27686_25_gram182_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909840a9839073a4718471a37143717031)) = box27686_25_gram183_run0 := by decide +kernel

private theorem box27686_25_gram183_run : box27686_25_gram182_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909840a9839073a4718471a37143717031) = box27686_25_gram183_run0 :=
  box27686_25_gram183_run0_eq

def box27686_25_gram183 : Tree 12 := .close 13 0xa094a983a341a041a4909840a9839073a4718471a37143717031
private theorem box27686_25_gram183_checked : box27686_25_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram183_run (by decide +kernel)

private def box27686_25_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram182_right.bind (run row27686Orientation.signs 29 0xa094a983a371a341a49073a88793a983a341a041a490974073a88793a9839073a341a04140319840974097a3a9839073a4718471a37143717031))).map Grid.toRows)
private def box27686_25_gram184_run0 : Option (Grid 12) := box27686_25_gram184_run0Rows.map Grid.ofRows
private theorem box27686_25_gram184_run0_eq : (box27686_25_gram182_right.bind (run row27686Orientation.signs 29 0xa094a983a371a341a49073a88793a983a341a041a490974073a88793a9839073a341a04140319840974097a3a9839073a4718471a37143717031)) = box27686_25_gram184_run0 := by decide +kernel

private theorem box27686_25_gram184_run : box27686_25_gram182_right.bind (run row27686Orientation.signs 29 0xa094a983a371a341a49073a88793a983a341a041a490974073a88793a9839073a341a04140319840974097a3a9839073a4718471a37143717031) = box27686_25_gram184_run0 :=
  box27686_25_gram184_run0_eq

def box27686_25_gram184 : Tree 12 := .close 29 0xa094a983a371a341a49073a88793a983a341a041a490974073a88793a9839073a341a04140319840974097a3a9839073a4718471a37143717031
private theorem box27686_25_gram184_checked : box27686_25_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram184_run (by decide +kernel)

def box27686_25_gram182 : Tree 12 := .split 18 0x9840849398408471a94084a787a380a38793849380919871a341a04187a3a471a051a341 1 7 (-128706395954769) box27686_25_gram183 box27686_25_gram184
private theorem box27686_25_gram182_checked : box27686_25_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram182_run box27686_25_gram182_left_eq box27686_25_gram182_right_eq box27686_25_gram183_checked box27686_25_gram184_checked

def box27686_25_gram180 : Tree 12 := .split 8 0x97409140917390734031974043717031 1 10 (129203739988456) box27686_25_gram181 box27686_25_gram182
private theorem box27686_25_gram180_checked : box27686_25_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram180_run box27686_25_gram180_left_eq box27686_25_gram180_right_eq box27686_25_gram181_checked box27686_25_gram182_checked

private def box27686_25_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram179_right.bind (run row27686Orientation.signs 5 0x80919073917397407031))).map Grid.toRows)
private def box27686_25_gram185_run0 : Option (Grid 12) := box27686_25_gram185_run0Rows.map Grid.ofRows
private theorem box27686_25_gram185_run0_eq : (box27686_25_gram179_right.bind (run row27686Orientation.signs 5 0x80919073917397407031)) = box27686_25_gram185_run0 := by decide +kernel

private theorem box27686_25_gram185_run : box27686_25_gram179_right.bind (run row27686Orientation.signs 5 0x80919073917397407031) = box27686_25_gram185_run0 :=
  box27686_25_gram185_run0_eq

private def box27686_25_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram185_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram185_left : Option (Grid 12) := box27686_25_gram185_leftRows.map Grid.ofRows
private theorem box27686_25_gram185_left_eq : splitChild? row27686Orientation.signs box27686_25_gram185_run0 0 0 1 10 (129203739988456) false = box27686_25_gram185_left := by decide +kernel

private def box27686_25_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram185_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram185_right : Option (Grid 12) := box27686_25_gram185_rightRows.map Grid.ofRows
private theorem box27686_25_gram185_right_eq : splitChild? row27686Orientation.signs box27686_25_gram185_run0 0 0 1 10 (129203739988456) true = box27686_25_gram185_right := by decide +kernel

private def box27686_25_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram185_left.bind (run row27686Orientation.signs 32 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a49087a3a9839073a341a4909840974097a38493a983a341a49098408493a9838471984084a787938493984084a78793849398708073a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_25_gram186_run0 : Option (Grid 12) := box27686_25_gram186_run0Rows.map Grid.ofRows
private theorem box27686_25_gram186_run0_eq : (box27686_25_gram185_left.bind (run row27686Orientation.signs 32 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a49087a3a9839073a341a4909840974097a38493a983a341a49098408493a9838471984084a787938493984084a78793849398708073a94087a3a341a041a471a051)) = box27686_25_gram186_run0 := by decide +kernel

private def box27686_25_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram186_run0.bind (run row27686Orientation.signs 15 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a490))).map Grid.toRows)
private def box27686_25_gram186_run32 : Option (Grid 12) := box27686_25_gram186_run32Rows.map Grid.ofRows
private theorem box27686_25_gram186_run32_eq : (box27686_25_gram186_run0.bind (run row27686Orientation.signs 15 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a490)) = box27686_25_gram186_run32 := by decide +kernel

private theorem box27686_25_gram186_run : box27686_25_gram185_left.bind (run row27686Orientation.signs 47 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a49087a3a9839073a341a4909840974097a38493a983a341a49098408493a9838471984084a787938493984084a78793849398708073a94087a3a341a041a471a051) = box27686_25_gram186_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a49087a3a9839073a341a4909840974097a38493a983a341a49098408493a9838471984084a787938493984084a78793849398708073a94087a3a341a041a471a051 box27686_25_gram186_run0_eq (box27686_25_gram186_run32_eq)

def box27686_25_gram186 : Tree 12 := .close 47 0xa083a073a3417031a490a37073a880a790a4a0948793a9839873a341a49087a3a9839073a341a4909840974097a38493a983a341a49098408493a9838471984084a787938493984084a78793849398708073a94087a3a341a041a471a051
private theorem box27686_25_gram186_checked : box27686_25_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram186_run (by decide +kernel)

private def box27686_25_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram185_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_25_gram187_run0 : Option (Grid 12) := box27686_25_gram187_run0Rows.map Grid.ofRows
private theorem box27686_25_gram187_run0_eq : (box27686_25_gram185_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_25_gram187_run0 := by decide +kernel

private theorem box27686_25_gram187_run : box27686_25_gram185_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_25_gram187_run0 :=
  box27686_25_gram187_run0_eq

private def box27686_25_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram187_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram187_left : Option (Grid 12) := box27686_25_gram187_leftRows.map Grid.ofRows
private theorem box27686_25_gram187_left_eq : splitChild? row27686Orientation.signs box27686_25_gram187_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram187_left := by decide +kernel

private def box27686_25_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram187_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram187_right : Option (Grid 12) := box27686_25_gram187_rightRows.map Grid.ofRows
private theorem box27686_25_gram187_right_eq : splitChild? row27686Orientation.signs box27686_25_gram187_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram187_right := by decide +kernel

private def box27686_25_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram187_left.bind (run row27686Orientation.signs 17 0x90a790a4a094a9839873a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_25_gram188_run0 : Option (Grid 12) := box27686_25_gram188_run0Rows.map Grid.ofRows
private theorem box27686_25_gram188_run0_eq : (box27686_25_gram187_left.bind (run row27686Orientation.signs 17 0x90a790a4a094a9839873a341a04140319870974087a390738073a471a37143717031)) = box27686_25_gram188_run0 := by decide +kernel

private theorem box27686_25_gram188_run : box27686_25_gram187_left.bind (run row27686Orientation.signs 17 0x90a790a4a094a9839873a341a04140319870974087a390738073a471a37143717031) = box27686_25_gram188_run0 :=
  box27686_25_gram188_run0_eq

def box27686_25_gram188 : Tree 12 := .close 17 0x90a790a4a094a9839873a341a04140319870974087a390738073a471a37143717031
private theorem box27686_25_gram188_checked : box27686_25_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram188_run (by decide +kernel)

private def box27686_25_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram187_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a7b79497a387a387938493a983527380735371a341a04140313270a940974075a19871a471a37143717031))).map Grid.toRows)
private def box27686_25_gram189_run0 : Option (Grid 12) := box27686_25_gram189_run0Rows.map Grid.ofRows
private theorem box27686_25_gram189_run0_eq : (box27686_25_gram187_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a7b79497a387a387938493a983527380735371a341a04140313270a940974075a19871a471a37143717031)) = box27686_25_gram189_run0 := by decide +kernel

private def box27686_25_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram189_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b398))).map Grid.toRows)
private def box27686_25_gram189_run32 : Option (Grid 12) := box27686_25_gram189_run32Rows.map Grid.ofRows
private theorem box27686_25_gram189_run32_eq : (box27686_25_gram189_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b398)) = box27686_25_gram189_run32 := by decide +kernel

private def box27686_25_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram189_run32.bind (run row27686Orientation.signs 19 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490))).map Grid.toRows)
private def box27686_25_gram189_run64 : Option (Grid 12) := box27686_25_gram189_run64Rows.map Grid.ofRows
private theorem box27686_25_gram189_run64_eq : (box27686_25_gram189_run32.bind (run row27686Orientation.signs 19 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490)) = box27686_25_gram189_run64 := by decide +kernel

private theorem box27686_25_gram189_run : box27686_25_gram187_right.bind (run row27686Orientation.signs 83 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a7b79497a387a387938493a983527380735371a341a04140313270a940974075a19871a471a37143717031) = box27686_25_gram189_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a7b79497a387a387938493a983527380735371a341a04140313270a940974075a19871a471a37143717031 box27686_25_gram189_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b398 box27686_25_gram189_run32_eq (box27686_25_gram189_run64_eq))

def box27686_25_gram189 : Tree 12 := .close 83 0xb265b573b273b753b732b3a9a9b8b7a852b6b375b26587a3ba739873b573b273b732a341a490a940b3a952b6b265b7a387a3a983ba73b573a341a041a490a940b3a9b7a8b375a983b783ba81a341a041a490a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a7b79497a387a387938493a983527380735371a341a04140313270a940974075a19871a471a37143717031
private theorem box27686_25_gram189_checked : box27686_25_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram189_run (by decide +kernel)

def box27686_25_gram187 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-128706395954769) box27686_25_gram188 box27686_25_gram189
private theorem box27686_25_gram187_checked : box27686_25_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram187_run box27686_25_gram187_left_eq box27686_25_gram187_right_eq box27686_25_gram188_checked box27686_25_gram189_checked

def box27686_25_gram185 : Tree 12 := .split 5 0x80919073917397407031 1 10 (129203739988456) box27686_25_gram186 box27686_25_gram187
private theorem box27686_25_gram185_checked : box27686_25_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram179_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram185_run box27686_25_gram185_left_eq box27686_25_gram185_right_eq box27686_25_gram186_checked box27686_25_gram187_checked

def box27686_25_gram179 : Tree 12 := .split 7 0x974150414031914354a1a4714371 3 7 (-15735491598025) box27686_25_gram180 box27686_25_gram185
private theorem box27686_25_gram179_checked : box27686_25_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram179_run box27686_25_gram179_left_eq box27686_25_gram179_right_eq box27686_25_gram180_checked box27686_25_gram185_checked

def box27686_25_gram169 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139550024769679) box27686_25_gram170 box27686_25_gram179
theorem box27686_25_gram169_checked : box27686_25_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram168_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram169_run box27686_25_gram169_left_eq box27686_25_gram169_right_eq box27686_25_gram170_checked box27686_25_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
