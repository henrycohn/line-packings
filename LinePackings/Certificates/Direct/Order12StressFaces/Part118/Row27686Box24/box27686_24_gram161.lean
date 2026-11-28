module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram160_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941))).map Grid.toRows)
private def box27686_24_gram161_run0 : Option (Grid 12) := box27686_24_gram161_run0Rows.map Grid.ofRows
private theorem box27686_24_gram161_run0_eq : (box27686_24_gram160_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941)) = box27686_24_gram161_run0 := by decide +kernel

private theorem box27686_24_gram161_run : box27686_24_gram160_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941) = box27686_24_gram161_run0 :=
  box27686_24_gram161_run0_eq

private def box27686_24_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram161_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram161_left : Option (Grid 12) := box27686_24_gram161_leftRows.map Grid.ofRows
private theorem box27686_24_gram161_left_eq : splitChild? row27686Orientation.signs box27686_24_gram161_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram161_left := by decide +kernel

private def box27686_24_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram161_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram161_right : Option (Grid 12) := box27686_24_gram161_rightRows.map Grid.ofRows
private theorem box27686_24_gram161_right_eq : splitChild? row27686Orientation.signs box27686_24_gram161_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram161_right := by decide +kernel

private def box27686_24_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram161_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031))).map Grid.toRows)
private def box27686_24_gram162_run0 : Option (Grid 12) := box27686_24_gram162_run0Rows.map Grid.ofRows
private theorem box27686_24_gram162_run0_eq : (box27686_24_gram161_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031)) = box27686_24_gram162_run0 := by decide +kernel

private theorem box27686_24_gram162_run : box27686_24_gram161_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031) = box27686_24_gram162_run0 :=
  box27686_24_gram162_run0_eq

private def box27686_24_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram162_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram162_left : Option (Grid 12) := box27686_24_gram162_leftRows.map Grid.ofRows
private theorem box27686_24_gram162_left_eq : splitChild? row27686Orientation.signs box27686_24_gram162_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram162_left := by decide +kernel

private def box27686_24_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram162_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram162_right : Option (Grid 12) := box27686_24_gram162_rightRows.map Grid.ofRows
private theorem box27686_24_gram162_right_eq : splitChild? row27686Orientation.signs box27686_24_gram162_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram162_right := by decide +kernel

private def box27686_24_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram162_left.bind (run row27686Orientation.signs 9 0x98708091974087a391739073507343717031))).map Grid.toRows)
private def box27686_24_gram163_run0 : Option (Grid 12) := box27686_24_gram163_run0Rows.map Grid.ofRows
private theorem box27686_24_gram163_run0_eq : (box27686_24_gram162_left.bind (run row27686Orientation.signs 9 0x98708091974087a391739073507343717031)) = box27686_24_gram163_run0 := by decide +kernel

private theorem box27686_24_gram163_run : box27686_24_gram162_left.bind (run row27686Orientation.signs 9 0x98708091974087a391739073507343717031) = box27686_24_gram163_run0 :=
  box27686_24_gram163_run0_eq

private def box27686_24_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram163_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram163_left : Option (Grid 12) := box27686_24_gram163_leftRows.map Grid.ofRows
private theorem box27686_24_gram163_left_eq : splitChild? row27686Orientation.signs box27686_24_gram163_run0 0 0 1 10 (128860601135484) false = box27686_24_gram163_left := by decide +kernel

private def box27686_24_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram163_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram163_right : Option (Grid 12) := box27686_24_gram163_rightRows.map Grid.ofRows
private theorem box27686_24_gram163_right_eq : splitChild? row27686Orientation.signs box27686_24_gram163_run0 0 0 1 10 (128860601135484) true = box27686_24_gram163_right := by decide +kernel

private def box27686_24_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram163_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_24_gram164_run0 : Option (Grid 12) := box27686_24_gram164_run0Rows.map Grid.ofRows
private theorem box27686_24_gram164_run0_eq : (box27686_24_gram163_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341)) = box27686_24_gram164_run0 := by decide +kernel

private theorem box27686_24_gram164_run : box27686_24_gram163_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341) = box27686_24_gram164_run0 :=
  box27686_24_gram164_run0_eq

def box27686_24_gram164 : Tree 12 := .close 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341
private theorem box27686_24_gram164_checked : box27686_24_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram163_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram164_run (by decide +kernel)

private def box27686_24_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram163_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_24_gram165_run0 : Option (Grid 12) := box27686_24_gram165_run0Rows.map Grid.ofRows
private theorem box27686_24_gram165_run0_eq : (box27686_24_gram163_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041)) = box27686_24_gram165_run0 := by decide +kernel

private theorem box27686_24_gram165_run : box27686_24_gram163_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041) = box27686_24_gram165_run0 :=
  box27686_24_gram165_run0_eq

def box27686_24_gram165 : Tree 12 := .close 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041
private theorem box27686_24_gram165_checked : box27686_24_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram165_run (by decide +kernel)

def box27686_24_gram163 : Tree 12 := .split 9 0x98708091974087a391739073507343717031 1 10 (128860601135484) box27686_24_gram164 box27686_24_gram165
private theorem box27686_24_gram163_checked : box27686_24_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram163_run box27686_24_gram163_left_eq box27686_24_gram163_right_eq box27686_24_gram164_checked box27686_24_gram165_checked

private def box27686_24_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram162_right.bind (run row27686Orientation.signs 8 0x809191739073974087a3907350737031))).map Grid.toRows)
private def box27686_24_gram166_run0 : Option (Grid 12) := box27686_24_gram166_run0Rows.map Grid.ofRows
private theorem box27686_24_gram166_run0_eq : (box27686_24_gram162_right.bind (run row27686Orientation.signs 8 0x809191739073974087a3907350737031)) = box27686_24_gram166_run0 := by decide +kernel

private theorem box27686_24_gram166_run : box27686_24_gram162_right.bind (run row27686Orientation.signs 8 0x809191739073974087a3907350737031) = box27686_24_gram166_run0 :=
  box27686_24_gram166_run0_eq

private def box27686_24_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram166_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram166_left : Option (Grid 12) := box27686_24_gram166_leftRows.map Grid.ofRows
private theorem box27686_24_gram166_left_eq : splitChild? row27686Orientation.signs box27686_24_gram166_run0 0 0 1 10 (128860601135484) false = box27686_24_gram166_left := by decide +kernel

private def box27686_24_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram166_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram166_right : Option (Grid 12) := box27686_24_gram166_rightRows.map Grid.ofRows
private theorem box27686_24_gram166_right_eq : splitChild? row27686Orientation.signs box27686_24_gram166_run0 0 0 1 10 (128860601135484) true = box27686_24_gram166_right := by decide +kernel

private def box27686_24_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram166_left.bind (run row27686Orientation.signs 13 0x73a88793a341a4909870a94087a380a3a983a471a051a3419870))).map Grid.toRows)
private def box27686_24_gram167_run0 : Option (Grid 12) := box27686_24_gram167_run0Rows.map Grid.ofRows
private theorem box27686_24_gram167_run0_eq : (box27686_24_gram166_left.bind (run row27686Orientation.signs 13 0x73a88793a341a4909870a94087a380a3a983a471a051a3419870)) = box27686_24_gram167_run0 := by decide +kernel

private theorem box27686_24_gram167_run : box27686_24_gram166_left.bind (run row27686Orientation.signs 13 0x73a88793a341a4909870a94087a380a3a983a471a051a3419870) = box27686_24_gram167_run0 :=
  box27686_24_gram167_run0_eq

def box27686_24_gram167 : Tree 12 := .close 13 0x73a88793a341a4909870a94087a380a3a983a471a051a3419870
private theorem box27686_24_gram167_checked : box27686_24_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram167_run (by decide +kernel)

private def box27686_24_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram166_right.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a073a3417031a49073a88793a983a341a490987087a3a983a341a490a983a341a4909870a9838073a341a49098708793a9838073987087a380a38793a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_24_gram168_run0 : Option (Grid 12) := box27686_24_gram168_run0Rows.map Grid.ofRows
private theorem box27686_24_gram168_run0_eq : (box27686_24_gram166_right.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a073a3417031a49073a88793a983a341a490987087a3a983a341a490a983a341a4909870a9838073a341a49098708793a9838073987087a380a38793a341a041987087a380a3a471a051a341a041)) = box27686_24_gram168_run0 := by decide +kernel

private def box27686_24_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram168_run0.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a073a3417031a49073a88793a983))).map Grid.toRows)
private def box27686_24_gram168_run32 : Option (Grid 12) := box27686_24_gram168_run32Rows.map Grid.ofRows
private theorem box27686_24_gram168_run32_eq : (box27686_24_gram168_run0.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a073a3417031a49073a88793a983)) = box27686_24_gram168_run32 := by decide +kernel

private theorem box27686_24_gram168_run : box27686_24_gram166_right.bind (run row27686Orientation.signs 43 0xa09790a4a094a983a073a3417031a49073a88793a983a341a490987087a3a983a341a490a983a341a4909870a9838073a341a49098708793a9838073987087a380a38793a341a041987087a380a3a471a051a341a041) = box27686_24_gram168_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa09790a4a094a983a073a3417031a49073a88793a983a341a490987087a3a983a341a490a983a341a4909870a9838073a341a49098708793a9838073987087a380a38793a341a041987087a380a3a471a051a341a041 box27686_24_gram168_run0_eq (box27686_24_gram168_run32_eq)

def box27686_24_gram168 : Tree 12 := .close 43 0xa09790a4a094a983a073a3417031a49073a88793a983a341a490987087a3a983a341a490a983a341a4909870a9838073a341a49098708793a9838073987087a380a38793a341a041987087a380a3a471a051a341a041
private theorem box27686_24_gram168_checked : box27686_24_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram168_run (by decide +kernel)

def box27686_24_gram166 : Tree 12 := .split 8 0x809191739073974087a3907350737031 1 10 (128860601135484) box27686_24_gram167 box27686_24_gram168
private theorem box27686_24_gram166_checked : box27686_24_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram166_run box27686_24_gram166_left_eq box27686_24_gram166_right_eq box27686_24_gram167_checked box27686_24_gram168_checked

def box27686_24_gram162 : Tree 12 := .split 8 0x974080a3a0414031a471437197417031 3 7 (-16201502563272) box27686_24_gram163 box27686_24_gram166
private theorem box27686_24_gram162_checked : box27686_24_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram162_run box27686_24_gram162_left_eq box27686_24_gram162_right_eq box27686_24_gram163_checked box27686_24_gram166_checked

private def box27686_24_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram161_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371))).map Grid.toRows)
private def box27686_24_gram169_run0 : Option (Grid 12) := box27686_24_gram169_run0Rows.map Grid.ofRows
private theorem box27686_24_gram169_run0_eq : (box27686_24_gram161_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371)) = box27686_24_gram169_run0 := by decide +kernel

private theorem box27686_24_gram169_run : box27686_24_gram161_right.bind (run row27686Orientation.signs 7 0x974150414031914354a1a4714371) = box27686_24_gram169_run0 :=
  box27686_24_gram169_run0_eq

private def box27686_24_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram169_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram169_left : Option (Grid 12) := box27686_24_gram169_leftRows.map Grid.ofRows
private theorem box27686_24_gram169_left_eq : splitChild? row27686Orientation.signs box27686_24_gram169_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram169_left := by decide +kernel

private def box27686_24_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram169_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram169_right : Option (Grid 12) := box27686_24_gram169_rightRows.map Grid.ofRows
private theorem box27686_24_gram169_right_eq : splitChild? row27686Orientation.signs box27686_24_gram169_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram169_right := by decide +kernel

private def box27686_24_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram169_left.bind (run row27686Orientation.signs 12 0x879398319173974091409073974090734031974043717031))).map Grid.toRows)
private def box27686_24_gram170_run0 : Option (Grid 12) := box27686_24_gram170_run0Rows.map Grid.ofRows
private theorem box27686_24_gram170_run0_eq : (box27686_24_gram169_left.bind (run row27686Orientation.signs 12 0x879398319173974091409073974090734031974043717031)) = box27686_24_gram170_run0 := by decide +kernel

private theorem box27686_24_gram170_run : box27686_24_gram169_left.bind (run row27686Orientation.signs 12 0x879398319173974091409073974090734031974043717031) = box27686_24_gram170_run0 :=
  box27686_24_gram170_run0_eq

private def box27686_24_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram170_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram170_left : Option (Grid 12) := box27686_24_gram170_leftRows.map Grid.ofRows
private theorem box27686_24_gram170_left_eq : splitChild? row27686Orientation.signs box27686_24_gram170_run0 0 0 1 10 (128860601135484) false = box27686_24_gram170_left := by decide +kernel

private def box27686_24_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram170_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram170_right : Option (Grid 12) := box27686_24_gram170_rightRows.map Grid.ofRows
private theorem box27686_24_gram170_right_eq : splitChild? row27686Orientation.signs box27686_24_gram170_run0 0 0 1 10 (128860601135484) true = box27686_24_gram170_right := by decide +kernel

private def box27686_24_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram170_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a98398739073a3417031a4909840974073a880a387938493a983a08390738091a341a490984097a380a38493a983809198718471a341a041a94084a787a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram171_run0 : Option (Grid 12) := box27686_24_gram171_run0Rows.map Grid.ofRows
private theorem box27686_24_gram171_run0_eq : (box27686_24_gram170_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a98398739073a3417031a4909840974073a880a387938493a983a08390738091a341a490984097a380a38493a983809198718471a341a041a94084a787a3a471a051a341)) = box27686_24_gram171_run0 := by decide +kernel

private def box27686_24_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram171_run0.bind (run row27686Orientation.signs 7 0x30a7a387a09487a38793a9839873))).map Grid.toRows)
private def box27686_24_gram171_run32 : Option (Grid 12) := box27686_24_gram171_run32Rows.map Grid.ofRows
private theorem box27686_24_gram171_run32_eq : (box27686_24_gram171_run0.bind (run row27686Orientation.signs 7 0x30a7a387a09487a38793a9839873)) = box27686_24_gram171_run32 := by decide +kernel

private theorem box27686_24_gram171_run : box27686_24_gram170_left.bind (run row27686Orientation.signs 39 0x30a7a387a09487a38793a98398739073a3417031a4909840974073a880a387938493a983a08390738091a341a490984097a380a38493a983809198718471a341a041a94084a787a3a471a051a341) = box27686_24_gram171_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x30a7a387a09487a38793a98398739073a3417031a4909840974073a880a387938493a983a08390738091a341a490984097a380a38493a983809198718471a341a041a94084a787a3a471a051a341 box27686_24_gram171_run0_eq (box27686_24_gram171_run32_eq)

def box27686_24_gram171 : Tree 12 := .close 39 0x30a7a387a09487a38793a98398739073a3417031a4909840974073a880a387938493a983a08390738091a341a490984097a380a38493a983809198718471a341a041a94084a787a3a471a051a341
private theorem box27686_24_gram171_checked : box27686_24_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram171_run (by decide +kernel)

private def box27686_24_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram170_right.bind (run row27686Orientation.signs 11 0x984084938091847184a787a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_24_gram172_run0 : Option (Grid 12) := box27686_24_gram172_run0Rows.map Grid.ofRows
private theorem box27686_24_gram172_run0_eq : (box27686_24_gram170_right.bind (run row27686Orientation.signs 11 0x984084938091847184a787a380a3a341a041a471a051)) = box27686_24_gram172_run0 := by decide +kernel

private theorem box27686_24_gram172_run : box27686_24_gram170_right.bind (run row27686Orientation.signs 11 0x984084938091847184a787a380a3a341a041a471a051) = box27686_24_gram172_run0 :=
  box27686_24_gram172_run0_eq

private def box27686_24_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram172_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram172_left : Option (Grid 12) := box27686_24_gram172_leftRows.map Grid.ofRows
private theorem box27686_24_gram172_left_eq : splitChild? row27686Orientation.signs box27686_24_gram172_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram172_left := by decide +kernel

private def box27686_24_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram172_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram172_right : Option (Grid 12) := box27686_24_gram172_rightRows.map Grid.ofRows
private theorem box27686_24_gram172_right_eq : splitChild? row27686Orientation.signs box27686_24_gram172_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram172_right := by decide +kernel

private def box27686_24_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram172_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a94090a4a094a9839073a471a37143717031))).map Grid.toRows)
private def box27686_24_gram173_run0 : Option (Grid 12) := box27686_24_gram173_run0Rows.map Grid.ofRows
private theorem box27686_24_gram173_run0_eq : (box27686_24_gram172_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a94090a4a094a9839073a471a37143717031)) = box27686_24_gram173_run0 := by decide +kernel

private theorem box27686_24_gram173_run : box27686_24_gram172_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a94090a4a094a9839073a471a37143717031) = box27686_24_gram173_run0 :=
  box27686_24_gram173_run0_eq

def box27686_24_gram173 : Tree 12 := .close 13 0xa983a34198a0a490a94090a4a094a9839073a471a37143717031
private theorem box27686_24_gram173_checked : box27686_24_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram173_run (by decide +kernel)

private def box27686_24_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram172_right.bind (run row27686Orientation.signs 29 0xa08780a4a09487a380a387938493a983a371a3417031a49073a8a0948793a9839073a341a0414031a9409840974080a3a4718471a37143717031))).map Grid.toRows)
private def box27686_24_gram174_run0 : Option (Grid 12) := box27686_24_gram174_run0Rows.map Grid.ofRows
private theorem box27686_24_gram174_run0_eq : (box27686_24_gram172_right.bind (run row27686Orientation.signs 29 0xa08780a4a09487a380a387938493a983a371a3417031a49073a8a0948793a9839073a341a0414031a9409840974080a3a4718471a37143717031)) = box27686_24_gram174_run0 := by decide +kernel

private theorem box27686_24_gram174_run : box27686_24_gram172_right.bind (run row27686Orientation.signs 29 0xa08780a4a09487a380a387938493a983a371a3417031a49073a8a0948793a9839073a341a0414031a9409840974080a3a4718471a37143717031) = box27686_24_gram174_run0 :=
  box27686_24_gram174_run0_eq

def box27686_24_gram174 : Tree 12 := .close 29 0xa08780a4a09487a380a387938493a983a371a3417031a49073a8a0948793a9839073a341a0414031a9409840974080a3a4718471a37143717031
private theorem box27686_24_gram174_checked : box27686_24_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram174_run (by decide +kernel)

def box27686_24_gram172 : Tree 12 := .split 11 0x984084938091847184a787a380a3a341a041a471a051 1 7 (-128525577849766) box27686_24_gram173 box27686_24_gram174
private theorem box27686_24_gram172_checked : box27686_24_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram172_run box27686_24_gram172_left_eq box27686_24_gram172_right_eq box27686_24_gram173_checked box27686_24_gram174_checked

def box27686_24_gram170 : Tree 12 := .split 12 0x879398319173974091409073974090734031974043717031 1 10 (128860601135484) box27686_24_gram171 box27686_24_gram172
private theorem box27686_24_gram170_checked : box27686_24_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram170_run box27686_24_gram170_left_eq box27686_24_gram170_right_eq box27686_24_gram171_checked box27686_24_gram172_checked

private def box27686_24_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram169_right.bind (run row27686Orientation.signs 10 0x9740914091739073809197409173907397407031))).map Grid.toRows)
private def box27686_24_gram175_run0 : Option (Grid 12) := box27686_24_gram175_run0Rows.map Grid.ofRows
private theorem box27686_24_gram175_run0_eq : (box27686_24_gram169_right.bind (run row27686Orientation.signs 10 0x9740914091739073809197409173907397407031)) = box27686_24_gram175_run0 := by decide +kernel

private theorem box27686_24_gram175_run : box27686_24_gram169_right.bind (run row27686Orientation.signs 10 0x9740914091739073809197409173907397407031) = box27686_24_gram175_run0 :=
  box27686_24_gram175_run0_eq

private def box27686_24_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram175_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram175_left : Option (Grid 12) := box27686_24_gram175_leftRows.map Grid.ofRows
private theorem box27686_24_gram175_left_eq : splitChild? row27686Orientation.signs box27686_24_gram175_run0 0 0 1 10 (128860601135484) false = box27686_24_gram175_left := by decide +kernel

private def box27686_24_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram175_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram175_right : Option (Grid 12) := box27686_24_gram175_rightRows.map Grid.ofRows
private theorem box27686_24_gram175_right_eq : splitChild? row27686Orientation.signs box27686_24_gram175_run0 0 0 1 10 (128860601135484) true = box27686_24_gram175_right := by decide +kernel

private def box27686_24_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram175_left.bind (run row27686Orientation.signs 32 0x73a887939873a341a4909840974084a787a38793a9839073a341a490984097a38493a9838471a341a490984084a787938493a983984084a78793849380739871a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_24_gram176_run0 : Option (Grid 12) := box27686_24_gram176_run0Rows.map Grid.ofRows
private theorem box27686_24_gram176_run0_eq : (box27686_24_gram175_left.bind (run row27686Orientation.signs 32 0x73a887939873a341a4909840974084a787a38793a9839073a341a490984097a38493a9838471a341a490984084a787938493a983984084a78793849380739871a94087a3a341a041a471a051)) = box27686_24_gram176_run0 := by decide +kernel

private def box27686_24_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram176_run0.bind (run row27686Orientation.signs 6 0x73a887939873a341a4909840))).map Grid.toRows)
private def box27686_24_gram176_run32 : Option (Grid 12) := box27686_24_gram176_run32Rows.map Grid.ofRows
private theorem box27686_24_gram176_run32_eq : (box27686_24_gram176_run0.bind (run row27686Orientation.signs 6 0x73a887939873a341a4909840)) = box27686_24_gram176_run32 := by decide +kernel

private theorem box27686_24_gram176_run : box27686_24_gram175_left.bind (run row27686Orientation.signs 38 0x73a887939873a341a4909840974084a787a38793a9839073a341a490984097a38493a9838471a341a490984084a787938493a983984084a78793849380739871a94087a3a341a041a471a051) = box27686_24_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a887939873a341a4909840974084a787a38793a9839073a341a490984097a38493a9838471a341a490984084a787938493a983984084a78793849380739871a94087a3a341a041a471a051 box27686_24_gram176_run0_eq (box27686_24_gram176_run32_eq)

def box27686_24_gram176 : Tree 12 := .close 38 0x73a887939873a341a4909840974084a787a38793a9839073a341a490984097a38493a9838471a341a490984084a787938493a983984084a78793849380739871a94087a3a341a041a471a051
private theorem box27686_24_gram176_checked : box27686_24_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram176_run (by decide +kernel)

private def box27686_24_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram175_right.bind (run row27686Orientation.signs 5 0xa94087a3a341a471a051))).map Grid.toRows)
private def box27686_24_gram177_run0 : Option (Grid 12) := box27686_24_gram177_run0Rows.map Grid.ofRows
private theorem box27686_24_gram177_run0_eq : (box27686_24_gram175_right.bind (run row27686Orientation.signs 5 0xa94087a3a341a471a051)) = box27686_24_gram177_run0 := by decide +kernel

private theorem box27686_24_gram177_run : box27686_24_gram175_right.bind (run row27686Orientation.signs 5 0xa94087a3a341a471a051) = box27686_24_gram177_run0 :=
  box27686_24_gram177_run0_eq

private def box27686_24_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram177_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram177_left : Option (Grid 12) := box27686_24_gram177_leftRows.map Grid.ofRows
private theorem box27686_24_gram177_left_eq : splitChild? row27686Orientation.signs box27686_24_gram177_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram177_left := by decide +kernel

private def box27686_24_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram177_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram177_right : Option (Grid 12) := box27686_24_gram177_rightRows.map Grid.ofRows
private theorem box27686_24_gram177_right_eq : splitChild? row27686Orientation.signs box27686_24_gram177_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram177_right := by decide +kernel

private def box27686_24_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram177_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a9839873a341a0419870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_24_gram178_run0 : Option (Grid 12) := box27686_24_gram178_run0Rows.map Grid.ofRows
private theorem box27686_24_gram178_run0_eq : (box27686_24_gram177_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a9839873a341a0419870974087a38073a471a37143717031)) = box27686_24_gram178_run0 := by decide +kernel

private theorem box27686_24_gram178_run : box27686_24_gram177_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a9839873a341a0419870974087a38073a471a37143717031) = box27686_24_gram178_run0 :=
  box27686_24_gram178_run0_eq

def box27686_24_gram178 : Tree 12 := .close 15 0xa09790a4a094a9839873a341a0419870974087a38073a471a37143717031
private theorem box27686_24_gram178_checked : box27686_24_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram178_run (by decide +kernel)

private def box27686_24_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram177_right.bind (run row27686Orientation.signs 32 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b7839873917381739073a341a490a9409740b398917497a387a38793a98398739073a341a04140319840974084a797a387a387938493a983807375a19871a471a37143717031))).map Grid.toRows)
private def box27686_24_gram179_run0 : Option (Grid 12) := box27686_24_gram179_run0Rows.map Grid.ofRows
private theorem box27686_24_gram179_run0_eq : (box27686_24_gram177_right.bind (run row27686Orientation.signs 32 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b7839873917381739073a341a490a9409740b398917497a387a38793a98398739073a341a04140319840974084a797a387a387938493a983807375a19871a471a37143717031)) = box27686_24_gram179_run0 := by decide +kernel

private def box27686_24_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram179_run0.bind (run row27686Orientation.signs 29 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b78398739173))).map Grid.toRows)
private def box27686_24_gram179_run32 : Option (Grid 12) := box27686_24_gram179_run32Rows.map Grid.ofRows
private theorem box27686_24_gram179_run32_eq : (box27686_24_gram179_run0.bind (run row27686Orientation.signs 29 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b78398739173)) = box27686_24_gram179_run32 := by decide +kernel

private theorem box27686_24_gram179_run : box27686_24_gram177_right.bind (run row27686Orientation.signs 61 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b7839873917381739073a341a490a9409740b398917497a387a38793a98398739073a341a04140319840974084a797a387a387938493a983807375a19871a471a37143717031) = box27686_24_gram179_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b7839873917381739073a341a490a9409740b398917497a387a38793a98398739073a341a04140319840974084a797a387a387938493a983807375a19871a471a37143717031 box27686_24_gram179_run0_eq (box27686_24_gram179_run32_eq)

def box27686_24_gram179 : Tree 12 := .close 61 0xb751b790b190b0a9b7a8b0a880a791a490a4a09487a380a3a983b573ba81a341a490a940b3a9b19891a4b794a0948793b193a983b7839873917381739073a341a490a9409740b398917497a387a38793a98398739073a341a04140319840974084a797a387a387938493a983807375a19871a471a37143717031
private theorem box27686_24_gram179_checked : box27686_24_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram179_run (by decide +kernel)

def box27686_24_gram177 : Tree 12 := .split 5 0xa94087a3a341a471a051 1 7 (-128525577849766) box27686_24_gram178 box27686_24_gram179
private theorem box27686_24_gram177_checked : box27686_24_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram177_run box27686_24_gram177_left_eq box27686_24_gram177_right_eq box27686_24_gram178_checked box27686_24_gram179_checked

def box27686_24_gram175 : Tree 12 := .split 10 0x9740914091739073809197409173907397407031 1 10 (128860601135484) box27686_24_gram176 box27686_24_gram177
private theorem box27686_24_gram175_checked : box27686_24_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram175_run box27686_24_gram175_left_eq box27686_24_gram175_right_eq box27686_24_gram176_checked box27686_24_gram177_checked

def box27686_24_gram169 : Tree 12 := .split 7 0x974150414031914354a1a4714371 3 7 (-16201502563272) box27686_24_gram170 box27686_24_gram175
private theorem box27686_24_gram169_checked : box27686_24_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram169_run box27686_24_gram169_left_eq box27686_24_gram169_right_eq box27686_24_gram170_checked box27686_24_gram175_checked

def box27686_24_gram161 : Tree 12 := .split 5 0xa341437575a154a1a941 1 7 (-139554158969716) box27686_24_gram162 box27686_24_gram169
theorem box27686_24_gram161_checked : box27686_24_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram161_run box27686_24_gram161_left_eq box27686_24_gram161_right_eq box27686_24_gram162_checked box27686_24_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
