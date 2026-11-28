module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram156_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941))).map Grid.toRows)
private def box27686_23_gram157_run0 : Option (Grid 12) := box27686_23_gram157_run0Rows.map Grid.ofRows
private theorem box27686_23_gram157_run0_eq : (box27686_23_gram156_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941)) = box27686_23_gram157_run0 := by decide +kernel

private theorem box27686_23_gram157_run : box27686_23_gram156_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941) = box27686_23_gram157_run0 :=
  box27686_23_gram157_run0_eq

private def box27686_23_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram157_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram157_left : Option (Grid 12) := box27686_23_gram157_leftRows.map Grid.ofRows
private theorem box27686_23_gram157_left_eq : splitChild? row27686Orientation.signs box27686_23_gram157_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram157_left := by decide +kernel

private def box27686_23_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram157_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram157_right : Option (Grid 12) := box27686_23_gram157_rightRows.map Grid.ofRows
private theorem box27686_23_gram157_right_eq : splitChild? row27686Orientation.signs box27686_23_gram157_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram157_right := by decide +kernel

private def box27686_23_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram157_left.bind (run row27686Orientation.signs 5 0x80a3a0414031a4714371))).map Grid.toRows)
private def box27686_23_gram158_run0 : Option (Grid 12) := box27686_23_gram158_run0Rows.map Grid.ofRows
private theorem box27686_23_gram158_run0_eq : (box27686_23_gram157_left.bind (run row27686Orientation.signs 5 0x80a3a0414031a4714371)) = box27686_23_gram158_run0 := by decide +kernel

private theorem box27686_23_gram158_run : box27686_23_gram157_left.bind (run row27686Orientation.signs 5 0x80a3a0414031a4714371) = box27686_23_gram158_run0 :=
  box27686_23_gram158_run0_eq

private def box27686_23_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram158_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram158_left : Option (Grid 12) := box27686_23_gram158_leftRows.map Grid.ofRows
private theorem box27686_23_gram158_left_eq : splitChild? row27686Orientation.signs box27686_23_gram158_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram158_left := by decide +kernel

private def box27686_23_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram158_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram158_right : Option (Grid 12) := box27686_23_gram158_rightRows.map Grid.ofRows
private theorem box27686_23_gram158_right_eq : splitChild? row27686Orientation.signs box27686_23_gram158_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram158_right := by decide +kernel

private def box27686_23_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram158_left.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3507343717031))).map Grid.toRows)
private def box27686_23_gram159_run0 : Option (Grid 12) := box27686_23_gram159_run0Rows.map Grid.ofRows
private theorem box27686_23_gram159_run0_eq : (box27686_23_gram158_left.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3507343717031)) = box27686_23_gram159_run0 := by decide +kernel

private theorem box27686_23_gram159_run : box27686_23_gram158_left.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3507343717031) = box27686_23_gram159_run0 :=
  box27686_23_gram159_run0_eq

private def box27686_23_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram159_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram159_left : Option (Grid 12) := box27686_23_gram159_leftRows.map Grid.ofRows
private theorem box27686_23_gram159_left_eq : splitChild? row27686Orientation.signs box27686_23_gram159_run0 0 0 1 10 (128517674419536) false = box27686_23_gram159_left := by decide +kernel

private def box27686_23_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram159_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram159_right : Option (Grid 12) := box27686_23_gram159_rightRows.map Grid.ofRows
private theorem box27686_23_gram159_right_eq : splitChild? row27686Orientation.signs box27686_23_gram159_run0 0 0 1 10 (128517674419536) true = box27686_23_gram159_right := by decide +kernel

private def box27686_23_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram159_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_23_gram160_run0 : Option (Grid 12) := box27686_23_gram160_run0Rows.map Grid.ofRows
private theorem box27686_23_gram160_run0_eq : (box27686_23_gram159_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341)) = box27686_23_gram160_run0 := by decide +kernel

private theorem box27686_23_gram160_run : box27686_23_gram159_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341) = box27686_23_gram160_run0 :=
  box27686_23_gram160_run0_eq

def box27686_23_gram160 : Tree 12 := .close 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341
private theorem box27686_23_gram160_checked : box27686_23_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram160_run (by decide +kernel)

private def box27686_23_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram159_right.bind (run row27686Orientation.signs 14 0x73a88793a341a490987087a380a3a983a341987080a3a471a051a041))).map Grid.toRows)
private def box27686_23_gram161_run0 : Option (Grid 12) := box27686_23_gram161_run0Rows.map Grid.ofRows
private theorem box27686_23_gram161_run0_eq : (box27686_23_gram159_right.bind (run row27686Orientation.signs 14 0x73a88793a341a490987087a380a3a983a341987080a3a471a051a041)) = box27686_23_gram161_run0 := by decide +kernel

private theorem box27686_23_gram161_run : box27686_23_gram159_right.bind (run row27686Orientation.signs 14 0x73a88793a341a490987087a380a3a983a341987080a3a471a051a041) = box27686_23_gram161_run0 :=
  box27686_23_gram161_run0_eq

def box27686_23_gram161 : Tree 12 := .close 14 0x73a88793a341a490987087a380a3a983a341987080a3a471a051a041
private theorem box27686_23_gram161_checked : box27686_23_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram161_run (by decide +kernel)

def box27686_23_gram159 : Tree 12 := .split 9 0x8091987091739073974087a3507343717031 1 10 (128517674419536) box27686_23_gram160 box27686_23_gram161
private theorem box27686_23_gram159_checked : box27686_23_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram159_run box27686_23_gram159_left_eq box27686_23_gram159_right_eq box27686_23_gram160_checked box27686_23_gram161_checked

private def box27686_23_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram158_right.bind (run row27686Orientation.signs 7 0x809191739073974087a350737031))).map Grid.toRows)
private def box27686_23_gram162_run0 : Option (Grid 12) := box27686_23_gram162_run0Rows.map Grid.ofRows
private theorem box27686_23_gram162_run0_eq : (box27686_23_gram158_right.bind (run row27686Orientation.signs 7 0x809191739073974087a350737031)) = box27686_23_gram162_run0 := by decide +kernel

private theorem box27686_23_gram162_run : box27686_23_gram158_right.bind (run row27686Orientation.signs 7 0x809191739073974087a350737031) = box27686_23_gram162_run0 :=
  box27686_23_gram162_run0_eq

private def box27686_23_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram162_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram162_left : Option (Grid 12) := box27686_23_gram162_leftRows.map Grid.ofRows
private theorem box27686_23_gram162_left_eq : splitChild? row27686Orientation.signs box27686_23_gram162_run0 0 0 1 10 (128517674419536) false = box27686_23_gram162_left := by decide +kernel

private def box27686_23_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram162_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram162_right : Option (Grid 12) := box27686_23_gram162_rightRows.map Grid.ofRows
private theorem box27686_23_gram162_right_eq : splitChild? row27686Orientation.signs box27686_23_gram162_run0 0 0 1 10 (128517674419536) true = box27686_23_gram162_right := by decide +kernel

private def box27686_23_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram162_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a341a4909870a94087a380a3a983a471a051a3419870))).map Grid.toRows)
private def box27686_23_gram163_run0 : Option (Grid 12) := box27686_23_gram163_run0Rows.map Grid.ofRows
private theorem box27686_23_gram163_run0_eq : (box27686_23_gram162_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a341a4909870a94087a380a3a983a471a051a3419870)) = box27686_23_gram163_run0 := by decide +kernel

private theorem box27686_23_gram163_run : box27686_23_gram162_left.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a341a4909870a94087a380a3a983a471a051a3419870) = box27686_23_gram163_run0 :=
  box27686_23_gram163_run0_eq

def box27686_23_gram163 : Tree 12 := .close 15 0xa09790a4a094a983a341a4909870a94087a380a3a983a471a051a3419870
private theorem box27686_23_gram163_checked : box27686_23_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram162_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram163_run (by decide +kernel)

private def box27686_23_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram162_right.bind (run row27686Orientation.signs 24 0x73a88793a341a49098708793a9838073a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_23_gram164_run0 : Option (Grid 12) := box27686_23_gram164_run0Rows.map Grid.ofRows
private theorem box27686_23_gram164_run0_eq : (box27686_23_gram162_right.bind (run row27686Orientation.signs 24 0x73a88793a341a49098708793a9838073a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041)) = box27686_23_gram164_run0 := by decide +kernel

private theorem box27686_23_gram164_run : box27686_23_gram162_right.bind (run row27686Orientation.signs 24 0x73a88793a341a49098708793a9838073a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041) = box27686_23_gram164_run0 :=
  box27686_23_gram164_run0_eq

def box27686_23_gram164 : Tree 12 := .close 24 0x73a88793a341a49098708793a9838073a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041
private theorem box27686_23_gram164_checked : box27686_23_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram162_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram164_run (by decide +kernel)

def box27686_23_gram162 : Tree 12 := .split 7 0x809191739073974087a350737031 1 10 (128517674419536) box27686_23_gram163 box27686_23_gram164
private theorem box27686_23_gram162_checked : box27686_23_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram158_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram162_run box27686_23_gram162_left_eq box27686_23_gram162_right_eq box27686_23_gram163_checked box27686_23_gram164_checked

def box27686_23_gram158 : Tree 12 := .split 5 0x80a3a0414031a4714371 3 7 (-16666236474296) box27686_23_gram159 box27686_23_gram162
private theorem box27686_23_gram158_checked : box27686_23_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram158_run box27686_23_gram158_left_eq box27686_23_gram158_right_eq box27686_23_gram159_checked box27686_23_gram162_checked

private def box27686_23_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram157_right.bind (run row27686Orientation.signs 4 0x4031a47143719741))).map Grid.toRows)
private def box27686_23_gram165_run0 : Option (Grid 12) := box27686_23_gram165_run0Rows.map Grid.ofRows
private theorem box27686_23_gram165_run0_eq : (box27686_23_gram157_right.bind (run row27686Orientation.signs 4 0x4031a47143719741)) = box27686_23_gram165_run0 := by decide +kernel

private theorem box27686_23_gram165_run : box27686_23_gram157_right.bind (run row27686Orientation.signs 4 0x4031a47143719741) = box27686_23_gram165_run0 :=
  box27686_23_gram165_run0_eq

private def box27686_23_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram165_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram165_left : Option (Grid 12) := box27686_23_gram165_leftRows.map Grid.ofRows
private theorem box27686_23_gram165_left_eq : splitChild? row27686Orientation.signs box27686_23_gram165_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram165_left := by decide +kernel

private def box27686_23_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram165_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram165_right : Option (Grid 12) := box27686_23_gram165_rightRows.map Grid.ofRows
private theorem box27686_23_gram165_right_eq : splitChild? row27686Orientation.signs box27686_23_gram165_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram165_right := by decide +kernel

private def box27686_23_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram165_left.bind (run row27686Orientation.signs 8 0x87939831917390739740403143717031))).map Grid.toRows)
private def box27686_23_gram166_run0 : Option (Grid 12) := box27686_23_gram166_run0Rows.map Grid.ofRows
private theorem box27686_23_gram166_run0_eq : (box27686_23_gram165_left.bind (run row27686Orientation.signs 8 0x87939831917390739740403143717031)) = box27686_23_gram166_run0 := by decide +kernel

private theorem box27686_23_gram166_run : box27686_23_gram165_left.bind (run row27686Orientation.signs 8 0x87939831917390739740403143717031) = box27686_23_gram166_run0 :=
  box27686_23_gram166_run0_eq

private def box27686_23_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram166_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram166_left : Option (Grid 12) := box27686_23_gram166_leftRows.map Grid.ofRows
private theorem box27686_23_gram166_left_eq : splitChild? row27686Orientation.signs box27686_23_gram166_run0 0 0 1 10 (128517674419536) false = box27686_23_gram166_left := by decide +kernel

private def box27686_23_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram166_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram166_right : Option (Grid 12) := box27686_23_gram166_rightRows.map Grid.ofRows
private theorem box27686_23_gram166_right_eq : splitChild? row27686Orientation.signs box27686_23_gram166_run0 0 0 1 10 (128517674419536) true = box27686_23_gram166_right := by decide +kernel

private def box27686_23_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram166_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a940984080a38493a983a083809198718471a341a04184a787a3a471a341))).map Grid.toRows)
private def box27686_23_gram167_run0 : Option (Grid 12) := box27686_23_gram167_run0Rows.map Grid.ofRows
private theorem box27686_23_gram167_run0_eq : (box27686_23_gram166_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a940984080a38493a983a083809198718471a341a04184a787a3a471a341)) = box27686_23_gram167_run0 := by decide +kernel

private theorem box27686_23_gram167_run : box27686_23_gram166_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a940984080a38493a983a083809198718471a341a04184a787a3a471a341) = box27686_23_gram167_run0 :=
  box27686_23_gram167_run0_eq

def box27686_23_gram167 : Tree 12 := .close 19 0x73a88793a341a490a940984080a38493a983a083809198718471a341a04184a787a3a471a341
private theorem box27686_23_gram167_checked : box27686_23_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram167_run (by decide +kernel)

private def box27686_23_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram166_right.bind (run row27686Orientation.signs 16 0x98408493984084938091847187a3a341a04184a787a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_23_gram168_run0 : Option (Grid 12) := box27686_23_gram168_run0Rows.map Grid.ofRows
private theorem box27686_23_gram168_run0_eq : (box27686_23_gram166_right.bind (run row27686Orientation.signs 16 0x98408493984084938091847187a3a341a04184a787a380a3a471a051a341a041)) = box27686_23_gram168_run0 := by decide +kernel

private theorem box27686_23_gram168_run : box27686_23_gram166_right.bind (run row27686Orientation.signs 16 0x98408493984084938091847187a3a341a04184a787a380a3a471a051a341a041) = box27686_23_gram168_run0 :=
  box27686_23_gram168_run0_eq

private def box27686_23_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram168_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram168_left : Option (Grid 12) := box27686_23_gram168_leftRows.map Grid.ofRows
private theorem box27686_23_gram168_left_eq : splitChild? row27686Orientation.signs box27686_23_gram168_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram168_left := by decide +kernel

private def box27686_23_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram168_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram168_right : Option (Grid 12) := box27686_23_gram168_rightRows.map Grid.ofRows
private theorem box27686_23_gram168_right_eq : splitChild? row27686Orientation.signs box27686_23_gram168_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram168_right := by decide +kernel

private def box27686_23_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram168_left.bind (run row27686Orientation.signs 12 0xa083a041a37080a4a0948493a9839073a4718471a3717031))).map Grid.toRows)
private def box27686_23_gram169_run0 : Option (Grid 12) := box27686_23_gram169_run0Rows.map Grid.ofRows
private theorem box27686_23_gram169_run0_eq : (box27686_23_gram168_left.bind (run row27686Orientation.signs 12 0xa083a041a37080a4a0948493a9839073a4718471a3717031)) = box27686_23_gram169_run0 := by decide +kernel

private theorem box27686_23_gram169_run : box27686_23_gram168_left.bind (run row27686Orientation.signs 12 0xa083a041a37080a4a0948493a9839073a4718471a3717031) = box27686_23_gram169_run0 :=
  box27686_23_gram169_run0_eq

def box27686_23_gram169 : Tree 12 := .close 12 0xa083a041a37080a4a0948493a9839073a4718471a3717031
private theorem box27686_23_gram169_checked : box27686_23_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram168_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram169_run (by decide +kernel)

private def box27686_23_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram168_right.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031))).map Grid.toRows)
private def box27686_23_gram170_run0 : Option (Grid 12) := box27686_23_gram170_run0Rows.map Grid.ofRows
private theorem box27686_23_gram170_run0_eq : (box27686_23_gram168_right.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031)) = box27686_23_gram170_run0 := by decide +kernel

private theorem box27686_23_gram170_run : box27686_23_gram168_right.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031) = box27686_23_gram170_run0 :=
  box27686_23_gram170_run0_eq

def box27686_23_gram170 : Tree 12 := .close 8 0x73a88793a34198409740a47184717031
private theorem box27686_23_gram170_checked : box27686_23_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram168_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram170_run (by decide +kernel)

def box27686_23_gram168 : Tree 12 := .split 16 0x98408493984084938091847187a3a341a04184a787a380a3a471a051a341a041 1 7 (-128344129568447) box27686_23_gram169 box27686_23_gram170
private theorem box27686_23_gram168_checked : box27686_23_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram168_run box27686_23_gram168_left_eq box27686_23_gram168_right_eq box27686_23_gram169_checked box27686_23_gram170_checked

def box27686_23_gram166 : Tree 12 := .split 8 0x87939831917390739740403143717031 1 10 (128517674419536) box27686_23_gram167 box27686_23_gram168
private theorem box27686_23_gram166_checked : box27686_23_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram166_run box27686_23_gram166_left_eq box27686_23_gram166_right_eq box27686_23_gram167_checked box27686_23_gram168_checked

private def box27686_23_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram165_right.bind (run row27686Orientation.signs 10 0x8091917397409073974091409073974050737031))).map Grid.toRows)
private def box27686_23_gram171_run0 : Option (Grid 12) := box27686_23_gram171_run0Rows.map Grid.ofRows
private theorem box27686_23_gram171_run0_eq : (box27686_23_gram165_right.bind (run row27686Orientation.signs 10 0x8091917397409073974091409073974050737031)) = box27686_23_gram171_run0 := by decide +kernel

private theorem box27686_23_gram171_run : box27686_23_gram165_right.bind (run row27686Orientation.signs 10 0x8091917397409073974091409073974050737031) = box27686_23_gram171_run0 :=
  box27686_23_gram171_run0_eq

private def box27686_23_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram171_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram171_left : Option (Grid 12) := box27686_23_gram171_leftRows.map Grid.ofRows
private theorem box27686_23_gram171_left_eq : splitChild? row27686Orientation.signs box27686_23_gram171_run0 0 0 1 10 (128517674419536) false = box27686_23_gram171_left := by decide +kernel

private def box27686_23_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram171_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram171_right : Option (Grid 12) := box27686_23_gram171_rightRows.map Grid.ofRows
private theorem box27686_23_gram171_right_eq : splitChild? row27686Orientation.signs box27686_23_gram171_run0 0 0 1 10 (128517674419536) true = box27686_23_gram171_right := by decide +kernel

private def box27686_23_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram171_left.bind (run row27686Orientation.signs 28 0x73a887939873a341a490984084a797a387a380a387938493a983a341a490a983984084a78793849380739871a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_23_gram172_run0 : Option (Grid 12) := box27686_23_gram172_run0Rows.map Grid.ofRows
private theorem box27686_23_gram172_run0_eq : (box27686_23_gram171_left.bind (run row27686Orientation.signs 28 0x73a887939873a341a490984084a797a387a380a387938493a983a341a490a983984084a78793849380739871a94087a3a341a041a471a051)) = box27686_23_gram172_run0 := by decide +kernel

private theorem box27686_23_gram172_run : box27686_23_gram171_left.bind (run row27686Orientation.signs 28 0x73a887939873a341a490984084a797a387a380a387938493a983a341a490a983984084a78793849380739871a94087a3a341a041a471a051) = box27686_23_gram172_run0 :=
  box27686_23_gram172_run0_eq

def box27686_23_gram172 : Tree 12 := .close 28 0x73a887939873a341a490984084a797a387a380a387938493a983a341a490a983984084a78793849380739871a94087a3a341a041a471a051
private theorem box27686_23_gram172_checked : box27686_23_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram172_run (by decide +kernel)

private def box27686_23_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram171_right.bind (run row27686Orientation.signs 28 0x84939840847184a78793984084a787938493984084a787938493984084a787938493984084a78793849380739871a94087a3a341a471a051))).map Grid.toRows)
private def box27686_23_gram173_run0 : Option (Grid 12) := box27686_23_gram173_run0Rows.map Grid.ofRows
private theorem box27686_23_gram173_run0_eq : (box27686_23_gram171_right.bind (run row27686Orientation.signs 28 0x84939840847184a78793984084a787938493984084a787938493984084a787938493984084a78793849380739871a94087a3a341a471a051)) = box27686_23_gram173_run0 := by decide +kernel

private theorem box27686_23_gram173_run : box27686_23_gram171_right.bind (run row27686Orientation.signs 28 0x84939840847184a78793984084a787938493984084a787938493984084a787938493984084a78793849380739871a94087a3a341a471a051) = box27686_23_gram173_run0 :=
  box27686_23_gram173_run0_eq

private def box27686_23_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram173_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram173_left : Option (Grid 12) := box27686_23_gram173_leftRows.map Grid.ofRows
private theorem box27686_23_gram173_left_eq : splitChild? row27686Orientation.signs box27686_23_gram173_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram173_left := by decide +kernel

private def box27686_23_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram173_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram173_right : Option (Grid 12) := box27686_23_gram173_rightRows.map Grid.ofRows
private theorem box27686_23_gram173_right_eq : splitChild? row27686Orientation.signs box27686_23_gram173_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram173_right := by decide +kernel

private def box27686_23_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram173_left.bind (run row27686Orientation.signs 11 0xa083a041a37080a7a0948793a983a471a37170319840))).map Grid.toRows)
private def box27686_23_gram174_run0 : Option (Grid 12) := box27686_23_gram174_run0Rows.map Grid.ofRows
private theorem box27686_23_gram174_run0_eq : (box27686_23_gram173_left.bind (run row27686Orientation.signs 11 0xa083a041a37080a7a0948793a983a471a37170319840)) = box27686_23_gram174_run0 := by decide +kernel

private theorem box27686_23_gram174_run : box27686_23_gram173_left.bind (run row27686Orientation.signs 11 0xa083a041a37080a7a0948793a983a471a37170319840) = box27686_23_gram174_run0 :=
  box27686_23_gram174_run0_eq

def box27686_23_gram174 : Tree 12 := .close 11 0xa083a041a37080a7a0948793a983a471a37170319840
private theorem box27686_23_gram174_checked : box27686_23_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram174_run (by decide +kernel)

private def box27686_23_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram173_right.bind (run row27686Orientation.signs 27 0xa09797a490a4a09497a3a983a341a490a9409740a094a98398739073a341a04140319840974097a387a3a983a4718471a37143717031))).map Grid.toRows)
private def box27686_23_gram175_run0 : Option (Grid 12) := box27686_23_gram175_run0Rows.map Grid.ofRows
private theorem box27686_23_gram175_run0_eq : (box27686_23_gram173_right.bind (run row27686Orientation.signs 27 0xa09797a490a4a09497a3a983a341a490a9409740a094a98398739073a341a04140319840974097a387a3a983a4718471a37143717031)) = box27686_23_gram175_run0 := by decide +kernel

private theorem box27686_23_gram175_run : box27686_23_gram173_right.bind (run row27686Orientation.signs 27 0xa09797a490a4a09497a3a983a341a490a9409740a094a98398739073a341a04140319840974097a387a3a983a4718471a37143717031) = box27686_23_gram175_run0 :=
  box27686_23_gram175_run0_eq

def box27686_23_gram175 : Tree 12 := .close 27 0xa09797a490a4a09497a3a983a341a490a9409740a094a98398739073a341a04140319840974097a387a3a983a4718471a37143717031
private theorem box27686_23_gram175_checked : box27686_23_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram175_run (by decide +kernel)

def box27686_23_gram173 : Tree 12 := .split 28 0x84939840847184a78793984084a787938493984084a787938493984084a787938493984084a78793849380739871a94087a3a341a471a051 1 7 (-128344129568447) box27686_23_gram174 box27686_23_gram175
private theorem box27686_23_gram173_checked : box27686_23_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram173_run box27686_23_gram173_left_eq box27686_23_gram173_right_eq box27686_23_gram174_checked box27686_23_gram175_checked

def box27686_23_gram171 : Tree 12 := .split 10 0x8091917397409073974091409073974050737031 1 10 (128517674419536) box27686_23_gram172 box27686_23_gram173
private theorem box27686_23_gram171_checked : box27686_23_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram171_run box27686_23_gram171_left_eq box27686_23_gram171_right_eq box27686_23_gram172_checked box27686_23_gram173_checked

def box27686_23_gram165 : Tree 12 := .split 4 0x4031a47143719741 3 7 (-16666236474296) box27686_23_gram166 box27686_23_gram171
private theorem box27686_23_gram165_checked : box27686_23_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram165_run box27686_23_gram165_left_eq box27686_23_gram165_right_eq box27686_23_gram166_checked box27686_23_gram171_checked

def box27686_23_gram157 : Tree 12 := .split 5 0xa341437575a154a1a941 1 7 (-139556790374808) box27686_23_gram158 box27686_23_gram165
theorem box27686_23_gram157_checked : box27686_23_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram157_run box27686_23_gram157_left_eq box27686_23_gram157_right_eq box27686_23_gram158_checked box27686_23_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
