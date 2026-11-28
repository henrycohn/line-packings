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
private def box27686_23_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram155_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_23_gram205_run0 : Option (Grid 12) := box27686_23_gram205_run0Rows.map Grid.ofRows
private theorem box27686_23_gram205_run0_eq : (box27686_23_gram155_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_23_gram205_run0 := by decide +kernel

private theorem box27686_23_gram205_run : box27686_23_gram155_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_23_gram205_run0 :=
  box27686_23_gram205_run0_eq

private def box27686_23_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram205_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram205_left : Option (Grid 12) := box27686_23_gram205_leftRows.map Grid.ofRows
private theorem box27686_23_gram205_left_eq : splitChild? row27686Orientation.signs box27686_23_gram205_run0 0 0 1 10 (139903880076989) false = box27686_23_gram205_left := by decide +kernel

private def box27686_23_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram205_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram205_right : Option (Grid 12) := box27686_23_gram205_rightRows.map Grid.ofRows
private theorem box27686_23_gram205_right_eq : splitChild? row27686Orientation.signs box27686_23_gram205_run0 0 0 1 10 (139903880076989) true = box27686_23_gram205_right := by decide +kernel

private def box27686_23_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram205_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_23_gram206_run0 : Option (Grid 12) := box27686_23_gram206_run0Rows.map Grid.ofRows
private theorem box27686_23_gram206_run0_eq : (box27686_23_gram205_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_23_gram206_run0 := by decide +kernel

private theorem box27686_23_gram206_run : box27686_23_gram205_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_23_gram206_run0 :=
  box27686_23_gram206_run0_eq

private def box27686_23_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram206_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram206_left : Option (Grid 12) := box27686_23_gram206_leftRows.map Grid.ofRows
private theorem box27686_23_gram206_left_eq : splitChild? row27686Orientation.signs box27686_23_gram206_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram206_left := by decide +kernel

private def box27686_23_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram206_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram206_right : Option (Grid 12) := box27686_23_gram206_rightRows.map Grid.ofRows
private theorem box27686_23_gram206_right_eq : splitChild? row27686Orientation.signs box27686_23_gram206_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram206_right := by decide +kernel

private def box27686_23_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram206_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031))).map Grid.toRows)
private def box27686_23_gram207_run0 : Option (Grid 12) := box27686_23_gram207_run0Rows.map Grid.ofRows
private theorem box27686_23_gram207_run0_eq : (box27686_23_gram206_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031)) = box27686_23_gram207_run0 := by decide +kernel

private theorem box27686_23_gram207_run : box27686_23_gram206_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031) = box27686_23_gram207_run0 :=
  box27686_23_gram207_run0_eq

private def box27686_23_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram207_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram207_left : Option (Grid 12) := box27686_23_gram207_leftRows.map Grid.ofRows
private theorem box27686_23_gram207_left_eq : splitChild? row27686Orientation.signs box27686_23_gram207_run0 0 0 3 7 (7006116209494) false = box27686_23_gram207_left := by decide +kernel

private def box27686_23_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram207_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram207_right : Option (Grid 12) := box27686_23_gram207_rightRows.map Grid.ofRows
private theorem box27686_23_gram207_right_eq : splitChild? row27686Orientation.signs box27686_23_gram207_run0 0 0 3 7 (7006116209494) true = box27686_23_gram207_right := by decide +kernel

private def box27686_23_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram207_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031))).map Grid.toRows)
private def box27686_23_gram208_run0 : Option (Grid 12) := box27686_23_gram208_run0Rows.map Grid.ofRows
private theorem box27686_23_gram208_run0_eq : (box27686_23_gram207_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031)) = box27686_23_gram208_run0 := by decide +kernel

private theorem box27686_23_gram208_run : box27686_23_gram207_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031) = box27686_23_gram208_run0 :=
  box27686_23_gram208_run0_eq

private def box27686_23_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram208_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram208_left : Option (Grid 12) := box27686_23_gram208_leftRows.map Grid.ofRows
private theorem box27686_23_gram208_left_eq : splitChild? row27686Orientation.signs box27686_23_gram208_run0 0 0 1 10 (128517674419536) false = box27686_23_gram208_left := by decide +kernel

private def box27686_23_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram208_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram208_right : Option (Grid 12) := box27686_23_gram208_rightRows.map Grid.ofRows
private theorem box27686_23_gram208_right_eq : splitChild? row27686Orientation.signs box27686_23_gram208_run0 0 0 1 10 (128517674419536) true = box27686_23_gram208_right := by decide +kernel

private def box27686_23_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram208_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a490987087a3a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_23_gram209_run0 : Option (Grid 12) := box27686_23_gram209_run0Rows.map Grid.ofRows
private theorem box27686_23_gram209_run0_eq : (box27686_23_gram208_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a490987087a3a983a073a471a051a3419870)) = box27686_23_gram209_run0 := by decide +kernel

private theorem box27686_23_gram209_run : box27686_23_gram208_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a490987087a3a983a073a471a051a3419870) = box27686_23_gram209_run0 :=
  box27686_23_gram209_run0_eq

def box27686_23_gram209 : Tree 12 := .close 13 0xa094a983a073a341a490987087a3a983a073a471a051a3419870
private theorem box27686_23_gram209_checked : box27686_23_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram209_run (by decide +kernel)

private def box27686_23_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram208_right.bind (run row27686Orientation.signs 5 0x87939870807387a3a341))).map Grid.toRows)
private def box27686_23_gram210_run0 : Option (Grid 12) := box27686_23_gram210_run0Rows.map Grid.ofRows
private theorem box27686_23_gram210_run0_eq : (box27686_23_gram208_right.bind (run row27686Orientation.signs 5 0x87939870807387a3a341)) = box27686_23_gram210_run0 := by decide +kernel

private theorem box27686_23_gram210_run : box27686_23_gram208_right.bind (run row27686Orientation.signs 5 0x87939870807387a3a341) = box27686_23_gram210_run0 :=
  box27686_23_gram210_run0_eq

private def box27686_23_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram210_run0 0 0 1 7 (-150769451181170) false).map Grid.toRows)
private def box27686_23_gram210_left : Option (Grid 12) := box27686_23_gram210_leftRows.map Grid.ofRows
private theorem box27686_23_gram210_left_eq : splitChild? row27686Orientation.signs box27686_23_gram210_run0 0 0 1 7 (-150769451181170) false = box27686_23_gram210_left := by decide +kernel

private def box27686_23_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram210_run0 0 0 1 7 (-150769451181170) true).map Grid.toRows)
private def box27686_23_gram210_right : Option (Grid 12) := box27686_23_gram210_rightRows.map Grid.ofRows
private theorem box27686_23_gram210_right_eq : splitChild? row27686Orientation.signs box27686_23_gram210_run0 0 0 1 7 (-150769451181170) true = box27686_23_gram210_right := by decide +kernel

private def box27686_23_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram210_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_23_gram211_run0 : Option (Grid 12) := box27686_23_gram211_run0Rows.map Grid.ofRows
private theorem box27686_23_gram211_run0_eq : (box27686_23_gram210_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_23_gram211_run0 := by decide +kernel

private theorem box27686_23_gram211_run : box27686_23_gram210_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_23_gram211_run0 :=
  box27686_23_gram211_run0_eq

def box27686_23_gram211 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_23_gram211_checked : box27686_23_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram211_run (by decide +kernel)

private def box27686_23_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram210_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_23_gram212_run0 : Option (Grid 12) := box27686_23_gram212_run0Rows.map Grid.ofRows
private theorem box27686_23_gram212_run0_eq : (box27686_23_gram210_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_23_gram212_run0 := by decide +kernel

private theorem box27686_23_gram212_run : box27686_23_gram210_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_23_gram212_run0 :=
  box27686_23_gram212_run0_eq

def box27686_23_gram212 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_23_gram212_checked : box27686_23_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram212_run (by decide +kernel)

def box27686_23_gram210 : Tree 12 := .split 5 0x87939870807387a3a341 1 7 (-150769451181170) box27686_23_gram211 box27686_23_gram212
private theorem box27686_23_gram210_checked : box27686_23_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram210_run box27686_23_gram210_left_eq box27686_23_gram210_right_eq box27686_23_gram211_checked box27686_23_gram212_checked

def box27686_23_gram208 : Tree 12 := .split 10 0x879398709740907380734031974087a343717031 1 10 (128517674419536) box27686_23_gram209 box27686_23_gram210
private theorem box27686_23_gram208_checked : box27686_23_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram208_run box27686_23_gram208_left_eq box27686_23_gram208_right_eq box27686_23_gram209_checked box27686_23_gram210_checked

private def box27686_23_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram207_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031))).map Grid.toRows)
private def box27686_23_gram213_run0 : Option (Grid 12) := box27686_23_gram213_run0Rows.map Grid.ofRows
private theorem box27686_23_gram213_run0_eq : (box27686_23_gram207_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031)) = box27686_23_gram213_run0 := by decide +kernel

private theorem box27686_23_gram213_run : box27686_23_gram207_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031) = box27686_23_gram213_run0 :=
  box27686_23_gram213_run0_eq

def box27686_23_gram213 : Tree 12 := .close 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031
private theorem box27686_23_gram213_checked : box27686_23_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram213_run (by decide +kernel)

def box27686_23_gram207 : Tree 12 := .split 6 0x87a3a051a3415073a4717031 3 7 (7006116209494) box27686_23_gram208 box27686_23_gram213
private theorem box27686_23_gram207_checked : box27686_23_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram207_run box27686_23_gram207_left_eq box27686_23_gram207_right_eq box27686_23_gram208_checked box27686_23_gram213_checked

private def box27686_23_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram206_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_23_gram214_run0 : Option (Grid 12) := box27686_23_gram214_run0Rows.map Grid.ofRows
private theorem box27686_23_gram214_run0_eq : (box27686_23_gram206_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_23_gram214_run0 := by decide +kernel

private theorem box27686_23_gram214_run : box27686_23_gram206_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_23_gram214_run0 :=
  box27686_23_gram214_run0_eq

private def box27686_23_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram214_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram214_left : Option (Grid 12) := box27686_23_gram214_leftRows.map Grid.ofRows
private theorem box27686_23_gram214_left_eq : splitChild? row27686Orientation.signs box27686_23_gram214_run0 0 0 3 7 (7006116209494) false = box27686_23_gram214_left := by decide +kernel

private def box27686_23_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram214_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram214_right : Option (Grid 12) := box27686_23_gram214_rightRows.map Grid.ofRows
private theorem box27686_23_gram214_right_eq : splitChild? row27686Orientation.signs box27686_23_gram214_run0 0 0 3 7 (7006116209494) true = box27686_23_gram214_right := by decide +kernel

private def box27686_23_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram214_left.bind (run row27686Orientation.signs 10 0x9740917390739740907340319740507343717031))).map Grid.toRows)
private def box27686_23_gram215_run0 : Option (Grid 12) := box27686_23_gram215_run0Rows.map Grid.ofRows
private theorem box27686_23_gram215_run0_eq : (box27686_23_gram214_left.bind (run row27686Orientation.signs 10 0x9740917390739740907340319740507343717031)) = box27686_23_gram215_run0 := by decide +kernel

private theorem box27686_23_gram215_run : box27686_23_gram214_left.bind (run row27686Orientation.signs 10 0x9740917390739740907340319740507343717031) = box27686_23_gram215_run0 :=
  box27686_23_gram215_run0_eq

private def box27686_23_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram215_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram215_left : Option (Grid 12) := box27686_23_gram215_leftRows.map Grid.ofRows
private theorem box27686_23_gram215_left_eq : splitChild? row27686Orientation.signs box27686_23_gram215_run0 0 0 1 10 (128517674419536) false = box27686_23_gram215_left := by decide +kernel

private def box27686_23_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram215_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram215_right : Option (Grid 12) := box27686_23_gram215_rightRows.map Grid.ofRows
private theorem box27686_23_gram215_right_eq : splitChild? row27686Orientation.signs box27686_23_gram215_run0 0 0 1 10 (128517674419536) true = box27686_23_gram215_right := by decide +kernel

private def box27686_23_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram215_left.bind (run row27686Orientation.signs 32 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a797a387a387938493a9838073a341a490984084a787938493a9838073984084a7879384939870879380739870a94087a38073a341a04187a3a471a371a051a341))).map Grid.toRows)
private def box27686_23_gram216_run0 : Option (Grid 12) := box27686_23_gram216_run0Rows.map Grid.ofRows
private theorem box27686_23_gram216_run0_eq : (box27686_23_gram215_left.bind (run row27686Orientation.signs 32 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a797a387a387938493a9838073a341a490984084a787938493a9838073984084a7879384939870879380739870a94087a38073a341a04187a3a471a371a051a341)) = box27686_23_gram216_run0 := by decide +kernel

private def box27686_23_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram216_run0.bind (run row27686Orientation.signs 22 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a7))).map Grid.toRows)
private def box27686_23_gram216_run32 : Option (Grid 12) := box27686_23_gram216_run32Rows.map Grid.ofRows
private theorem box27686_23_gram216_run32_eq : (box27686_23_gram216_run0.bind (run row27686Orientation.signs 22 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a7)) = box27686_23_gram216_run32 := by decide +kernel

private theorem box27686_23_gram216_run : box27686_23_gram215_left.bind (run row27686Orientation.signs 54 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a797a387a387938493a9838073a341a490984084a787938493a9838073984084a7879384939870879380739870a94087a38073a341a04187a3a471a371a051a341) = box27686_23_gram216_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a797a387a387938493a9838073a341a490984084a787938493a9838073984084a7879384939870879380739870a94087a38073a341a04187a3a471a371a051a341 box27686_23_gram216_run0_eq (box27686_23_gram216_run32_eq)

def box27686_23_gram216 : Tree 12 := .close 54 0x721070a880a7a0948793a98390738073a341a490984084a797a387a387938493a9839073a341a490984084a797a387a387938493a9838073a341a490984084a787938493a9838073984084a7879384939870879380739870a94087a38073a341a04187a3a471a371a051a341
private theorem box27686_23_gram216_checked : box27686_23_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram216_run (by decide +kernel)

private def box27686_23_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram215_right.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_23_gram217_run0 : Option (Grid 12) := box27686_23_gram217_run0Rows.map Grid.ofRows
private theorem box27686_23_gram217_run0_eq : (box27686_23_gram215_right.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_23_gram217_run0 := by decide +kernel

private theorem box27686_23_gram217_run : box27686_23_gram215_right.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_23_gram217_run0 :=
  box27686_23_gram217_run0_eq

private def box27686_23_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram217_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram217_left : Option (Grid 12) := box27686_23_gram217_leftRows.map Grid.ofRows
private theorem box27686_23_gram217_left_eq : splitChild? row27686Orientation.signs box27686_23_gram217_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram217_left := by decide +kernel

private def box27686_23_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram217_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram217_right : Option (Grid 12) := box27686_23_gram217_rightRows.map Grid.ofRows
private theorem box27686_23_gram217_right_eq : splitChild? row27686Orientation.signs box27686_23_gram217_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram217_right := by decide +kernel

private def box27686_23_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram217_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031))).map Grid.toRows)
private def box27686_23_gram218_run0 : Option (Grid 12) := box27686_23_gram218_run0Rows.map Grid.ofRows
private theorem box27686_23_gram218_run0_eq : (box27686_23_gram217_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031)) = box27686_23_gram218_run0 := by decide +kernel

private theorem box27686_23_gram218_run : box27686_23_gram217_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031) = box27686_23_gram218_run0 :=
  box27686_23_gram218_run0_eq

def box27686_23_gram218 : Tree 12 := .close 10 0xa094a983a3419870a07390738073a47143717031
private theorem box27686_23_gram218_checked : box27686_23_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram218_run (by decide +kernel)

private def box27686_23_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram217_right.bind (run row27686Orientation.signs 23 0x40a940a880a7a09480a38493a983a341a0414031a940984084a787a387938493a07380739871a471a37143717031))).map Grid.toRows)
private def box27686_23_gram219_run0 : Option (Grid 12) := box27686_23_gram219_run0Rows.map Grid.ofRows
private theorem box27686_23_gram219_run0_eq : (box27686_23_gram217_right.bind (run row27686Orientation.signs 23 0x40a940a880a7a09480a38493a983a341a0414031a940984084a787a387938493a07380739871a471a37143717031)) = box27686_23_gram219_run0 := by decide +kernel

private theorem box27686_23_gram219_run : box27686_23_gram217_right.bind (run row27686Orientation.signs 23 0x40a940a880a7a09480a38493a983a341a0414031a940984084a787a387938493a07380739871a471a37143717031) = box27686_23_gram219_run0 :=
  box27686_23_gram219_run0_eq

def box27686_23_gram219 : Tree 12 := .close 23 0x40a940a880a7a09480a38493a983a341a0414031a940984084a787a387938493a07380739871a471a37143717031
private theorem box27686_23_gram219_checked : box27686_23_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram219_run (by decide +kernel)

def box27686_23_gram217 : Tree 12 := .split 3 0x87a3a341a471 1 7 (-128344129568447) box27686_23_gram218 box27686_23_gram219
private theorem box27686_23_gram217_checked : box27686_23_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram217_run box27686_23_gram217_left_eq box27686_23_gram217_right_eq box27686_23_gram218_checked box27686_23_gram219_checked

def box27686_23_gram215 : Tree 12 := .split 10 0x9740917390739740907340319740507343717031 1 10 (128517674419536) box27686_23_gram216 box27686_23_gram217
private theorem box27686_23_gram215_checked : box27686_23_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram215_run box27686_23_gram215_left_eq box27686_23_gram215_right_eq box27686_23_gram216_checked box27686_23_gram217_checked

private def box27686_23_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram214_right.bind (run row27686Orientation.signs 13 0x907397409073974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_23_gram220_run0 : Option (Grid 12) := box27686_23_gram220_run0Rows.map Grid.ofRows
private theorem box27686_23_gram220_run0_eq : (box27686_23_gram214_right.bind (run row27686Orientation.signs 13 0x907397409073974090738073974087a3a3414031507343717031)) = box27686_23_gram220_run0 := by decide +kernel

private theorem box27686_23_gram220_run : box27686_23_gram214_right.bind (run row27686Orientation.signs 13 0x907397409073974090738073974087a3a3414031507343717031) = box27686_23_gram220_run0 :=
  box27686_23_gram220_run0_eq

private def box27686_23_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram220_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram220_left : Option (Grid 12) := box27686_23_gram220_leftRows.map Grid.ofRows
private theorem box27686_23_gram220_left_eq : splitChild? row27686Orientation.signs box27686_23_gram220_run0 0 0 1 10 (128517674419536) false = box27686_23_gram220_left := by decide +kernel

private def box27686_23_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram220_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram220_right : Option (Grid 12) := box27686_23_gram220_rightRows.map Grid.ofRows
private theorem box27686_23_gram220_right_eq : splitChild? row27686Orientation.signs box27686_23_gram220_run0 0 0 1 10 (128517674419536) true = box27686_23_gram220_right := by decide +kernel

private def box27686_23_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram220_left.bind (run row27686Orientation.signs 16 0xa094a9839873a341a490987087a38793a983a073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram221_run0 : Option (Grid 12) := box27686_23_gram221_run0Rows.map Grid.ofRows
private theorem box27686_23_gram221_run0_eq : (box27686_23_gram220_left.bind (run row27686Orientation.signs 16 0xa094a9839873a341a490987087a38793a983a073a341987087a3a471a051a341)) = box27686_23_gram221_run0 := by decide +kernel

private theorem box27686_23_gram221_run : box27686_23_gram220_left.bind (run row27686Orientation.signs 16 0xa094a9839873a341a490987087a38793a983a073a341987087a3a471a051a341) = box27686_23_gram221_run0 :=
  box27686_23_gram221_run0_eq

def box27686_23_gram221 : Tree 12 := .close 16 0xa094a9839873a341a490987087a38793a983a073a341987087a3a471a051a341
private theorem box27686_23_gram221_checked : box27686_23_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram221_run (by decide +kernel)

private def box27686_23_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram220_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a341a49090a3a9839873a073a341a49097a3a983a073a341a490a98398a0984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram222_run0 : Option (Grid 12) := box27686_23_gram222_run0Rows.map Grid.ofRows
private theorem box27686_23_gram222_run0_eq : (box27686_23_gram220_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a341a49090a3a9839873a073a341a49097a3a983a073a341a490a98398a0984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341)) = box27686_23_gram222_run0 := by decide +kernel

private def box27686_23_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram222_run0.bind (run row27686Orientation.signs 2 0xa09490a3))).map Grid.toRows)
private def box27686_23_gram222_run32 : Option (Grid 12) := box27686_23_gram222_run32Rows.map Grid.ofRows
private theorem box27686_23_gram222_run32_eq : (box27686_23_gram222_run0.bind (run row27686Orientation.signs 2 0xa09490a3)) = box27686_23_gram222_run32 := by decide +kernel

private theorem box27686_23_gram222_run : box27686_23_gram220_right.bind (run row27686Orientation.signs 34 0xa09490a3a983a341a49090a3a9839873a073a341a49097a3a983a073a341a490a98398a0984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341) = box27686_23_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa09490a3a983a341a49090a3a9839873a073a341a49097a3a983a073a341a490a98398a0984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341 box27686_23_gram222_run0_eq (box27686_23_gram222_run32_eq)

def box27686_23_gram222 : Tree 12 := .close 34 0xa09490a3a983a341a49090a3a9839873a073a341a49097a3a983a073a341a490a98398a0984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_23_gram222_checked : box27686_23_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram222_run (by decide +kernel)

def box27686_23_gram220 : Tree 12 := .split 13 0x907397409073974090738073974087a3a3414031507343717031 1 10 (128517674419536) box27686_23_gram221 box27686_23_gram222
private theorem box27686_23_gram220_checked : box27686_23_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram220_run box27686_23_gram220_left_eq box27686_23_gram220_right_eq box27686_23_gram221_checked box27686_23_gram222_checked

def box27686_23_gram214 : Tree 12 := .split 2 0xa4719741 3 7 (7006116209494) box27686_23_gram215 box27686_23_gram220
private theorem box27686_23_gram214_checked : box27686_23_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram214_run box27686_23_gram214_left_eq box27686_23_gram214_right_eq box27686_23_gram215_checked box27686_23_gram220_checked

def box27686_23_gram206 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139556790374808) box27686_23_gram207 box27686_23_gram214
private theorem box27686_23_gram206_checked : box27686_23_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram206_run box27686_23_gram206_left_eq box27686_23_gram206_right_eq box27686_23_gram207_checked box27686_23_gram214_checked

private def box27686_23_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram205_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_23_gram223_run0 : Option (Grid 12) := box27686_23_gram223_run0Rows.map Grid.ofRows
private theorem box27686_23_gram223_run0_eq : (box27686_23_gram205_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_23_gram223_run0 := by decide +kernel

private theorem box27686_23_gram223_run : box27686_23_gram205_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_23_gram223_run0 :=
  box27686_23_gram223_run0_eq

private def box27686_23_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram223_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram223_left : Option (Grid 12) := box27686_23_gram223_leftRows.map Grid.ofRows
private theorem box27686_23_gram223_left_eq : splitChild? row27686Orientation.signs box27686_23_gram223_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram223_left := by decide +kernel

private def box27686_23_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram223_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram223_right : Option (Grid 12) := box27686_23_gram223_rightRows.map Grid.ofRows
private theorem box27686_23_gram223_right_eq : splitChild? row27686Orientation.signs box27686_23_gram223_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram223_right := by decide +kernel

private def box27686_23_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram223_left.bind (run row27686Orientation.signs 4 0x87a3a34195747531))).map Grid.toRows)
private def box27686_23_gram224_run0 : Option (Grid 12) := box27686_23_gram224_run0Rows.map Grid.ofRows
private theorem box27686_23_gram224_run0_eq : (box27686_23_gram223_left.bind (run row27686Orientation.signs 4 0x87a3a34195747531)) = box27686_23_gram224_run0 := by decide +kernel

private theorem box27686_23_gram224_run : box27686_23_gram223_left.bind (run row27686Orientation.signs 4 0x87a3a34195747531) = box27686_23_gram224_run0 :=
  box27686_23_gram224_run0_eq

private def box27686_23_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram224_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram224_left : Option (Grid 12) := box27686_23_gram224_leftRows.map Grid.ofRows
private theorem box27686_23_gram224_left_eq : splitChild? row27686Orientation.signs box27686_23_gram224_run0 0 0 3 7 (7006116209494) false = box27686_23_gram224_left := by decide +kernel

private def box27686_23_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram224_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram224_right : Option (Grid 12) := box27686_23_gram224_rightRows.map Grid.ofRows
private theorem box27686_23_gram224_right_eq : splitChild? row27686Orientation.signs box27686_23_gram224_run0 0 0 3 7 (7006116209494) true = box27686_23_gram224_right := by decide +kernel

private def box27686_23_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram224_left.bind (run row27686Orientation.signs 20 0xb783b3988793987391739870974087a3879390738073a35140319870974087a38073507343717031))).map Grid.toRows)
private def box27686_23_gram225_run0 : Option (Grid 12) := box27686_23_gram225_run0Rows.map Grid.ofRows
private theorem box27686_23_gram225_run0_eq : (box27686_23_gram224_left.bind (run row27686Orientation.signs 20 0xb783b3988793987391739870974087a3879390738073a35140319870974087a38073507343717031)) = box27686_23_gram225_run0 := by decide +kernel

private theorem box27686_23_gram225_run : box27686_23_gram224_left.bind (run row27686Orientation.signs 20 0xb783b3988793987391739870974087a3879390738073a35140319870974087a38073507343717031) = box27686_23_gram225_run0 :=
  box27686_23_gram225_run0_eq

private def box27686_23_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram225_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram225_left : Option (Grid 12) := box27686_23_gram225_leftRows.map Grid.ofRows
private theorem box27686_23_gram225_left_eq : splitChild? row27686Orientation.signs box27686_23_gram225_run0 0 0 1 10 (151290085734442) false = box27686_23_gram225_left := by decide +kernel

private def box27686_23_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram225_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram225_right : Option (Grid 12) := box27686_23_gram225_rightRows.map Grid.ofRows
private theorem box27686_23_gram225_right_eq : splitChild? row27686Orientation.signs box27686_23_gram225_run0 0 0 1 10 (151290085734442) true = box27686_23_gram225_right := by decide +kernel

private def box27686_23_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram225_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_23_gram226_run0 : Option (Grid 12) := box27686_23_gram226_run0Rows.map Grid.ofRows
private theorem box27686_23_gram226_run0_eq : (box27686_23_gram225_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_23_gram226_run0 := by decide +kernel

private theorem box27686_23_gram226_run : box27686_23_gram225_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_23_gram226_run0 :=
  box27686_23_gram226_run0_eq

private def box27686_23_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram226_run0 0 0 1 7 (-150769451181170) false).map Grid.toRows)
private def box27686_23_gram226_left : Option (Grid 12) := box27686_23_gram226_leftRows.map Grid.ofRows
private theorem box27686_23_gram226_left_eq : splitChild? row27686Orientation.signs box27686_23_gram226_run0 0 0 1 7 (-150769451181170) false = box27686_23_gram226_left := by decide +kernel

private def box27686_23_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram226_run0 0 0 1 7 (-150769451181170) true).map Grid.toRows)
private def box27686_23_gram226_right : Option (Grid 12) := box27686_23_gram226_rightRows.map Grid.ofRows
private theorem box27686_23_gram226_right_eq : splitChild? row27686Orientation.signs box27686_23_gram226_run0 0 0 1 7 (-150769451181170) true = box27686_23_gram226_right := by decide +kernel

private def box27686_23_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram226_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_23_gram227_run0 : Option (Grid 12) := box27686_23_gram227_run0Rows.map Grid.ofRows
private theorem box27686_23_gram227_run0_eq : (box27686_23_gram226_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_23_gram227_run0 := by decide +kernel

private theorem box27686_23_gram227_run : box27686_23_gram226_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_23_gram227_run0 :=
  box27686_23_gram227_run0_eq

def box27686_23_gram227 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_23_gram227_checked : box27686_23_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram226_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram227_run (by decide +kernel)

private def box27686_23_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram226_right.bind (run row27686Orientation.signs 12 0xa983a341a490a940a983a0739073a3414031a47143717031))).map Grid.toRows)
private def box27686_23_gram228_run0 : Option (Grid 12) := box27686_23_gram228_run0Rows.map Grid.ofRows
private theorem box27686_23_gram228_run0_eq : (box27686_23_gram226_right.bind (run row27686Orientation.signs 12 0xa983a341a490a940a983a0739073a3414031a47143717031)) = box27686_23_gram228_run0 := by decide +kernel

private theorem box27686_23_gram228_run : box27686_23_gram226_right.bind (run row27686Orientation.signs 12 0xa983a341a490a940a983a0739073a3414031a47143717031) = box27686_23_gram228_run0 :=
  box27686_23_gram228_run0_eq

def box27686_23_gram228 : Tree 12 := .close 12 0xa983a341a490a940a983a0739073a3414031a47143717031
private theorem box27686_23_gram228_checked : box27686_23_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram226_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram228_run (by decide +kernel)

def box27686_23_gram226 : Tree 12 := .split 1 0xa051 1 7 (-150769451181170) box27686_23_gram227 box27686_23_gram228
private theorem box27686_23_gram226_checked : box27686_23_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram226_run box27686_23_gram226_left_eq box27686_23_gram226_right_eq box27686_23_gram227_checked box27686_23_gram228_checked

private def box27686_23_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram225_right.bind (run row27686Orientation.signs 32 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a375a154a1a471a451a351a051))).map Grid.toRows)
private def box27686_23_gram229_run0 : Option (Grid 12) := box27686_23_gram229_run0Rows.map Grid.ofRows
private theorem box27686_23_gram229_run0_eq : (box27686_23_gram225_right.bind (run row27686Orientation.signs 32 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a375a154a1a471a451a351a051)) = box27686_23_gram229_run0 := by decide +kernel

private def box27686_23_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram229_run0.bind (run row27686Orientation.signs 14 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193))).map Grid.toRows)
private def box27686_23_gram229_run32 : Option (Grid 12) := box27686_23_gram229_run32Rows.map Grid.ofRows
private theorem box27686_23_gram229_run32_eq : (box27686_23_gram229_run0.bind (run row27686Orientation.signs 14 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193)) = box27686_23_gram229_run32 := by decide +kernel

private theorem box27686_23_gram229_run : box27686_23_gram225_right.bind (run row27686Orientation.signs 46 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a375a154a1a471a451a351a051) = box27686_23_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a375a154a1a471a451a351a051 box27686_23_gram229_run0_eq (box27686_23_gram229_run32_eq)

def box27686_23_gram229 : Tree 12 := .close 46 0xa1949174917397a0a490a940a9b89873ba81b19891a587a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a375a154a1a471a451a351a051
private theorem box27686_23_gram229_checked : box27686_23_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram229_run (by decide +kernel)

def box27686_23_gram225 : Tree 12 := .split 20 0xb783b3988793987391739870974087a3879390738073a35140319870974087a38073507343717031 1 10 (151290085734442) box27686_23_gram226 box27686_23_gram229
private theorem box27686_23_gram225_checked : box27686_23_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram225_run box27686_23_gram225_left_eq box27686_23_gram225_right_eq box27686_23_gram226_checked box27686_23_gram229_checked

private def box27686_23_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram224_right.bind (run row27686Orientation.signs 11 0x73a8a375879375a175319870974071a5807375317031))).map Grid.toRows)
private def box27686_23_gram230_run0 : Option (Grid 12) := box27686_23_gram230_run0Rows.map Grid.ofRows
private theorem box27686_23_gram230_run0_eq : (box27686_23_gram224_right.bind (run row27686Orientation.signs 11 0x73a8a375879375a175319870974071a5807375317031)) = box27686_23_gram230_run0 := by decide +kernel

private theorem box27686_23_gram230_run : box27686_23_gram224_right.bind (run row27686Orientation.signs 11 0x73a8a375879375a175319870974071a5807375317031) = box27686_23_gram230_run0 :=
  box27686_23_gram230_run0_eq

def box27686_23_gram230 : Tree 12 := .close 11 0x73a8a375879375a175319870974071a5807375317031
private theorem box27686_23_gram230_checked : box27686_23_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram230_run (by decide +kernel)

def box27686_23_gram224 : Tree 12 := .split 4 0x87a3a34195747531 3 7 (7006116209494) box27686_23_gram225 box27686_23_gram230
private theorem box27686_23_gram224_checked : box27686_23_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram224_run box27686_23_gram224_left_eq box27686_23_gram224_right_eq box27686_23_gram225_checked box27686_23_gram230_checked

private def box27686_23_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram223_right.bind (run row27686Orientation.signs 3 0x9541a4719741))).map Grid.toRows)
private def box27686_23_gram231_run0 : Option (Grid 12) := box27686_23_gram231_run0Rows.map Grid.ofRows
private theorem box27686_23_gram231_run0_eq : (box27686_23_gram223_right.bind (run row27686Orientation.signs 3 0x9541a4719741)) = box27686_23_gram231_run0 := by decide +kernel

private theorem box27686_23_gram231_run : box27686_23_gram223_right.bind (run row27686Orientation.signs 3 0x9541a4719741) = box27686_23_gram231_run0 :=
  box27686_23_gram231_run0_eq

private def box27686_23_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram231_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram231_left : Option (Grid 12) := box27686_23_gram231_leftRows.map Grid.ofRows
private theorem box27686_23_gram231_left_eq : splitChild? row27686Orientation.signs box27686_23_gram231_run0 0 0 3 7 (7006116209494) false = box27686_23_gram231_left := by decide +kernel

private def box27686_23_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram231_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram231_right : Option (Grid 12) := box27686_23_gram231_rightRows.map Grid.ofRows
private theorem box27686_23_gram231_right_eq : splitChild? row27686Orientation.signs box27686_23_gram231_run0 0 0 3 7 (7006116209494) true = box27686_23_gram231_right := by decide +kernel

private def box27686_23_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram231_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_23_gram232_run0 : Option (Grid 12) := box27686_23_gram232_run0Rows.map Grid.ofRows
private theorem box27686_23_gram232_run0_eq : (box27686_23_gram231_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_23_gram232_run0 := by decide +kernel

private theorem box27686_23_gram232_run : box27686_23_gram231_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_23_gram232_run0 :=
  box27686_23_gram232_run0_eq

private def box27686_23_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram232_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram232_left : Option (Grid 12) := box27686_23_gram232_leftRows.map Grid.ofRows
private theorem box27686_23_gram232_left_eq : splitChild? row27686Orientation.signs box27686_23_gram232_run0 0 0 1 10 (151290085734442) false = box27686_23_gram232_left := by decide +kernel

private def box27686_23_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram232_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram232_right : Option (Grid 12) := box27686_23_gram232_rightRows.map Grid.ofRows
private theorem box27686_23_gram232_right_eq : splitChild? row27686Orientation.signs box27686_23_gram232_run0 0 0 1 10 (151290085734442) true = box27686_23_gram232_right := by decide +kernel

private def box27686_23_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram232_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073984084a787938493807398a3a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_23_gram233_run0 : Option (Grid 12) := box27686_23_gram233_run0Rows.map Grid.ofRows
private theorem box27686_23_gram233_run0_eq : (box27686_23_gram232_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073984084a787938493807398a3a94087a3a341a041a471a051)) = box27686_23_gram233_run0 := by decide +kernel

private theorem box27686_23_gram233_run : box27686_23_gram232_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073984084a787938493807398a3a94087a3a341a041a471a051) = box27686_23_gram233_run0 :=
  box27686_23_gram233_run0_eq

private def box27686_23_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram233_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram233_left : Option (Grid 12) := box27686_23_gram233_leftRows.map Grid.ofRows
private theorem box27686_23_gram233_left_eq : splitChild? row27686Orientation.signs box27686_23_gram233_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram233_left := by decide +kernel

private def box27686_23_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram233_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram233_right : Option (Grid 12) := box27686_23_gram233_rightRows.map Grid.ofRows
private theorem box27686_23_gram233_right_eq : splitChild? row27686Orientation.signs box27686_23_gram233_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram233_right := by decide +kernel

private def box27686_23_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram233_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9b7a8b375b79497a3ba83a983b783b573a341a490a9409740b3a9b3988793a983b78398739073a341a0414031a9409840974084a787a387938493a0739073807375a1a471a371437170319840))).map Grid.toRows)
private def box27686_23_gram234_run0 : Option (Grid 12) := box27686_23_gram234_run0Rows.map Grid.ofRows
private theorem box27686_23_gram234_run0_eq : (box27686_23_gram233_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9b7a8b375b79497a3ba83a983b783b573a341a490a9409740b3a9b3988793a983b78398739073a341a0414031a9409840974084a787a387938493a0739073807375a1a471a371437170319840)) = box27686_23_gram234_run0 := by decide +kernel

private def box27686_23_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram234_run0.bind (run row27686Orientation.signs 9 0xb793b753b3a9b7a8b375b79497a3ba83a983))).map Grid.toRows)
private def box27686_23_gram234_run32 : Option (Grid 12) := box27686_23_gram234_run32Rows.map Grid.ofRows
private theorem box27686_23_gram234_run32_eq : (box27686_23_gram234_run0.bind (run row27686Orientation.signs 9 0xb793b753b3a9b7a8b375b79497a3ba83a983)) = box27686_23_gram234_run32 := by decide +kernel

private theorem box27686_23_gram234_run : box27686_23_gram233_left.bind (run row27686Orientation.signs 41 0xb793b753b3a9b7a8b375b79497a3ba83a983b783b573a341a490a9409740b3a9b3988793a983b78398739073a341a0414031a9409840974084a787a387938493a0739073807375a1a471a371437170319840) = box27686_23_gram234_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb793b753b3a9b7a8b375b79497a3ba83a983b783b573a341a490a9409740b3a9b3988793a983b78398739073a341a0414031a9409840974084a787a387938493a0739073807375a1a471a371437170319840 box27686_23_gram234_run0_eq (box27686_23_gram234_run32_eq)

def box27686_23_gram234 : Tree 12 := .close 41 0xb793b753b3a9b7a8b375b79497a3ba83a983b783b573a341a490a9409740b3a9b3988793a983b78398739073a341a0414031a9409840974084a787a387938493a0739073807375a1a471a371437170319840
private theorem box27686_23_gram234_checked : box27686_23_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram234_run (by decide +kernel)

private def box27686_23_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram233_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a3ba73b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a983527390735371a341a041403132709840974075a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram235_run0 : Option (Grid 12) := box27686_23_gram235_run0Rows.map Grid.ofRows
private theorem box27686_23_gram235_run0_eq : (box27686_23_gram233_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a3ba73b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a983527390735371a341a041403132709840974075a1a471847143717031)) = box27686_23_gram235_run0 := by decide +kernel

private def box27686_23_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram235_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b3a9a9b8b7a3ba73))).map Grid.toRows)
private def box27686_23_gram235_run32 : Option (Grid 12) := box27686_23_gram235_run32Rows.map Grid.ofRows
private theorem box27686_23_gram235_run32_eq : (box27686_23_gram235_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b3a9a9b8b7a3ba73)) = box27686_23_gram235_run32 := by decide +kernel

private theorem box27686_23_gram235_run : box27686_23_gram233_right.bind (run row27686Orientation.signs 40 0x52b6b265b573b273b3a9a9b8b7a3ba73b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a983527390735371a341a041403132709840974075a1a471847143717031) = box27686_23_gram235_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b273b3a9a9b8b7a3ba73b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a983527390735371a341a041403132709840974075a1a471847143717031 box27686_23_gram235_run0_eq (box27686_23_gram235_run32_eq)

def box27686_23_gram235 : Tree 12 := .close 40 0x52b6b265b573b273b3a9a9b8b7a3ba73b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a983527390735371a341a041403132709840974075a1a471847143717031
private theorem box27686_23_gram235_checked : box27686_23_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram235_run (by decide +kernel)

def box27686_23_gram233 : Tree 12 := .split 22 0x87938493984084a78793984084a7879384938073984084a787938493807398a3a94087a3a341a041a471a051 1 7 (-128344129568447) box27686_23_gram234 box27686_23_gram235
private theorem box27686_23_gram233_checked : box27686_23_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram233_run box27686_23_gram233_left_eq box27686_23_gram233_right_eq box27686_23_gram234_checked box27686_23_gram235_checked

private def box27686_23_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram232_right.bind (run row27686Orientation.signs 15 0x8793984084938073847184a7879398a3a341a94087a3a471a051a341a041))).map Grid.toRows)
private def box27686_23_gram236_run0 : Option (Grid 12) := box27686_23_gram236_run0Rows.map Grid.ofRows
private theorem box27686_23_gram236_run0_eq : (box27686_23_gram232_right.bind (run row27686Orientation.signs 15 0x8793984084938073847184a7879398a3a341a94087a3a471a051a341a041)) = box27686_23_gram236_run0 := by decide +kernel

private theorem box27686_23_gram236_run : box27686_23_gram232_right.bind (run row27686Orientation.signs 15 0x8793984084938073847184a7879398a3a341a94087a3a471a051a341a041) = box27686_23_gram236_run0 :=
  box27686_23_gram236_run0_eq

private def box27686_23_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram236_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram236_left : Option (Grid 12) := box27686_23_gram236_leftRows.map Grid.ofRows
private theorem box27686_23_gram236_left_eq : splitChild? row27686Orientation.signs box27686_23_gram236_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram236_left := by decide +kernel

private def box27686_23_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram236_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram236_right : Option (Grid 12) := box27686_23_gram236_rightRows.map Grid.ofRows
private theorem box27686_23_gram236_right_eq : splitChild? row27686Orientation.signs box27686_23_gram236_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram236_right := by decide +kernel

private def box27686_23_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram236_left.bind (run row27686Orientation.signs 24 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a0414031974087a39073a47143717031))).map Grid.toRows)
private def box27686_23_gram237_run0 : Option (Grid 12) := box27686_23_gram237_run0Rows.map Grid.ofRows
private theorem box27686_23_gram237_run0_eq : (box27686_23_gram236_left.bind (run row27686Orientation.signs 24 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a0414031974087a39073a47143717031)) = box27686_23_gram237_run0 := by decide +kernel

private theorem box27686_23_gram237_run : box27686_23_gram236_left.bind (run row27686Orientation.signs 24 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a0414031974087a39073a47143717031) = box27686_23_gram237_run0 :=
  box27686_23_gram237_run0_eq

def box27686_23_gram237 : Tree 12 := .close 24 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a0414031974087a39073a47143717031
private theorem box27686_23_gram237_checked : box27686_23_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram236_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram237_run (by decide +kernel)

private def box27686_23_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram236_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193b39898739173a940974087a3527390735371a341a04140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_23_gram238_run0 : Option (Grid 12) := box27686_23_gram238_run0Rows.map Grid.ofRows
private theorem box27686_23_gram238_run0_eq : (box27686_23_gram236_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193b39898739173a940974087a3527390735371a341a04140313270974075a1a47143717031)) = box27686_23_gram238_run0 := by decide +kernel

private theorem box27686_23_gram238_run : box27686_23_gram236_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193b39898739173a940974087a3527390735371a341a04140313270974075a1a47143717031) = box27686_23_gram238_run0 :=
  box27686_23_gram238_run0_eq

def box27686_23_gram238 : Tree 12 := .close 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193b39898739173a940974087a3527390735371a341a04140313270974075a1a47143717031
private theorem box27686_23_gram238_checked : box27686_23_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram236_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram238_run (by decide +kernel)

def box27686_23_gram236 : Tree 12 := .split 15 0x8793984084938073847184a7879398a3a341a94087a3a471a051a341a041 1 7 (-128344129568447) box27686_23_gram237 box27686_23_gram238
private theorem box27686_23_gram236_checked : box27686_23_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram236_run box27686_23_gram236_left_eq box27686_23_gram236_right_eq box27686_23_gram237_checked box27686_23_gram238_checked

def box27686_23_gram232 : Tree 12 := .split 5 0x97404031507343717031 1 10 (151290085734442) box27686_23_gram233 box27686_23_gram236
private theorem box27686_23_gram232_checked : box27686_23_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram232_run box27686_23_gram232_left_eq box27686_23_gram232_right_eq box27686_23_gram233_checked box27686_23_gram236_checked

private def box27686_23_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram231_right.bind (run row27686Orientation.signs 31 0x879384938073984084a787938493907380739840974084a7879384938073984084a78793849390739870974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_23_gram239_run0 : Option (Grid 12) := box27686_23_gram239_run0Rows.map Grid.ofRows
private theorem box27686_23_gram239_run0_eq : (box27686_23_gram231_right.bind (run row27686Orientation.signs 31 0x879384938073984084a787938493907380739840974084a7879384938073984084a78793849390739870974090738073974087a3a3414031507343717031)) = box27686_23_gram239_run0 := by decide +kernel

private theorem box27686_23_gram239_run : box27686_23_gram231_right.bind (run row27686Orientation.signs 31 0x879384938073984084a787938493907380739840974084a7879384938073984084a78793849390739870974090738073974087a3a3414031507343717031) = box27686_23_gram239_run0 :=
  box27686_23_gram239_run0_eq

private def box27686_23_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram239_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram239_left : Option (Grid 12) := box27686_23_gram239_leftRows.map Grid.ofRows
private theorem box27686_23_gram239_left_eq : splitChild? row27686Orientation.signs box27686_23_gram239_run0 0 0 1 10 (151290085734442) false = box27686_23_gram239_left := by decide +kernel

private def box27686_23_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram239_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram239_right : Option (Grid 12) := box27686_23_gram239_rightRows.map Grid.ofRows
private theorem box27686_23_gram239_right_eq : splitChild? row27686Orientation.signs box27686_23_gram239_run0 0 0 1 10 (151290085734442) true = box27686_23_gram239_right := by decide +kernel

private def box27686_23_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram239_left.bind (run row27686Orientation.signs 12 0x8793a341984084a787a3879384938073a471a051a3419840))).map Grid.toRows)
private def box27686_23_gram240_run0 : Option (Grid 12) := box27686_23_gram240_run0Rows.map Grid.ofRows
private theorem box27686_23_gram240_run0_eq : (box27686_23_gram239_left.bind (run row27686Orientation.signs 12 0x8793a341984084a787a3879384938073a471a051a3419840)) = box27686_23_gram240_run0 := by decide +kernel

private theorem box27686_23_gram240_run : box27686_23_gram239_left.bind (run row27686Orientation.signs 12 0x8793a341984084a787a3879384938073a471a051a3419840) = box27686_23_gram240_run0 :=
  box27686_23_gram240_run0_eq

private def box27686_23_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram240_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram240_left : Option (Grid 12) := box27686_23_gram240_leftRows.map Grid.ofRows
private theorem box27686_23_gram240_left_eq : splitChild? row27686Orientation.signs box27686_23_gram240_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram240_left := by decide +kernel

private def box27686_23_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram240_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram240_right : Option (Grid 12) := box27686_23_gram240_rightRows.map Grid.ofRows
private theorem box27686_23_gram240_right_eq : splitChild? row27686Orientation.signs box27686_23_gram240_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram240_right := by decide +kernel

private def box27686_23_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram240_left.bind (run row27686Orientation.signs 11 0xa094a9839873a0739073a34140319740a47143717031))).map Grid.toRows)
private def box27686_23_gram241_run0 : Option (Grid 12) := box27686_23_gram241_run0Rows.map Grid.ofRows
private theorem box27686_23_gram241_run0_eq : (box27686_23_gram240_left.bind (run row27686Orientation.signs 11 0xa094a9839873a0739073a34140319740a47143717031)) = box27686_23_gram241_run0 := by decide +kernel

private theorem box27686_23_gram241_run : box27686_23_gram240_left.bind (run row27686Orientation.signs 11 0xa094a9839873a0739073a34140319740a47143717031) = box27686_23_gram241_run0 :=
  box27686_23_gram241_run0_eq

def box27686_23_gram241 : Tree 12 := .close 11 0xa094a9839873a0739073a34140319740a47143717031
private theorem box27686_23_gram241_checked : box27686_23_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram241_run (by decide +kernel)

private def box27686_23_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram240_right.bind (run row27686Orientation.signs 19 0xa094a9839073a341a4909740a9839873a0739073a3414031974087a39073a471a37143717031))).map Grid.toRows)
private def box27686_23_gram242_run0 : Option (Grid 12) := box27686_23_gram242_run0Rows.map Grid.ofRows
private theorem box27686_23_gram242_run0_eq : (box27686_23_gram240_right.bind (run row27686Orientation.signs 19 0xa094a9839073a341a4909740a9839873a0739073a3414031974087a39073a471a37143717031)) = box27686_23_gram242_run0 := by decide +kernel

private theorem box27686_23_gram242_run : box27686_23_gram240_right.bind (run row27686Orientation.signs 19 0xa094a9839073a341a4909740a9839873a0739073a3414031974087a39073a471a37143717031) = box27686_23_gram242_run0 :=
  box27686_23_gram242_run0_eq

def box27686_23_gram242 : Tree 12 := .close 19 0xa094a9839073a341a4909740a9839873a0739073a3414031974087a39073a471a37143717031
private theorem box27686_23_gram242_checked : box27686_23_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram242_run (by decide +kernel)

def box27686_23_gram240 : Tree 12 := .split 12 0x8793a341984084a787a3879384938073a471a051a3419840 1 7 (-128344129568447) box27686_23_gram241 box27686_23_gram242
private theorem box27686_23_gram240_checked : box27686_23_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram240_run box27686_23_gram240_left_eq box27686_23_gram240_right_eq box27686_23_gram241_checked box27686_23_gram242_checked

private def box27686_23_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram239_right.bind (run row27686Orientation.signs 6 0x87a3984084a7a471a051a341))).map Grid.toRows)
private def box27686_23_gram243_run0 : Option (Grid 12) := box27686_23_gram243_run0Rows.map Grid.ofRows
private theorem box27686_23_gram243_run0_eq : (box27686_23_gram239_right.bind (run row27686Orientation.signs 6 0x87a3984084a7a471a051a341)) = box27686_23_gram243_run0 := by decide +kernel

private theorem box27686_23_gram243_run : box27686_23_gram239_right.bind (run row27686Orientation.signs 6 0x87a3984084a7a471a051a341) = box27686_23_gram243_run0 :=
  box27686_23_gram243_run0_eq

private def box27686_23_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram243_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram243_left : Option (Grid 12) := box27686_23_gram243_leftRows.map Grid.ofRows
private theorem box27686_23_gram243_left_eq : splitChild? row27686Orientation.signs box27686_23_gram243_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram243_left := by decide +kernel

private def box27686_23_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram243_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram243_right : Option (Grid 12) := box27686_23_gram243_rightRows.map Grid.ofRows
private theorem box27686_23_gram243_right_eq : splitChild? row27686Orientation.signs box27686_23_gram243_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram243_right := by decide +kernel

private def box27686_23_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram243_left.bind (run row27686Orientation.signs 32 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b5739573857391739073537170515031a9409740b398a37587a375a38793a983b7839873a073907353717051a341403197409073507375a1a4715371437175317031))).map Grid.toRows)
private def box27686_23_gram244_run0 : Option (Grid 12) := box27686_23_gram244_run0Rows.map Grid.ofRows
private theorem box27686_23_gram244_run0_eq : (box27686_23_gram243_left.bind (run row27686Orientation.signs 32 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b5739573857391739073537170515031a9409740b398a37587a375a38793a983b7839873a073907353717051a341403197409073507375a1a4715371437175317031)) = box27686_23_gram244_run0 := by decide +kernel

private def box27686_23_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram244_run0.bind (run row27686Orientation.signs 27 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b573))).map Grid.toRows)
private def box27686_23_gram244_run32 : Option (Grid 12) := box27686_23_gram244_run32Rows.map Grid.ofRows
private theorem box27686_23_gram244_run32_eq : (box27686_23_gram244_run0.bind (run row27686Orientation.signs 27 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b573)) = box27686_23_gram244_run32 := by decide +kernel

private theorem box27686_23_gram244_run : box27686_23_gram243_left.bind (run row27686Orientation.signs 59 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b5739573857391739073537170515031a9409740b398a37587a375a38793a983b7839873a073907353717051a341403197409073507375a1a4715371437175317031) = box27686_23_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b5739573857391739073537170515031a9409740b398a37587a375a38793a983b7839873a073907353717051a341403197409073507375a1a4715371437175317031 box27686_23_gram244_run0_eq (box27686_23_gram244_run32_eq)

def box27686_23_gram244 : Tree 12 := .close 59 0x73b5b795b785b7837583b573957385738753b781974085b9b3a995b8b7a8b19885a791a5a37587a375a38793b1938193ba839873b5739573857391739073537170515031a9409740b398a37587a375a38793a983b7839873a073907353717051a341403197409073507375a1a4715371437175317031
private theorem box27686_23_gram244_checked : box27686_23_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram244_run (by decide +kernel)

private def box27686_23_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram243_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81b78132a0a940b7a8b398b1988793b1938193ba839873a273917332a097409140b3989873a2739073974087a35371a341a04140313270907375a1a47143717031))).map Grid.toRows)
private def box27686_23_gram245_run0 : Option (Grid 12) := box27686_23_gram245_run0Rows.map Grid.ofRows
private theorem box27686_23_gram245_run0_eq : (box27686_23_gram243_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81b78132a0a940b7a8b398b1988793b1938193ba839873a273917332a097409140b3989873a2739073974087a35371a341a04140313270907375a1a47143717031)) = box27686_23_gram245_run0 := by decide +kernel

private def box27686_23_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram245_run0.bind (run row27686Orientation.signs 17 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81))).map Grid.toRows)
private def box27686_23_gram245_run32 : Option (Grid 12) := box27686_23_gram245_run32Rows.map Grid.ofRows
private theorem box27686_23_gram245_run32_eq : (box27686_23_gram245_run0.bind (run row27686Orientation.signs 17 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81)) = box27686_23_gram245_run32 := by decide +kernel

private theorem box27686_23_gram245_run : box27686_23_gram243_right.bind (run row27686Orientation.signs 49 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81b78132a0a940b7a8b398b1988793b1938193ba839873a273917332a097409140b3989873a2739073974087a35371a341a04140313270907375a1a47143717031) = box27686_23_gram245_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81b78132a0a940b7a8b398b1988793b1938193ba839873a273917332a097409140b3989873a2739073974087a35371a341a04140313270907375a1a47143717031 box27686_23_gram245_run0_eq (box27686_23_gram245_run32_eq)

def box27686_23_gram245 : Tree 12 := .close 49 0xb265b573b2735273b753b73232a0b3a9a9b852b6b375b265b7a3b573a2735273ba81b78132a0a940b7a8b398b1988793b1938193ba839873a273917332a097409140b3989873a2739073974087a35371a341a04140313270907375a1a47143717031
private theorem box27686_23_gram245_checked : box27686_23_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram245_run (by decide +kernel)

def box27686_23_gram243 : Tree 12 := .split 6 0x87a3984084a7a471a051a341 1 7 (-128344129568447) box27686_23_gram244 box27686_23_gram245
private theorem box27686_23_gram243_checked : box27686_23_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram243_run box27686_23_gram243_left_eq box27686_23_gram243_right_eq box27686_23_gram244_checked box27686_23_gram245_checked

def box27686_23_gram239 : Tree 12 := .split 31 0x879384938073984084a787938493907380739840974084a7879384938073984084a78793849390739870974090738073974087a3a3414031507343717031 1 10 (151290085734442) box27686_23_gram240 box27686_23_gram243
private theorem box27686_23_gram239_checked : box27686_23_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram231_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram239_run box27686_23_gram239_left_eq box27686_23_gram239_right_eq box27686_23_gram240_checked box27686_23_gram243_checked

def box27686_23_gram231 : Tree 12 := .split 3 0x9541a4719741 3 7 (7006116209494) box27686_23_gram232 box27686_23_gram239
private theorem box27686_23_gram231_checked : box27686_23_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram231_run box27686_23_gram231_left_eq box27686_23_gram231_right_eq box27686_23_gram232_checked box27686_23_gram239_checked

def box27686_23_gram223 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139556790374808) box27686_23_gram224 box27686_23_gram231
private theorem box27686_23_gram223_checked : box27686_23_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram223_run box27686_23_gram223_left_eq box27686_23_gram223_right_eq box27686_23_gram224_checked box27686_23_gram231_checked

def box27686_23_gram205 : Tree 12 := .split 1 0x9173 1 10 (139903880076989) box27686_23_gram206 box27686_23_gram223
theorem box27686_23_gram205_checked : box27686_23_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram155_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram205_run box27686_23_gram205_left_eq box27686_23_gram205_right_eq box27686_23_gram206_checked box27686_23_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
