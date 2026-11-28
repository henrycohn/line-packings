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
private def box27686_24_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram159_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram209_run0 : Option (Grid 12) := box27686_24_gram209_run0Rows.map Grid.ofRows
private theorem box27686_24_gram209_run0_eq : (box27686_24_gram159_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram209_run0 := by decide +kernel

private theorem box27686_24_gram209_run : box27686_24_gram159_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram209_run0 :=
  box27686_24_gram209_run0_eq

private def box27686_24_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram209_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram209_left : Option (Grid 12) := box27686_24_gram209_leftRows.map Grid.ofRows
private theorem box27686_24_gram209_left_eq : splitChild? row27686Orientation.signs box27686_24_gram209_run0 0 0 1 10 (140224205541154) false = box27686_24_gram209_left := by decide +kernel

private def box27686_24_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram209_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram209_right : Option (Grid 12) := box27686_24_gram209_rightRows.map Grid.ofRows
private theorem box27686_24_gram209_right_eq : splitChild? row27686Orientation.signs box27686_24_gram209_run0 0 0 1 10 (140224205541154) true = box27686_24_gram209_right := by decide +kernel

private def box27686_24_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram209_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_24_gram210_run0 : Option (Grid 12) := box27686_24_gram210_run0Rows.map Grid.ofRows
private theorem box27686_24_gram210_run0_eq : (box27686_24_gram209_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_24_gram210_run0 := by decide +kernel

private theorem box27686_24_gram210_run : box27686_24_gram209_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_24_gram210_run0 :=
  box27686_24_gram210_run0_eq

private def box27686_24_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram210_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram210_left : Option (Grid 12) := box27686_24_gram210_leftRows.map Grid.ofRows
private theorem box27686_24_gram210_left_eq : splitChild? row27686Orientation.signs box27686_24_gram210_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram210_left := by decide +kernel

private def box27686_24_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram210_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram210_right : Option (Grid 12) := box27686_24_gram210_rightRows.map Grid.ofRows
private theorem box27686_24_gram210_right_eq : splitChild? row27686Orientation.signs box27686_24_gram210_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram210_right := by decide +kernel

private def box27686_24_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram210_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031))).map Grid.toRows)
private def box27686_24_gram211_run0 : Option (Grid 12) := box27686_24_gram211_run0Rows.map Grid.ofRows
private theorem box27686_24_gram211_run0_eq : (box27686_24_gram210_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031)) = box27686_24_gram211_run0 := by decide +kernel

private theorem box27686_24_gram211_run : box27686_24_gram210_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031) = box27686_24_gram211_run0 :=
  box27686_24_gram211_run0_eq

private def box27686_24_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram211_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram211_left : Option (Grid 12) := box27686_24_gram211_leftRows.map Grid.ofRows
private theorem box27686_24_gram211_left_eq : splitChild? row27686Orientation.signs box27686_24_gram211_run0 0 0 3 7 (7441374756564) false = box27686_24_gram211_left := by decide +kernel

private def box27686_24_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram211_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram211_right : Option (Grid 12) := box27686_24_gram211_rightRows.map Grid.ofRows
private theorem box27686_24_gram211_right_eq : splitChild? row27686Orientation.signs box27686_24_gram211_run0 0 0 3 7 (7441374756564) true = box27686_24_gram211_right := by decide +kernel

private def box27686_24_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram211_left.bind (run row27686Orientation.signs 9 0x87939073987097408073403187a343717031))).map Grid.toRows)
private def box27686_24_gram212_run0 : Option (Grid 12) := box27686_24_gram212_run0Rows.map Grid.ofRows
private theorem box27686_24_gram212_run0_eq : (box27686_24_gram211_left.bind (run row27686Orientation.signs 9 0x87939073987097408073403187a343717031)) = box27686_24_gram212_run0 := by decide +kernel

private theorem box27686_24_gram212_run : box27686_24_gram211_left.bind (run row27686Orientation.signs 9 0x87939073987097408073403187a343717031) = box27686_24_gram212_run0 :=
  box27686_24_gram212_run0_eq

private def box27686_24_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram212_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram212_left : Option (Grid 12) := box27686_24_gram212_leftRows.map Grid.ofRows
private theorem box27686_24_gram212_left_eq : splitChild? row27686Orientation.signs box27686_24_gram212_run0 0 0 1 10 (128860601135484) false = box27686_24_gram212_left := by decide +kernel

private def box27686_24_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram212_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram212_right : Option (Grid 12) := box27686_24_gram212_rightRows.map Grid.ofRows
private theorem box27686_24_gram212_right_eq : splitChild? row27686Orientation.signs box27686_24_gram212_run0 0 0 1 10 (128860601135484) true = box27686_24_gram212_right := by decide +kernel

private def box27686_24_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram212_left.bind (run row27686Orientation.signs 14 0xa094a983a073a341a4909870a94087a3a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_24_gram213_run0 : Option (Grid 12) := box27686_24_gram213_run0Rows.map Grid.ofRows
private theorem box27686_24_gram213_run0_eq : (box27686_24_gram212_left.bind (run row27686Orientation.signs 14 0xa094a983a073a341a4909870a94087a3a983a073a471a051a3419870)) = box27686_24_gram213_run0 := by decide +kernel

private theorem box27686_24_gram213_run : box27686_24_gram212_left.bind (run row27686Orientation.signs 14 0xa094a983a073a341a4909870a94087a3a983a073a471a051a3419870) = box27686_24_gram213_run0 :=
  box27686_24_gram213_run0_eq

def box27686_24_gram213 : Tree 12 := .close 14 0xa094a983a073a341a4909870a94087a3a983a073a471a051a3419870
private theorem box27686_24_gram213_checked : box27686_24_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram213_run (by decide +kernel)

private def box27686_24_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram212_right.bind (run row27686Orientation.signs 6 0x987087938073987087a3a341))).map Grid.toRows)
private def box27686_24_gram214_run0 : Option (Grid 12) := box27686_24_gram214_run0Rows.map Grid.ofRows
private theorem box27686_24_gram214_run0_eq : (box27686_24_gram212_right.bind (run row27686Orientation.signs 6 0x987087938073987087a3a341)) = box27686_24_gram214_run0 := by decide +kernel

private theorem box27686_24_gram214_run : box27686_24_gram212_right.bind (run row27686Orientation.signs 6 0x987087938073987087a3a341) = box27686_24_gram214_run0 :=
  box27686_24_gram214_run0_eq

private def box27686_24_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram214_run0 0 0 1 7 (-150582740089666) false).map Grid.toRows)
private def box27686_24_gram214_left : Option (Grid 12) := box27686_24_gram214_leftRows.map Grid.ofRows
private theorem box27686_24_gram214_left_eq : splitChild? row27686Orientation.signs box27686_24_gram214_run0 0 0 1 7 (-150582740089666) false = box27686_24_gram214_left := by decide +kernel

private def box27686_24_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram214_run0 0 0 1 7 (-150582740089666) true).map Grid.toRows)
private def box27686_24_gram214_right : Option (Grid 12) := box27686_24_gram214_rightRows.map Grid.ofRows
private theorem box27686_24_gram214_right_eq : splitChild? row27686Orientation.signs box27686_24_gram214_run0 0 0 1 7 (-150582740089666) true = box27686_24_gram214_right := by decide +kernel

private def box27686_24_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram214_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_24_gram215_run0 : Option (Grid 12) := box27686_24_gram215_run0Rows.map Grid.ofRows
private theorem box27686_24_gram215_run0_eq : (box27686_24_gram214_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_24_gram215_run0 := by decide +kernel

private theorem box27686_24_gram215_run : box27686_24_gram214_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_24_gram215_run0 :=
  box27686_24_gram215_run0_eq

def box27686_24_gram215 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_24_gram215_checked : box27686_24_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram215_run (by decide +kernel)

private def box27686_24_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram214_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a073a471a3717031))).map Grid.toRows)
private def box27686_24_gram216_run0 : Option (Grid 12) := box27686_24_gram216_run0Rows.map Grid.ofRows
private theorem box27686_24_gram216_run0_eq : (box27686_24_gram214_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a073a471a3717031)) = box27686_24_gram216_run0 := by decide +kernel

private theorem box27686_24_gram216_run : box27686_24_gram214_right.bind (run row27686Orientation.signs 8 0xa09790a4a094a983a073a471a3717031) = box27686_24_gram216_run0 :=
  box27686_24_gram216_run0_eq

def box27686_24_gram216 : Tree 12 := .close 8 0xa09790a4a094a983a073a471a3717031
private theorem box27686_24_gram216_checked : box27686_24_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram216_run (by decide +kernel)

def box27686_24_gram214 : Tree 12 := .split 6 0x987087938073987087a3a341 1 7 (-150582740089666) box27686_24_gram215 box27686_24_gram216
private theorem box27686_24_gram214_checked : box27686_24_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram214_run box27686_24_gram214_left_eq box27686_24_gram214_right_eq box27686_24_gram215_checked box27686_24_gram216_checked

def box27686_24_gram212 : Tree 12 := .split 9 0x87939073987097408073403187a343717031 1 10 (128860601135484) box27686_24_gram213 box27686_24_gram214
private theorem box27686_24_gram212_checked : box27686_24_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram212_run box27686_24_gram212_left_eq box27686_24_gram212_right_eq box27686_24_gram213_checked box27686_24_gram214_checked

private def box27686_24_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram211_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031))).map Grid.toRows)
private def box27686_24_gram217_run0 : Option (Grid 12) := box27686_24_gram217_run0Rows.map Grid.ofRows
private theorem box27686_24_gram217_run0_eq : (box27686_24_gram211_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031)) = box27686_24_gram217_run0 := by decide +kernel

private theorem box27686_24_gram217_run : box27686_24_gram211_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031) = box27686_24_gram217_run0 :=
  box27686_24_gram217_run0_eq

def box27686_24_gram217 : Tree 12 := .close 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031
private theorem box27686_24_gram217_checked : box27686_24_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram217_run (by decide +kernel)

def box27686_24_gram211 : Tree 12 := .split 6 0x87a3a051a3415073a4717031 3 7 (7441374756564) box27686_24_gram212 box27686_24_gram217
private theorem box27686_24_gram211_checked : box27686_24_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram211_run box27686_24_gram211_left_eq box27686_24_gram211_right_eq box27686_24_gram212_checked box27686_24_gram217_checked

private def box27686_24_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram210_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_24_gram218_run0 : Option (Grid 12) := box27686_24_gram218_run0Rows.map Grid.ofRows
private theorem box27686_24_gram218_run0_eq : (box27686_24_gram210_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_24_gram218_run0 := by decide +kernel

private theorem box27686_24_gram218_run : box27686_24_gram210_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_24_gram218_run0 :=
  box27686_24_gram218_run0_eq

private def box27686_24_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram218_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram218_left : Option (Grid 12) := box27686_24_gram218_leftRows.map Grid.ofRows
private theorem box27686_24_gram218_left_eq : splitChild? row27686Orientation.signs box27686_24_gram218_run0 0 0 3 7 (7441374756564) false = box27686_24_gram218_left := by decide +kernel

private def box27686_24_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram218_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram218_right : Option (Grid 12) := box27686_24_gram218_rightRows.map Grid.ofRows
private theorem box27686_24_gram218_right_eq : splitChild? row27686Orientation.signs box27686_24_gram218_run0 0 0 3 7 (7441374756564) true = box27686_24_gram218_right := by decide +kernel

private def box27686_24_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram218_left.bind (run row27686Orientation.signs 9 0x917390739740907340319740507343717031))).map Grid.toRows)
private def box27686_24_gram219_run0 : Option (Grid 12) := box27686_24_gram219_run0Rows.map Grid.ofRows
private theorem box27686_24_gram219_run0_eq : (box27686_24_gram218_left.bind (run row27686Orientation.signs 9 0x917390739740907340319740507343717031)) = box27686_24_gram219_run0 := by decide +kernel

private theorem box27686_24_gram219_run : box27686_24_gram218_left.bind (run row27686Orientation.signs 9 0x917390739740907340319740507343717031) = box27686_24_gram219_run0 :=
  box27686_24_gram219_run0_eq

private def box27686_24_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram219_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram219_left : Option (Grid 12) := box27686_24_gram219_leftRows.map Grid.ofRows
private theorem box27686_24_gram219_left_eq : splitChild? row27686Orientation.signs box27686_24_gram219_run0 0 0 1 10 (128860601135484) false = box27686_24_gram219_left := by decide +kernel

private def box27686_24_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram219_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram219_right : Option (Grid 12) := box27686_24_gram219_rightRows.map Grid.ofRows
private theorem box27686_24_gram219_right_eq : splitChild? row27686Orientation.signs box27686_24_gram219_run0 0 0 1 10 (128860601135484) true = box27686_24_gram219_right := by decide +kernel

private def box27686_24_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram219_left.bind (run row27686Orientation.signs 32 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a9838073a341a490984084a787938493a983984084a7879384938073984084a78793849380739870879380739870a94087a38073a341a04187a3a471a371a051a341))).map Grid.toRows)
private def box27686_24_gram220_run0 : Option (Grid 12) := box27686_24_gram220_run0Rows.map Grid.ofRows
private theorem box27686_24_gram220_run0_eq : (box27686_24_gram219_left.bind (run row27686Orientation.signs 32 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a9838073a341a490984084a787938493a983984084a7879384938073984084a78793849380739870879380739870a94087a38073a341a04187a3a471a371a051a341)) = box27686_24_gram220_run0 := by decide +kernel

private def box27686_24_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram220_run0.bind (run row27686Orientation.signs 26 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a983))).map Grid.toRows)
private def box27686_24_gram220_run32 : Option (Grid 12) := box27686_24_gram220_run32Rows.map Grid.ofRows
private theorem box27686_24_gram220_run32_eq : (box27686_24_gram220_run0.bind (run row27686Orientation.signs 26 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a983)) = box27686_24_gram220_run32 := by decide +kernel

private theorem box27686_24_gram220_run : box27686_24_gram219_left.bind (run row27686Orientation.signs 58 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a9838073a341a490984084a787938493a983984084a7879384938073984084a78793849380739870879380739870a94087a38073a341a04187a3a471a371a051a341) = box27686_24_gram220_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a9838073a341a490984084a787938493a983984084a7879384938073984084a78793849380739870879380739870a94087a38073a341a04187a3a471a371a051a341 box27686_24_gram220_run0_eq (box27686_24_gram220_run32_eq)

def box27686_24_gram220 : Tree 12 := .close 58 0xa983a341a490a370a94090a4a094a9839873a341a490984087a387938493a98380738471a341a490984084a787a387938493a9838073a341a490984084a787938493a983984084a7879384938073984084a78793849380739870879380739870a94087a38073a341a04187a3a471a371a051a341
private theorem box27686_24_gram220_checked : box27686_24_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram220_run (by decide +kernel)

private def box27686_24_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram219_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_24_gram221_run0 : Option (Grid 12) := box27686_24_gram221_run0Rows.map Grid.ofRows
private theorem box27686_24_gram221_run0_eq : (box27686_24_gram219_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_24_gram221_run0 := by decide +kernel

private theorem box27686_24_gram221_run : box27686_24_gram219_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_24_gram221_run0 :=
  box27686_24_gram221_run0_eq

private def box27686_24_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram221_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram221_left : Option (Grid 12) := box27686_24_gram221_leftRows.map Grid.ofRows
private theorem box27686_24_gram221_left_eq : splitChild? row27686Orientation.signs box27686_24_gram221_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram221_left := by decide +kernel

private def box27686_24_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram221_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram221_right : Option (Grid 12) := box27686_24_gram221_rightRows.map Grid.ofRows
private theorem box27686_24_gram221_right_eq : splitChild? row27686Orientation.signs box27686_24_gram221_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram221_right := by decide +kernel

private def box27686_24_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram221_left.bind (run row27686Orientation.signs 9 0xa094a983a341a04198708073a47143717031))).map Grid.toRows)
private def box27686_24_gram222_run0 : Option (Grid 12) := box27686_24_gram222_run0Rows.map Grid.ofRows
private theorem box27686_24_gram222_run0_eq : (box27686_24_gram221_left.bind (run row27686Orientation.signs 9 0xa094a983a341a04198708073a47143717031)) = box27686_24_gram222_run0 := by decide +kernel

private theorem box27686_24_gram222_run : box27686_24_gram221_left.bind (run row27686Orientation.signs 9 0xa094a983a341a04198708073a47143717031) = box27686_24_gram222_run0 :=
  box27686_24_gram222_run0_eq

def box27686_24_gram222 : Tree 12 := .close 9 0xa094a983a341a04198708073a47143717031
private theorem box27686_24_gram222_checked : box27686_24_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram222_run (by decide +kernel)

private def box27686_24_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram221_right.bind (run row27686Orientation.signs 30 0xa083a0738091a34198a0a490a37091a490a4a094917497a3a983a341a0414031a940984084a787a387938493a073907380739871a471a37143717031))).map Grid.toRows)
private def box27686_24_gram223_run0 : Option (Grid 12) := box27686_24_gram223_run0Rows.map Grid.ofRows
private theorem box27686_24_gram223_run0_eq : (box27686_24_gram221_right.bind (run row27686Orientation.signs 30 0xa083a0738091a34198a0a490a37091a490a4a094917497a3a983a341a0414031a940984084a787a387938493a073907380739871a471a37143717031)) = box27686_24_gram223_run0 := by decide +kernel

private theorem box27686_24_gram223_run : box27686_24_gram221_right.bind (run row27686Orientation.signs 30 0xa083a0738091a34198a0a490a37091a490a4a094917497a3a983a341a0414031a940984084a787a387938493a073907380739871a471a37143717031) = box27686_24_gram223_run0 :=
  box27686_24_gram223_run0_eq

def box27686_24_gram223 : Tree 12 := .close 30 0xa083a0738091a34198a0a490a37091a490a4a094917497a3a983a341a0414031a940984084a787a387938493a073907380739871a471a37143717031
private theorem box27686_24_gram223_checked : box27686_24_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram223_run (by decide +kernel)

def box27686_24_gram221 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-128525577849766) box27686_24_gram222 box27686_24_gram223
private theorem box27686_24_gram221_checked : box27686_24_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram219_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram221_run box27686_24_gram221_left_eq box27686_24_gram221_right_eq box27686_24_gram222_checked box27686_24_gram223_checked

def box27686_24_gram219 : Tree 12 := .split 9 0x917390739740907340319740507343717031 1 10 (128860601135484) box27686_24_gram220 box27686_24_gram221
private theorem box27686_24_gram219_checked : box27686_24_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram218_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram219_run box27686_24_gram219_left_eq box27686_24_gram219_right_eq box27686_24_gram220_checked box27686_24_gram221_checked

private def box27686_24_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram218_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_24_gram224_run0 : Option (Grid 12) := box27686_24_gram224_run0Rows.map Grid.ofRows
private theorem box27686_24_gram224_run0_eq : (box27686_24_gram218_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031)) = box27686_24_gram224_run0 := by decide +kernel

private theorem box27686_24_gram224_run : box27686_24_gram218_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031) = box27686_24_gram224_run0 :=
  box27686_24_gram224_run0_eq

private def box27686_24_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram224_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram224_left : Option (Grid 12) := box27686_24_gram224_leftRows.map Grid.ofRows
private theorem box27686_24_gram224_left_eq : splitChild? row27686Orientation.signs box27686_24_gram224_run0 0 0 1 10 (128860601135484) false = box27686_24_gram224_left := by decide +kernel

private def box27686_24_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram224_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram224_right : Option (Grid 12) := box27686_24_gram224_rightRows.map Grid.ofRows
private theorem box27686_24_gram224_right_eq : splitChild? row27686Orientation.signs box27686_24_gram224_run0 0 0 1 10 (128860601135484) true = box27686_24_gram224_right := by decide +kernel

private def box27686_24_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram224_left.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a4909870a983a0738073a3419870a94087a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram225_run0 : Option (Grid 12) := box27686_24_gram225_run0Rows.map Grid.ofRows
private theorem box27686_24_gram225_run0_eq : (box27686_24_gram224_left.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a4909870a983a0738073a3419870a94087a3a471a051a341)) = box27686_24_gram225_run0 := by decide +kernel

private theorem box27686_24_gram225_run : box27686_24_gram224_left.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a4909870a983a0738073a3419870a94087a3a471a051a341) = box27686_24_gram225_run0 :=
  box27686_24_gram225_run0_eq

def box27686_24_gram225 : Tree 12 := .close 16 0xa094a983a34198a0a4909870a983a0738073a3419870a94087a3a471a051a341
private theorem box27686_24_gram225_checked : box27686_24_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram225_run (by decide +kernel)

private def box27686_24_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram224_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a49097a3a983a073a341a490a9839873a34198a0a490984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram226_run0 : Option (Grid 12) := box27686_24_gram226_run0Rows.map Grid.ofRows
private theorem box27686_24_gram226_run0_eq : (box27686_24_gram224_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a49097a3a983a073a341a490a9839873a34198a0a490984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341)) = box27686_24_gram226_run0 := by decide +kernel

private def box27686_24_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram226_run0.bind (run row27686Orientation.signs 4 0x9174917397a191a4))).map Grid.toRows)
private def box27686_24_gram226_run32 : Option (Grid 12) := box27686_24_gram226_run32Rows.map Grid.ofRows
private theorem box27686_24_gram226_run32_eq : (box27686_24_gram226_run0.bind (run row27686Orientation.signs 4 0x9174917397a191a4)) = box27686_24_gram226_run32 := by decide +kernel

private theorem box27686_24_gram226_run : box27686_24_gram224_right.bind (run row27686Orientation.signs 36 0x9174917397a191a4917497a3a9839173a341a49097a3a983a073a341a490a9839873a34198a0a490984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341) = box27686_24_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9174917397a191a4917497a3a9839173a341a49097a3a983a073a341a490a9839873a34198a0a490984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341 box27686_24_gram226_run0_eq (box27686_24_gram226_run32_eq)

def box27686_24_gram226 : Tree 12 := .close 36 0x9174917397a191a4917497a3a9839173a341a49097a3a983a073a341a490a9839873a34198a0a490984084a787938493a98380739870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_24_gram226_checked : box27686_24_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram226_run (by decide +kernel)

def box27686_24_gram224 : Tree 12 := .split 9 0x90738073974087a3a3414031507343717031 1 10 (128860601135484) box27686_24_gram225 box27686_24_gram226
private theorem box27686_24_gram224_checked : box27686_24_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram224_run box27686_24_gram224_left_eq box27686_24_gram224_right_eq box27686_24_gram225_checked box27686_24_gram226_checked

def box27686_24_gram218 : Tree 12 := .split 2 0xa4719741 3 7 (7441374756564) box27686_24_gram219 box27686_24_gram224
private theorem box27686_24_gram218_checked : box27686_24_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram218_run box27686_24_gram218_left_eq box27686_24_gram218_right_eq box27686_24_gram219_checked box27686_24_gram224_checked

def box27686_24_gram210 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139554158969716) box27686_24_gram211 box27686_24_gram218
private theorem box27686_24_gram210_checked : box27686_24_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram209_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram210_run box27686_24_gram210_left_eq box27686_24_gram210_right_eq box27686_24_gram211_checked box27686_24_gram218_checked

private def box27686_24_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram209_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_24_gram227_run0 : Option (Grid 12) := box27686_24_gram227_run0Rows.map Grid.ofRows
private theorem box27686_24_gram227_run0_eq : (box27686_24_gram209_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_24_gram227_run0 := by decide +kernel

private theorem box27686_24_gram227_run : box27686_24_gram209_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_24_gram227_run0 :=
  box27686_24_gram227_run0_eq

private def box27686_24_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram227_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram227_left : Option (Grid 12) := box27686_24_gram227_leftRows.map Grid.ofRows
private theorem box27686_24_gram227_left_eq : splitChild? row27686Orientation.signs box27686_24_gram227_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram227_left := by decide +kernel

private def box27686_24_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram227_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram227_right : Option (Grid 12) := box27686_24_gram227_rightRows.map Grid.ofRows
private theorem box27686_24_gram227_right_eq : splitChild? row27686Orientation.signs box27686_24_gram227_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram227_right := by decide +kernel

private def box27686_24_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram227_left.bind (run row27686Orientation.signs 12 0x8073974087a3a3414031957475a1a4714371974175317031))).map Grid.toRows)
private def box27686_24_gram228_run0 : Option (Grid 12) := box27686_24_gram228_run0Rows.map Grid.ofRows
private theorem box27686_24_gram228_run0_eq : (box27686_24_gram227_left.bind (run row27686Orientation.signs 12 0x8073974087a3a3414031957475a1a4714371974175317031)) = box27686_24_gram228_run0 := by decide +kernel

private theorem box27686_24_gram228_run : box27686_24_gram227_left.bind (run row27686Orientation.signs 12 0x8073974087a3a3414031957475a1a4714371974175317031) = box27686_24_gram228_run0 :=
  box27686_24_gram228_run0_eq

private def box27686_24_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram228_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram228_left : Option (Grid 12) := box27686_24_gram228_leftRows.map Grid.ofRows
private theorem box27686_24_gram228_left_eq : splitChild? row27686Orientation.signs box27686_24_gram228_run0 0 0 3 7 (7441374756564) false = box27686_24_gram228_left := by decide +kernel

private def box27686_24_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram228_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram228_right : Option (Grid 12) := box27686_24_gram228_rightRows.map Grid.ofRows
private theorem box27686_24_gram228_right_eq : splitChild? row27686Orientation.signs box27686_24_gram228_run0 0 0 3 7 (7441374756564) true = box27686_24_gram228_right := by decide +kernel

private def box27686_24_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram228_left.bind (run row27686Orientation.signs 20 0xb783b39887939873917397408793907340319870974087a387939073807350735371437170319870))).map Grid.toRows)
private def box27686_24_gram229_run0 : Option (Grid 12) := box27686_24_gram229_run0Rows.map Grid.ofRows
private theorem box27686_24_gram229_run0_eq : (box27686_24_gram228_left.bind (run row27686Orientation.signs 20 0xb783b39887939873917397408793907340319870974087a387939073807350735371437170319870)) = box27686_24_gram229_run0 := by decide +kernel

private theorem box27686_24_gram229_run : box27686_24_gram228_left.bind (run row27686Orientation.signs 20 0xb783b39887939873917397408793907340319870974087a387939073807350735371437170319870) = box27686_24_gram229_run0 :=
  box27686_24_gram229_run0_eq

private def box27686_24_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram229_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram229_left : Option (Grid 12) := box27686_24_gram229_leftRows.map Grid.ofRows
private theorem box27686_24_gram229_left_eq : splitChild? row27686Orientation.signs box27686_24_gram229_run0 0 0 1 10 (151587809946824) false = box27686_24_gram229_left := by decide +kernel

private def box27686_24_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram229_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram229_right : Option (Grid 12) := box27686_24_gram229_rightRows.map Grid.ofRows
private theorem box27686_24_gram229_right_eq : splitChild? row27686Orientation.signs box27686_24_gram229_run0 0 0 1 10 (151587809946824) true = box27686_24_gram229_right := by decide +kernel

private def box27686_24_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram229_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_24_gram230_run0 : Option (Grid 12) := box27686_24_gram230_run0Rows.map Grid.ofRows
private theorem box27686_24_gram230_run0_eq : (box27686_24_gram229_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_24_gram230_run0 := by decide +kernel

private theorem box27686_24_gram230_run : box27686_24_gram229_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_24_gram230_run0 :=
  box27686_24_gram230_run0_eq

private def box27686_24_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram230_run0 0 0 1 7 (-150582740089666) false).map Grid.toRows)
private def box27686_24_gram230_left : Option (Grid 12) := box27686_24_gram230_leftRows.map Grid.ofRows
private theorem box27686_24_gram230_left_eq : splitChild? row27686Orientation.signs box27686_24_gram230_run0 0 0 1 7 (-150582740089666) false = box27686_24_gram230_left := by decide +kernel

private def box27686_24_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram230_run0 0 0 1 7 (-150582740089666) true).map Grid.toRows)
private def box27686_24_gram230_right : Option (Grid 12) := box27686_24_gram230_rightRows.map Grid.ofRows
private theorem box27686_24_gram230_right_eq : splitChild? row27686Orientation.signs box27686_24_gram230_run0 0 0 1 7 (-150582740089666) true = box27686_24_gram230_right := by decide +kernel

private def box27686_24_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram230_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_24_gram231_run0 : Option (Grid 12) := box27686_24_gram231_run0Rows.map Grid.ofRows
private theorem box27686_24_gram231_run0_eq : (box27686_24_gram230_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_24_gram231_run0 := by decide +kernel

private theorem box27686_24_gram231_run : box27686_24_gram230_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_24_gram231_run0 :=
  box27686_24_gram231_run0_eq

def box27686_24_gram231 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_24_gram231_checked : box27686_24_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram231_run (by decide +kernel)

private def box27686_24_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram230_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a341a4714371))).map Grid.toRows)
private def box27686_24_gram232_run0 : Option (Grid 12) := box27686_24_gram232_run0Rows.map Grid.ofRows
private theorem box27686_24_gram232_run0_eq : (box27686_24_gram230_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a341a4714371)) = box27686_24_gram232_run0 := by decide +kernel

private theorem box27686_24_gram232_run : box27686_24_gram230_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a341a4714371) = box27686_24_gram232_run0 :=
  box27686_24_gram232_run0_eq

def box27686_24_gram232 : Tree 12 := .close 9 0xa094a983a341a490a983a073a341a4714371
private theorem box27686_24_gram232_checked : box27686_24_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram232_run (by decide +kernel)

def box27686_24_gram230 : Tree 12 := .split 1 0xa051 1 7 (-150582740089666) box27686_24_gram231 box27686_24_gram232
private theorem box27686_24_gram230_checked : box27686_24_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram230_run box27686_24_gram230_left_eq box27686_24_gram230_right_eq box27686_24_gram231_checked box27686_24_gram232_checked

private def box27686_24_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram229_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b1938193a98398739573a073a351a940974095b8b39885a791a587a3987395738573a0735371a3414031a940437587a3b573a07375a154a1a471a451a351a051))).map Grid.toRows)
private def box27686_24_gram233_run0 : Option (Grid 12) := box27686_24_gram233_run0Rows.map Grid.ofRows
private theorem box27686_24_gram233_run0_eq : (box27686_24_gram229_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b1938193a98398739573a073a351a940974095b8b39885a791a587a3987395738573a0735371a3414031a940437587a3b573a07375a154a1a471a451a351a051)) = box27686_24_gram233_run0 := by decide +kernel

private def box27686_24_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram233_run0.bind (run row27686Orientation.signs 13 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3))).map Grid.toRows)
private def box27686_24_gram233_run32 : Option (Grid 12) := box27686_24_gram233_run32Rows.map Grid.ofRows
private theorem box27686_24_gram233_run32_eq : (box27686_24_gram233_run0.bind (run row27686Orientation.signs 13 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3)) = box27686_24_gram233_run32 := by decide +kernel

private theorem box27686_24_gram233_run : box27686_24_gram229_right.bind (run row27686Orientation.signs 45 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b1938193a98398739573a073a351a940974095b8b39885a791a587a3987395738573a0735371a3414031a940437587a3b573a07375a154a1a471a451a351a051) = box27686_24_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b1938193a98398739573a073a351a940974095b8b39885a791a587a3987395738573a0735371a3414031a940437587a3b573a07375a154a1a471a451a351a051 box27686_24_gram233_run0_eq (box27686_24_gram233_run32_eq)

def box27686_24_gram233 : Tree 12 := .close 45 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b1938193a98398739573a073a351a940974095b8b39885a791a587a3987395738573a0735371a3414031a940437587a3b573a07375a154a1a471a451a351a051
private theorem box27686_24_gram233_checked : box27686_24_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram233_run (by decide +kernel)

def box27686_24_gram229 : Tree 12 := .split 20 0xb783b39887939873917397408793907340319870974087a387939073807350735371437170319870 1 10 (151587809946824) box27686_24_gram230 box27686_24_gram233
private theorem box27686_24_gram229_checked : box27686_24_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram229_run box27686_24_gram229_left_eq box27686_24_gram229_right_eq box27686_24_gram230_checked box27686_24_gram233_checked

private def box27686_24_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram228_right.bind (run row27686Orientation.signs 19 0x71a5719497a3a9839173a34175319870a940974071a5a375a073907380735371437175317031))).map Grid.toRows)
private def box27686_24_gram234_run0 : Option (Grid 12) := box27686_24_gram234_run0Rows.map Grid.ofRows
private theorem box27686_24_gram234_run0_eq : (box27686_24_gram228_right.bind (run row27686Orientation.signs 19 0x71a5719497a3a9839173a34175319870a940974071a5a375a073907380735371437175317031)) = box27686_24_gram234_run0 := by decide +kernel

private theorem box27686_24_gram234_run : box27686_24_gram228_right.bind (run row27686Orientation.signs 19 0x71a5719497a3a9839173a34175319870a940974071a5a375a073907380735371437175317031) = box27686_24_gram234_run0 :=
  box27686_24_gram234_run0_eq

def box27686_24_gram234 : Tree 12 := .close 19 0x71a5719497a3a9839173a34175319870a940974071a5a375a073907380735371437175317031
private theorem box27686_24_gram234_checked : box27686_24_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram234_run (by decide +kernel)

def box27686_24_gram228 : Tree 12 := .split 12 0x8073974087a3a3414031957475a1a4714371974175317031 3 7 (7441374756564) box27686_24_gram229 box27686_24_gram234
private theorem box27686_24_gram228_checked : box27686_24_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram228_run box27686_24_gram228_left_eq box27686_24_gram228_right_eq box27686_24_gram229_checked box27686_24_gram234_checked

private def box27686_24_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram227_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741))).map Grid.toRows)
private def box27686_24_gram235_run0 : Option (Grid 12) := box27686_24_gram235_run0Rows.map Grid.ofRows
private theorem box27686_24_gram235_run0_eq : (box27686_24_gram227_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741)) = box27686_24_gram235_run0 := by decide +kernel

private theorem box27686_24_gram235_run : box27686_24_gram227_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741) = box27686_24_gram235_run0 :=
  box27686_24_gram235_run0_eq

private def box27686_24_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram235_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram235_left : Option (Grid 12) := box27686_24_gram235_leftRows.map Grid.ofRows
private theorem box27686_24_gram235_left_eq : splitChild? row27686Orientation.signs box27686_24_gram235_run0 0 0 3 7 (7441374756564) false = box27686_24_gram235_left := by decide +kernel

private def box27686_24_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram235_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram235_right : Option (Grid 12) := box27686_24_gram235_rightRows.map Grid.ofRows
private theorem box27686_24_gram235_right_eq : splitChild? row27686Orientation.signs box27686_24_gram235_run0 0 0 3 7 (7441374756564) true = box27686_24_gram235_right := by decide +kernel

private def box27686_24_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram235_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_24_gram236_run0 : Option (Grid 12) := box27686_24_gram236_run0Rows.map Grid.ofRows
private theorem box27686_24_gram236_run0_eq : (box27686_24_gram235_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_24_gram236_run0 := by decide +kernel

private theorem box27686_24_gram236_run : box27686_24_gram235_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_24_gram236_run0 :=
  box27686_24_gram236_run0_eq

private def box27686_24_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram236_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram236_left : Option (Grid 12) := box27686_24_gram236_leftRows.map Grid.ofRows
private theorem box27686_24_gram236_left_eq : splitChild? row27686Orientation.signs box27686_24_gram236_run0 0 0 1 10 (151587809946824) false = box27686_24_gram236_left := by decide +kernel

private def box27686_24_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram236_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram236_right : Option (Grid 12) := box27686_24_gram236_rightRows.map Grid.ofRows
private theorem box27686_24_gram236_right_eq : splitChild? row27686Orientation.signs box27686_24_gram236_run0 0 0 1 10 (151587809946824) true = box27686_24_gram236_right := by decide +kernel

private def box27686_24_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram236_left.bind (run row27686Orientation.signs 32 0x87938493807398408793849380739840879384938073984084a787938073984084a7879384938073984084a787938493807398a38793a94098a387a3a341a041a940a073a471a051))).map Grid.toRows)
private def box27686_24_gram237_run0 : Option (Grid 12) := box27686_24_gram237_run0Rows.map Grid.ofRows
private theorem box27686_24_gram237_run0_eq : (box27686_24_gram236_left.bind (run row27686Orientation.signs 32 0x87938493807398408793849380739840879384938073984084a787938073984084a7879384938073984084a787938493807398a38793a94098a387a3a341a041a940a073a471a051)) = box27686_24_gram237_run0 := by decide +kernel

private def box27686_24_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram237_run0.bind (run row27686Orientation.signs 4 0x8793849380739840))).map Grid.toRows)
private def box27686_24_gram237_run32 : Option (Grid 12) := box27686_24_gram237_run32Rows.map Grid.ofRows
private theorem box27686_24_gram237_run32_eq : (box27686_24_gram237_run0.bind (run row27686Orientation.signs 4 0x8793849380739840)) = box27686_24_gram237_run32 := by decide +kernel

private theorem box27686_24_gram237_run : box27686_24_gram236_left.bind (run row27686Orientation.signs 36 0x87938493807398408793849380739840879384938073984084a787938073984084a7879384938073984084a787938493807398a38793a94098a387a3a341a041a940a073a471a051) = box27686_24_gram237_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x87938493807398408793849380739840879384938073984084a787938073984084a7879384938073984084a787938493807398a38793a94098a387a3a341a041a940a073a471a051 box27686_24_gram237_run0_eq (box27686_24_gram237_run32_eq)

private def box27686_24_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram237_run32 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram237_left : Option (Grid 12) := box27686_24_gram237_leftRows.map Grid.ofRows
private theorem box27686_24_gram237_left_eq : splitChild? row27686Orientation.signs box27686_24_gram237_run32 0 0 1 7 (-128525577849766) false = box27686_24_gram237_left := by decide +kernel

private def box27686_24_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram237_run32 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram237_right : Option (Grid 12) := box27686_24_gram237_rightRows.map Grid.ofRows
private theorem box27686_24_gram237_right_eq : splitChild? row27686Orientation.signs box27686_24_gram237_run32 0 0 1 7 (-128525577849766) true = box27686_24_gram237_right := by decide +kernel

private def box27686_24_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram237_left.bind (run row27686Orientation.signs 31 0xa094a983a073a341a49073a88793a9839073a341a4909740a98398739073a341a04140319840974084a787a38793849390738073a471a371437170319840))).map Grid.toRows)
private def box27686_24_gram238_run0 : Option (Grid 12) := box27686_24_gram238_run0Rows.map Grid.ofRows
private theorem box27686_24_gram238_run0_eq : (box27686_24_gram237_left.bind (run row27686Orientation.signs 31 0xa094a983a073a341a49073a88793a9839073a341a4909740a98398739073a341a04140319840974084a787a38793849390738073a471a371437170319840)) = box27686_24_gram238_run0 := by decide +kernel

private theorem box27686_24_gram238_run : box27686_24_gram237_left.bind (run row27686Orientation.signs 31 0xa094a983a073a341a49073a88793a9839073a341a4909740a98398739073a341a04140319840974084a787a38793849390738073a471a371437170319840) = box27686_24_gram238_run0 :=
  box27686_24_gram238_run0_eq

def box27686_24_gram238 : Tree 12 := .close 31 0xa094a983a073a341a49073a88793a9839073a341a4909740a98398739073a341a04140319840974084a787a38793849390738073a471a371437170319840
private theorem box27686_24_gram238_checked : box27686_24_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram238_run (by decide +kernel)

private def box27686_24_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram237_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a9839873527390735371a341a041403132709840974087a39073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_24_gram239_run0 : Option (Grid 12) := box27686_24_gram239_run0Rows.map Grid.ofRows
private theorem box27686_24_gram239_run0_eq : (box27686_24_gram237_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a9839873527390735371a341a041403132709840974087a39073807375a1a4718471a37143717031)) = box27686_24_gram239_run0 := by decide +kernel

private def box27686_24_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram239_run0.bind (run row27686Orientation.signs 17 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783))).map Grid.toRows)
private def box27686_24_gram239_run32 : Option (Grid 12) := box27686_24_gram239_run32Rows.map Grid.ofRows
private theorem box27686_24_gram239_run32_eq : (box27686_24_gram239_run0.bind (run row27686Orientation.signs 17 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783)) = box27686_24_gram239_run32 := by decide +kernel

private theorem box27686_24_gram239_run : box27686_24_gram237_right.bind (run row27686Orientation.signs 49 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a9839873527390735371a341a041403132709840974087a39073807375a1a4718471a37143717031) = box27686_24_gram239_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a9839873527390735371a341a041403132709840974087a39073807375a1a4718471a37143717031 box27686_24_gram239_run0_eq (box27686_24_gram239_run32_eq)

def box27686_24_gram239 : Tree 12 := .close 49 0x52b6b265b573b273b732b3a9a9b852b6b265b7a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b398879398739073a0515031a940974087a3a9839873527390735371a341a041403132709840974087a39073807375a1a4718471a37143717031
private theorem box27686_24_gram239_checked : box27686_24_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram237_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram239_run (by decide +kernel)

def box27686_24_gram237 : Tree 12 := .split 36 0x87938493807398408793849380739840879384938073984084a787938073984084a7879384938073984084a787938493807398a38793a94098a387a3a341a041a940a073a471a051 1 7 (-128525577849766) box27686_24_gram238 box27686_24_gram239
private theorem box27686_24_gram237_checked : box27686_24_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram237_run box27686_24_gram237_left_eq box27686_24_gram237_right_eq box27686_24_gram238_checked box27686_24_gram239_checked

private def box27686_24_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram236_right.bind (run row27686Orientation.signs 15 0x9840879380738471984084a787938493807398a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_24_gram240_run0 : Option (Grid 12) := box27686_24_gram240_run0Rows.map Grid.ofRows
private theorem box27686_24_gram240_run0_eq : (box27686_24_gram236_right.bind (run row27686Orientation.signs 15 0x9840879380738471984084a787938493807398a387a3a341a940a471a051)) = box27686_24_gram240_run0 := by decide +kernel

private theorem box27686_24_gram240_run : box27686_24_gram236_right.bind (run row27686Orientation.signs 15 0x9840879380738471984084a787938493807398a387a3a341a940a471a051) = box27686_24_gram240_run0 :=
  box27686_24_gram240_run0_eq

private def box27686_24_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram240_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram240_left : Option (Grid 12) := box27686_24_gram240_leftRows.map Grid.ofRows
private theorem box27686_24_gram240_left_eq : splitChild? row27686Orientation.signs box27686_24_gram240_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram240_left := by decide +kernel

private def box27686_24_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram240_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram240_right : Option (Grid 12) := box27686_24_gram240_rightRows.map Grid.ofRows
private theorem box27686_24_gram240_right_eq : splitChild? row27686Orientation.signs box27686_24_gram240_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram240_right := by decide +kernel

private def box27686_24_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram240_left.bind (run row27686Orientation.signs 25 0x7341431040a9a9b8ba81a940b198b1938193987391739740b39887a398739073a341a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_24_gram241_run0 : Option (Grid 12) := box27686_24_gram241_run0Rows.map Grid.ofRows
private theorem box27686_24_gram241_run0_eq : (box27686_24_gram240_left.bind (run row27686Orientation.signs 25 0x7341431040a9a9b8ba81a940b198b1938193987391739740b39887a398739073a341a0414031974087a3a471a37143717031)) = box27686_24_gram241_run0 := by decide +kernel

private theorem box27686_24_gram241_run : box27686_24_gram240_left.bind (run row27686Orientation.signs 25 0x7341431040a9a9b8ba81a940b198b1938193987391739740b39887a398739073a341a0414031974087a3a471a37143717031) = box27686_24_gram241_run0 :=
  box27686_24_gram241_run0_eq

def box27686_24_gram241 : Tree 12 := .close 25 0x7341431040a9a9b8ba81a940b198b1938193987391739740b39887a398739073a341a0414031974087a3a471a37143717031
private theorem box27686_24_gram241_checked : box27686_24_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram241_run (by decide +kernel)

private def box27686_24_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram240_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b39887939873a940974087a3527390735371a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_24_gram242_run0 : Option (Grid 12) := box27686_24_gram242_run0Rows.map Grid.ofRows
private theorem box27686_24_gram242_run0_eq : (box27686_24_gram240_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b39887939873a940974087a3527390735371a341a0414031327075a1a47143717031)) = box27686_24_gram242_run0 := by decide +kernel

private theorem box27686_24_gram242_run : box27686_24_gram240_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b39887939873a940974087a3527390735371a341a0414031327075a1a47143717031) = box27686_24_gram242_run0 :=
  box27686_24_gram242_run0_eq

def box27686_24_gram242 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b39887939873a940974087a3527390735371a341a0414031327075a1a47143717031
private theorem box27686_24_gram242_checked : box27686_24_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram242_run (by decide +kernel)

def box27686_24_gram240 : Tree 12 := .split 15 0x9840879380738471984084a787938493807398a387a3a341a940a471a051 1 7 (-128525577849766) box27686_24_gram241 box27686_24_gram242
private theorem box27686_24_gram240_checked : box27686_24_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram236_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram240_run box27686_24_gram240_left_eq box27686_24_gram240_right_eq box27686_24_gram241_checked box27686_24_gram242_checked

def box27686_24_gram236 : Tree 12 := .split 5 0x97404031507343717031 1 10 (151587809946824) box27686_24_gram237 box27686_24_gram240
private theorem box27686_24_gram236_checked : box27686_24_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram235_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram236_run box27686_24_gram236_left_eq box27686_24_gram236_right_eq box27686_24_gram237_checked box27686_24_gram240_checked

private def box27686_24_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram235_right.bind (run row27686Orientation.signs 24 0x84a78793984084a78793849390738073984084a7879384939870974087a390738073a3414031974087a3507343717031))).map Grid.toRows)
private def box27686_24_gram243_run0 : Option (Grid 12) := box27686_24_gram243_run0Rows.map Grid.ofRows
private theorem box27686_24_gram243_run0_eq : (box27686_24_gram235_right.bind (run row27686Orientation.signs 24 0x84a78793984084a78793849390738073984084a7879384939870974087a390738073a3414031974087a3507343717031)) = box27686_24_gram243_run0 := by decide +kernel

private theorem box27686_24_gram243_run : box27686_24_gram235_right.bind (run row27686Orientation.signs 24 0x84a78793984084a78793849390738073984084a7879384939870974087a390738073a3414031974087a3507343717031) = box27686_24_gram243_run0 :=
  box27686_24_gram243_run0_eq

private def box27686_24_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram243_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram243_left : Option (Grid 12) := box27686_24_gram243_leftRows.map Grid.ofRows
private theorem box27686_24_gram243_left_eq : splitChild? row27686Orientation.signs box27686_24_gram243_run0 0 0 1 10 (151587809946824) false = box27686_24_gram243_left := by decide +kernel

private def box27686_24_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram243_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram243_right : Option (Grid 12) := box27686_24_gram243_rightRows.map Grid.ofRows
private theorem box27686_24_gram243_right_eq : splitChild? row27686Orientation.signs box27686_24_gram243_run0 0 0 1 10 (151587809946824) true = box27686_24_gram243_right := by decide +kernel

private def box27686_24_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram243_left.bind (run row27686Orientation.signs 12 0x87a3a341984084a787a3879384938073a471a051a3419840))).map Grid.toRows)
private def box27686_24_gram244_run0 : Option (Grid 12) := box27686_24_gram244_run0Rows.map Grid.ofRows
private theorem box27686_24_gram244_run0_eq : (box27686_24_gram243_left.bind (run row27686Orientation.signs 12 0x87a3a341984084a787a3879384938073a471a051a3419840)) = box27686_24_gram244_run0 := by decide +kernel

private theorem box27686_24_gram244_run : box27686_24_gram243_left.bind (run row27686Orientation.signs 12 0x87a3a341984084a787a3879384938073a471a051a3419840) = box27686_24_gram244_run0 :=
  box27686_24_gram244_run0_eq

private def box27686_24_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram244_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram244_left : Option (Grid 12) := box27686_24_gram244_leftRows.map Grid.ofRows
private theorem box27686_24_gram244_left_eq : splitChild? row27686Orientation.signs box27686_24_gram244_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram244_left := by decide +kernel

private def box27686_24_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram244_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram244_right : Option (Grid 12) := box27686_24_gram244_rightRows.map Grid.ofRows
private theorem box27686_24_gram244_right_eq : splitChild? row27686Orientation.signs box27686_24_gram244_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram244_right := by decide +kernel

private def box27686_24_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram244_left.bind (run row27686Orientation.signs 16 0x913090a4a983987391738741a341403184a097408493a0738073a47143717031))).map Grid.toRows)
private def box27686_24_gram245_run0 : Option (Grid 12) := box27686_24_gram245_run0Rows.map Grid.ofRows
private theorem box27686_24_gram245_run0_eq : (box27686_24_gram244_left.bind (run row27686Orientation.signs 16 0x913090a4a983987391738741a341403184a097408493a0738073a47143717031)) = box27686_24_gram245_run0 := by decide +kernel

private theorem box27686_24_gram245_run : box27686_24_gram244_left.bind (run row27686Orientation.signs 16 0x913090a4a983987391738741a341403184a097408493a0738073a47143717031) = box27686_24_gram245_run0 :=
  box27686_24_gram245_run0_eq

def box27686_24_gram245 : Tree 12 := .close 16 0x913090a4a983987391738741a341403184a097408493a0738073a47143717031
private theorem box27686_24_gram245_checked : box27686_24_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram245_run (by decide +kernel)

private def box27686_24_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram244_right.bind (run row27686Orientation.signs 23 0xa094a9839073a341a4909840974097a3a983a073a341a490a940a983a07390738073a34140319740a47143717031))).map Grid.toRows)
private def box27686_24_gram246_run0 : Option (Grid 12) := box27686_24_gram246_run0Rows.map Grid.ofRows
private theorem box27686_24_gram246_run0_eq : (box27686_24_gram244_right.bind (run row27686Orientation.signs 23 0xa094a9839073a341a4909840974097a3a983a073a341a490a940a983a07390738073a34140319740a47143717031)) = box27686_24_gram246_run0 := by decide +kernel

private theorem box27686_24_gram246_run : box27686_24_gram244_right.bind (run row27686Orientation.signs 23 0xa094a9839073a341a4909840974097a3a983a073a341a490a940a983a07390738073a34140319740a47143717031) = box27686_24_gram246_run0 :=
  box27686_24_gram246_run0_eq

def box27686_24_gram246 : Tree 12 := .close 23 0xa094a9839073a341a4909840974097a3a983a073a341a490a940a983a07390738073a34140319740a47143717031
private theorem box27686_24_gram246_checked : box27686_24_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram246_run (by decide +kernel)

def box27686_24_gram244 : Tree 12 := .split 12 0x87a3a341984084a787a3879384938073a471a051a3419840 1 7 (-128525577849766) box27686_24_gram245 box27686_24_gram246
private theorem box27686_24_gram244_checked : box27686_24_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram243_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram244_run box27686_24_gram244_left_eq box27686_24_gram244_right_eq box27686_24_gram245_checked box27686_24_gram246_checked

private def box27686_24_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram243_right.bind (run row27686Orientation.signs 9 0x87a3a341984084a787a38493a471a051a341))).map Grid.toRows)
private def box27686_24_gram247_run0 : Option (Grid 12) := box27686_24_gram247_run0Rows.map Grid.ofRows
private theorem box27686_24_gram247_run0_eq : (box27686_24_gram243_right.bind (run row27686Orientation.signs 9 0x87a3a341984084a787a38493a471a051a341)) = box27686_24_gram247_run0 := by decide +kernel

private theorem box27686_24_gram247_run : box27686_24_gram243_right.bind (run row27686Orientation.signs 9 0x87a3a341984084a787a38493a471a051a341) = box27686_24_gram247_run0 :=
  box27686_24_gram247_run0_eq

private def box27686_24_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram247_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram247_left : Option (Grid 12) := box27686_24_gram247_leftRows.map Grid.ofRows
private theorem box27686_24_gram247_left_eq : splitChild? row27686Orientation.signs box27686_24_gram247_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram247_left := by decide +kernel

private def box27686_24_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram247_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram247_right : Option (Grid 12) := box27686_24_gram247_rightRows.map Grid.ofRows
private theorem box27686_24_gram247_right_eq : splitChild? row27686Orientation.signs box27686_24_gram247_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram247_right := by decide +kernel

private def box27686_24_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram247_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba839873b573957385735371a9409740b3a9b398a37587a375a38793a983b7839873907353718741a3414031a940974084a78493a073907375a1a471437175317031))).map Grid.toRows)
private def box27686_24_gram248_run0 : Option (Grid 12) := box27686_24_gram248_run0Rows.map Grid.ofRows
private theorem box27686_24_gram248_run0_eq : (box27686_24_gram247_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba839873b573957385735371a9409740b3a9b398a37587a375a38793a983b7839873907353718741a3414031a940974084a78493a073907375a1a471437175317031)) = box27686_24_gram248_run0 := by decide +kernel

private def box27686_24_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram248_run0.bind (run row27686Orientation.signs 11 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba83))).map Grid.toRows)
private def box27686_24_gram248_run32 : Option (Grid 12) := box27686_24_gram248_run32Rows.map Grid.ofRows
private theorem box27686_24_gram248_run32_eq : (box27686_24_gram248_run0.bind (run row27686Orientation.signs 11 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba83)) = box27686_24_gram248_run32 := by decide +kernel

private theorem box27686_24_gram248_run : box27686_24_gram247_left.bind (run row27686Orientation.signs 43 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba839873b573957385735371a9409740b3a9b398a37587a375a38793a983b7839873907353718741a3414031a940974084a78493a073907375a1a471437175317031) = box27686_24_gram248_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba839873b573957385735371a9409740b3a9b398a37587a375a38793a983b7839873907353718741a3414031a940974084a78493a073907375a1a471437175317031 box27686_24_gram248_run0_eq (box27686_24_gram248_run32_eq)

def box27686_24_gram248 : Tree 12 := .close 43 0xb783b753875385b9b3a9a9b895b8b7a885a78793ba839873b573957385735371a9409740b3a9b398a37587a375a38793a983b7839873907353718741a3414031a940974084a78493a073907375a1a471437175317031
private theorem box27686_24_gram248_checked : box27686_24_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram248_run (by decide +kernel)

private def box27686_24_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram247_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273527332a0b3a9a9b8b7a8ba81b781b1988793b1938193b3989873a2739173a940974087a3a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_24_gram249_run0 : Option (Grid 12) := box27686_24_gram249_run0Rows.map Grid.ofRows
private theorem box27686_24_gram249_run0_eq : (box27686_24_gram247_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273527332a0b3a9a9b8b7a8ba81b781b1988793b1938193b3989873a2739173a940974087a3a341a0414031327075a1a47143717031)) = box27686_24_gram249_run0 := by decide +kernel

private theorem box27686_24_gram249_run : box27686_24_gram247_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273527332a0b3a9a9b8b7a8ba81b781b1988793b1938193b3989873a2739173a940974087a3a341a0414031327075a1a47143717031) = box27686_24_gram249_run0 :=
  box27686_24_gram249_run0_eq

def box27686_24_gram249 : Tree 12 := .close 30 0x52b6b265b573b273527332a0b3a9a9b8b7a8ba81b781b1988793b1938193b3989873a2739173a940974087a3a341a0414031327075a1a47143717031
private theorem box27686_24_gram249_checked : box27686_24_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram249_run (by decide +kernel)

def box27686_24_gram247 : Tree 12 := .split 9 0x87a3a341984084a787a38493a471a051a341 1 7 (-128525577849766) box27686_24_gram248 box27686_24_gram249
private theorem box27686_24_gram247_checked : box27686_24_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram243_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram247_run box27686_24_gram247_left_eq box27686_24_gram247_right_eq box27686_24_gram248_checked box27686_24_gram249_checked

def box27686_24_gram243 : Tree 12 := .split 24 0x84a78793984084a78793849390738073984084a7879384939870974087a390738073a3414031974087a3507343717031 1 10 (151587809946824) box27686_24_gram244 box27686_24_gram247
private theorem box27686_24_gram243_checked : box27686_24_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram235_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram243_run box27686_24_gram243_left_eq box27686_24_gram243_right_eq box27686_24_gram244_checked box27686_24_gram247_checked

def box27686_24_gram235 : Tree 12 := .split 4 0x9541a341a4719741 3 7 (7441374756564) box27686_24_gram236 box27686_24_gram243
private theorem box27686_24_gram235_checked : box27686_24_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram235_run box27686_24_gram235_left_eq box27686_24_gram235_right_eq box27686_24_gram236_checked box27686_24_gram243_checked

def box27686_24_gram227 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139554158969716) box27686_24_gram228 box27686_24_gram235
private theorem box27686_24_gram227_checked : box27686_24_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram209_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram227_run box27686_24_gram227_left_eq box27686_24_gram227_right_eq box27686_24_gram228_checked box27686_24_gram235_checked

def box27686_24_gram209 : Tree 12 := .split 1 0x9173 1 10 (140224205541154) box27686_24_gram210 box27686_24_gram227
theorem box27686_24_gram209_checked : box27686_24_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram209_run box27686_24_gram209_left_eq box27686_24_gram209_right_eq box27686_24_gram210_checked box27686_24_gram227_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
