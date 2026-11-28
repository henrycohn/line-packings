module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram268_run : box27686_11_gram267_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram267_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram267_left

private def box27686_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram267_left 0 0 1 10 (158457135049806) false).map Grid.toRows)
private def box27686_11_gram268_left : Option (Grid 12) := box27686_11_gram268_leftRows.map Grid.ofRows
private theorem box27686_11_gram268_left_eq : splitChild? row27686Orientation.signs box27686_11_gram267_left 0 0 1 10 (158457135049806) false = box27686_11_gram268_left := by decide +kernel

private def box27686_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram267_left 0 0 1 10 (158457135049806) true).map Grid.toRows)
private def box27686_11_gram268_right : Option (Grid 12) := box27686_11_gram268_rightRows.map Grid.ofRows
private theorem box27686_11_gram268_right_eq : splitChild? row27686Orientation.signs box27686_11_gram267_left 0 0 1 10 (158457135049806) true = box27686_11_gram268_right := by decide +kernel

private theorem box27686_11_gram269_run : box27686_11_gram268_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram268_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram268_left

private def box27686_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram268_left 0 0 1 7 (-68620652017663) false).map Grid.toRows)
private def box27686_11_gram269_left : Option (Grid 12) := box27686_11_gram269_leftRows.map Grid.ofRows
private theorem box27686_11_gram269_left_eq : splitChild? row27686Orientation.signs box27686_11_gram268_left 0 0 1 7 (-68620652017663) false = box27686_11_gram269_left := by decide +kernel

private def box27686_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram268_left 0 0 1 7 (-68620652017663) true).map Grid.toRows)
private def box27686_11_gram269_right : Option (Grid 12) := box27686_11_gram269_rightRows.map Grid.ofRows
private theorem box27686_11_gram269_right_eq : splitChild? row27686Orientation.signs box27686_11_gram268_left 0 0 1 7 (-68620652017663) true = box27686_11_gram269_right := by decide +kernel

private def box27686_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram269_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
private def box27686_11_gram270_run0 : Option (Grid 12) := box27686_11_gram270_run0Rows.map Grid.ofRows
private theorem box27686_11_gram270_run0_eq : (box27686_11_gram269_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_11_gram270_run0 := by decide +kernel

private theorem box27686_11_gram270_run : box27686_11_gram269_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_11_gram270_run0 :=
  box27686_11_gram270_run0_eq

private def box27686_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_run0 0 0 1 10 (135610589349809) false).map Grid.toRows)
private def box27686_11_gram270_left : Option (Grid 12) := box27686_11_gram270_leftRows.map Grid.ofRows
private theorem box27686_11_gram270_left_eq : splitChild? row27686Orientation.signs box27686_11_gram270_run0 0 0 1 10 (135610589349809) false = box27686_11_gram270_left := by decide +kernel

private def box27686_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_run0 0 0 1 10 (135610589349809) true).map Grid.toRows)
private def box27686_11_gram270_right : Option (Grid 12) := box27686_11_gram270_rightRows.map Grid.ofRows
private theorem box27686_11_gram270_right_eq : splitChild? row27686Orientation.signs box27686_11_gram270_run0 0 0 1 10 (135610589349809) true = box27686_11_gram270_right := by decide +kernel

private theorem box27686_11_gram271_run : box27686_11_gram270_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram270_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram270_left

private def box27686_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_left 0 0 1 7 (-90692347833738) false).map Grid.toRows)
private def box27686_11_gram271_left : Option (Grid 12) := box27686_11_gram271_leftRows.map Grid.ofRows
private theorem box27686_11_gram271_left_eq : splitChild? row27686Orientation.signs box27686_11_gram270_left 0 0 1 7 (-90692347833738) false = box27686_11_gram271_left := by decide +kernel

private def box27686_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_left 0 0 1 7 (-90692347833738) true).map Grid.toRows)
private def box27686_11_gram271_right : Option (Grid 12) := box27686_11_gram271_rightRows.map Grid.ofRows
private theorem box27686_11_gram271_right_eq : splitChild? row27686Orientation.signs box27686_11_gram270_left 0 0 1 7 (-90692347833738) true = box27686_11_gram271_right := by decide +kernel

private def box27686_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram271_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_11_gram272_run0 : Option (Grid 12) := box27686_11_gram272_run0Rows.map Grid.ofRows
private theorem box27686_11_gram272_run0_eq : (box27686_11_gram271_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_11_gram272_run0 := by decide +kernel

private theorem box27686_11_gram272_run : box27686_11_gram271_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_11_gram272_run0 :=
  box27686_11_gram272_run0_eq

def box27686_11_gram272 : Tree 12 := .close 3 0x714343717341
private theorem box27686_11_gram272_checked : box27686_11_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram272_run (by decide +kernel)

private def box27686_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram271_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_11_gram273_run0 : Option (Grid 12) := box27686_11_gram273_run0Rows.map Grid.ofRows
private theorem box27686_11_gram273_run0_eq : (box27686_11_gram271_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_11_gram273_run0 := by decide +kernel

private theorem box27686_11_gram273_run : box27686_11_gram271_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_11_gram273_run0 :=
  box27686_11_gram273_run0_eq

def box27686_11_gram273 : Tree 12 := .close 3 0x714343717341
private theorem box27686_11_gram273_checked : box27686_11_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram273_run (by decide +kernel)

def box27686_11_gram271 : Tree 12 := .split 0 0x0 1 7 (-90692347833738) box27686_11_gram272 box27686_11_gram273
private theorem box27686_11_gram271_checked : box27686_11_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram271_run box27686_11_gram271_left_eq box27686_11_gram271_right_eq box27686_11_gram272_checked box27686_11_gram273_checked

private theorem box27686_11_gram274_run : box27686_11_gram270_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram270_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram270_right

private def box27686_11_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_right 0 0 1 7 (-90692347833738) false).map Grid.toRows)
private def box27686_11_gram274_left : Option (Grid 12) := box27686_11_gram274_leftRows.map Grid.ofRows
private theorem box27686_11_gram274_left_eq : splitChild? row27686Orientation.signs box27686_11_gram270_right 0 0 1 7 (-90692347833738) false = box27686_11_gram274_left := by decide +kernel

private def box27686_11_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram270_right 0 0 1 7 (-90692347833738) true).map Grid.toRows)
private def box27686_11_gram274_right : Option (Grid 12) := box27686_11_gram274_rightRows.map Grid.ofRows
private theorem box27686_11_gram274_right_eq : splitChild? row27686Orientation.signs box27686_11_gram270_right 0 0 1 7 (-90692347833738) true = box27686_11_gram274_right := by decide +kernel

private def box27686_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram274_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_11_gram275_run0 : Option (Grid 12) := box27686_11_gram275_run0Rows.map Grid.ofRows
private theorem box27686_11_gram275_run0_eq : (box27686_11_gram274_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_11_gram275_run0 := by decide +kernel

private theorem box27686_11_gram275_run : box27686_11_gram274_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_11_gram275_run0 :=
  box27686_11_gram275_run0_eq

def box27686_11_gram275 : Tree 12 := .close 3 0x714343717341
private theorem box27686_11_gram275_checked : box27686_11_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram274_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram275_run (by decide +kernel)

private def box27686_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram274_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_11_gram276_run0 : Option (Grid 12) := box27686_11_gram276_run0Rows.map Grid.ofRows
private theorem box27686_11_gram276_run0_eq : (box27686_11_gram274_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_11_gram276_run0 := by decide +kernel

private theorem box27686_11_gram276_run : box27686_11_gram274_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_11_gram276_run0 :=
  box27686_11_gram276_run0_eq

def box27686_11_gram276 : Tree 12 := .close 3 0x714343717341
private theorem box27686_11_gram276_checked : box27686_11_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram274_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram276_run (by decide +kernel)

def box27686_11_gram274 : Tree 12 := .split 0 0x0 1 7 (-90692347833738) box27686_11_gram275 box27686_11_gram276
private theorem box27686_11_gram274_checked : box27686_11_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram274_run box27686_11_gram274_left_eq box27686_11_gram274_right_eq box27686_11_gram275_checked box27686_11_gram276_checked

def box27686_11_gram270 : Tree 12 := .split 3 0x4375547175a1 1 10 (135610589349809) box27686_11_gram271 box27686_11_gram274
private theorem box27686_11_gram270_checked : box27686_11_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram270_run box27686_11_gram270_left_eq box27686_11_gram270_right_eq box27686_11_gram271_checked box27686_11_gram274_checked

private def box27686_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram269_right.bind (run row27686Orientation.signs 11 0x2130703232707032327070323270703171a3a471a371))).map Grid.toRows)
private def box27686_11_gram277_run0 : Option (Grid 12) := box27686_11_gram277_run0Rows.map Grid.ofRows
private theorem box27686_11_gram277_run0_eq : (box27686_11_gram269_right.bind (run row27686Orientation.signs 11 0x2130703232707032327070323270703171a3a471a371)) = box27686_11_gram277_run0 := by decide +kernel

private theorem box27686_11_gram277_run : box27686_11_gram269_right.bind (run row27686Orientation.signs 11 0x2130703232707032327070323270703171a3a471a371) = box27686_11_gram277_run0 :=
  box27686_11_gram277_run0_eq

private def box27686_11_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram277_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram277_left : Option (Grid 12) := box27686_11_gram277_leftRows.map Grid.ofRows
private theorem box27686_11_gram277_left_eq : splitChild? row27686Orientation.signs box27686_11_gram277_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram277_left := by decide +kernel

private def box27686_11_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram277_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram277_right : Option (Grid 12) := box27686_11_gram277_rightRows.map Grid.ofRows
private theorem box27686_11_gram277_right_eq : splitChild? row27686Orientation.signs box27686_11_gram277_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram277_right := by decide +kernel

private def box27686_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram277_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_11_gram278_run0 : Option (Grid 12) := box27686_11_gram278_run0Rows.map Grid.ofRows
private theorem box27686_11_gram278_run0_eq : (box27686_11_gram277_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_11_gram278_run0 := by decide +kernel

private theorem box27686_11_gram278_run : box27686_11_gram277_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_11_gram278_run0 :=
  box27686_11_gram278_run0_eq

def box27686_11_gram278 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_11_gram278_checked : box27686_11_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram278_run (by decide +kernel)

private def box27686_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram277_right.bind (run row27686Orientation.signs 13 0x7310713270323271703173217130213032102173703270313270))).map Grid.toRows)
private def box27686_11_gram279_run0 : Option (Grid 12) := box27686_11_gram279_run0Rows.map Grid.ofRows
private theorem box27686_11_gram279_run0_eq : (box27686_11_gram277_right.bind (run row27686Orientation.signs 13 0x7310713270323271703173217130213032102173703270313270)) = box27686_11_gram279_run0 := by decide +kernel

private theorem box27686_11_gram279_run : box27686_11_gram277_right.bind (run row27686Orientation.signs 13 0x7310713270323271703173217130213032102173703270313270) = box27686_11_gram279_run0 :=
  box27686_11_gram279_run0_eq

def box27686_11_gram279 : Tree 12 := .close 13 0x7310713270323271703173217130213032102173703270313270
private theorem box27686_11_gram279_checked : box27686_11_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram279_run (by decide +kernel)

def box27686_11_gram277 : Tree 12 := .split 11 0x2130703232707032327070323270703171a3a471a371 3 7 (-58167268498299) box27686_11_gram278 box27686_11_gram279
private theorem box27686_11_gram277_checked : box27686_11_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram277_run box27686_11_gram277_left_eq box27686_11_gram277_right_eq box27686_11_gram278_checked box27686_11_gram279_checked

def box27686_11_gram269 : Tree 12 := .split 0 0x0 1 7 (-68620652017663) box27686_11_gram270 box27686_11_gram277
private theorem box27686_11_gram269_checked : box27686_11_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram268_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram269_run box27686_11_gram269_left_eq box27686_11_gram269_right_eq box27686_11_gram270_checked box27686_11_gram277_checked

private def box27686_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram268_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_11_gram280_run0 : Option (Grid 12) := box27686_11_gram280_run0Rows.map Grid.ofRows
private theorem box27686_11_gram280_run0_eq : (box27686_11_gram268_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_11_gram280_run0 := by decide +kernel

private theorem box27686_11_gram280_run : box27686_11_gram268_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_11_gram280_run0 :=
  box27686_11_gram280_run0_eq

def box27686_11_gram280 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_11_gram280_checked : box27686_11_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram280_run (by decide +kernel)

def box27686_11_gram268 : Tree 12 := .split 0 0x0 1 10 (158457135049806) box27686_11_gram269 box27686_11_gram280
theorem box27686_11_gram268_checked : box27686_11_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram268_run box27686_11_gram268_left_eq box27686_11_gram268_right_eq box27686_11_gram269_checked box27686_11_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
