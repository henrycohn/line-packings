module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram290_run : box30328_20_gram289_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram289_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram289_left

private def box30328_20_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram289_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram290_left : Option (Grid 12) := box30328_20_gram290_leftRows.map Grid.ofRows
private theorem box30328_20_gram290_left_eq : splitChild? row30328Orientation.signs box30328_20_gram289_left 0 0 5 7 (-144259190227577) false = box30328_20_gram290_left := by decide +kernel

private def box30328_20_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram289_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram290_right : Option (Grid 12) := box30328_20_gram290_rightRows.map Grid.ofRows
private theorem box30328_20_gram290_right_eq : splitChild? row30328Orientation.signs box30328_20_gram289_left 0 0 5 7 (-144259190227577) true = box30328_20_gram290_right := by decide +kernel

private def box30328_20_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram290_left.bind (run row30328Orientation.signs 3 0x712072b571a5))).map Grid.toRows)
private def box30328_20_gram291_run0 : Option (Grid 12) := box30328_20_gram291_run0Rows.map Grid.ofRows
private theorem box30328_20_gram291_run0_eq : (box30328_20_gram290_left.bind (run row30328Orientation.signs 3 0x712072b571a5)) = box30328_20_gram291_run0 := by decide +kernel

private theorem box30328_20_gram291_run : box30328_20_gram290_left.bind (run row30328Orientation.signs 3 0x712072b571a5) = box30328_20_gram291_run0 :=
  box30328_20_gram291_run0_eq

private def box30328_20_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram291_run0 0 0 0 5 (196213132580240) false).map Grid.toRows)
private def box30328_20_gram291_left : Option (Grid 12) := box30328_20_gram291_leftRows.map Grid.ofRows
private theorem box30328_20_gram291_left_eq : splitChild? row30328Orientation.signs box30328_20_gram291_run0 0 0 0 5 (196213132580240) false = box30328_20_gram291_left := by decide +kernel

private def box30328_20_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram291_run0 0 0 0 5 (196213132580240) true).map Grid.toRows)
private def box30328_20_gram291_right : Option (Grid 12) := box30328_20_gram291_rightRows.map Grid.ofRows
private theorem box30328_20_gram291_right_eq : splitChild? row30328Orientation.signs box30328_20_gram291_run0 0 0 0 5 (196213132580240) true = box30328_20_gram291_right := by decide +kernel

private def box30328_20_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram291_left.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b170721072b571a5a172b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_20_gram292_run0 : Option (Grid 12) := box30328_20_gram292_run0Rows.map Grid.ofRows
private theorem box30328_20_gram292_run0_eq : (box30328_20_gram291_left.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b170721072b571a5a172b052b2717120721072b571a5a152b2512150)) = box30328_20_gram292_run0 := by decide +kernel

private theorem box30328_20_gram292_run : box30328_20_gram291_left.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b170721072b571a5a172b052b2717120721072b571a5a152b2512150) = box30328_20_gram292_run0 :=
  box30328_20_gram292_run0_eq

def box30328_20_gram292 : Tree 12 := .close 18 0xb052b271b07171b0b170721072b571a5a172b052b2717120721072b571a5a152b2512150
private theorem box30328_20_gram292_checked : box30328_20_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram292_run (by decide +kernel)

private def box30328_20_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram291_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617272b172a0a670b170a0726072b052b271a05171b02170721097a692a672b571a5a672a172b052b271b0717120721072b571a5a152b052b25172512150))).map Grid.toRows)
private def box30328_20_gram293_run0 : Option (Grid 12) := box30328_20_gram293_run0Rows.map Grid.ofRows
private theorem box30328_20_gram293_run0_eq : (box30328_20_gram291_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617272b172a0a670b170a0726072b052b271a05171b02170721097a692a672b571a5a672a172b052b271b0717120721072b571a5a152b052b25172512150)) = box30328_20_gram293_run0 := by decide +kernel

private def box30328_20_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram293_run0.bind (run row30328Orientation.signs 2 0x61a9a172))).map Grid.toRows)
private def box30328_20_gram293_run32 : Option (Grid 12) := box30328_20_gram293_run32Rows.map Grid.ofRows
private theorem box30328_20_gram293_run32_eq : (box30328_20_gram293_run0.bind (run row30328Orientation.signs 2 0x61a9a172)) = box30328_20_gram293_run32 := by decide +kernel

private theorem box30328_20_gram293_run : box30328_20_gram291_right.bind (run row30328Orientation.signs 34 0x61a9a1729172617272b172a0a670b170a0726072b052b271a05171b02170721097a692a672b571a5a672a172b052b271b0717120721072b571a5a152b052b25172512150) = box30328_20_gram293_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x61a9a1729172617272b172a0a670b170a0726072b052b271a05171b02170721097a692a672b571a5a672a172b052b271b0717120721072b571a5a152b052b25172512150 box30328_20_gram293_run0_eq (box30328_20_gram293_run32_eq)

def box30328_20_gram293 : Tree 12 := .close 34 0x61a9a1729172617272b172a0a670b170a0726072b052b271a05171b02170721097a692a672b571a5a672a172b052b271b0717120721072b571a5a152b052b25172512150
private theorem box30328_20_gram293_checked : box30328_20_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram293_run (by decide +kernel)

def box30328_20_gram291 : Tree 12 := .split 3 0x712072b571a5 0 5 (196213132580240) box30328_20_gram292 box30328_20_gram293
private theorem box30328_20_gram291_checked : box30328_20_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram291_run box30328_20_gram291_left_eq box30328_20_gram291_right_eq box30328_20_gram292_checked box30328_20_gram293_checked

private def box30328_20_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram290_right.bind (run row30328Orientation.signs 29 0x502121707250715072b571a5a152b25172512170712072b571a5a152b251217072b571a5a152b251217071a5a152217072b5b251217072b571a5))).map Grid.toRows)
private def box30328_20_gram294_run0 : Option (Grid 12) := box30328_20_gram294_run0Rows.map Grid.ofRows
private theorem box30328_20_gram294_run0_eq : (box30328_20_gram290_right.bind (run row30328Orientation.signs 29 0x502121707250715072b571a5a152b25172512170712072b571a5a152b251217072b571a5a152b251217071a5a152217072b5b251217072b571a5)) = box30328_20_gram294_run0 := by decide +kernel

private theorem box30328_20_gram294_run : box30328_20_gram290_right.bind (run row30328Orientation.signs 29 0x502121707250715072b571a5a152b25172512170712072b571a5a152b251217072b571a5a152b251217071a5a152217072b5b251217072b571a5) = box30328_20_gram294_run0 :=
  box30328_20_gram294_run0_eq

def box30328_20_gram294 : Tree 12 := .close 29 0x502121707250715072b571a5a152b25172512170712072b571a5a152b251217072b571a5a152b251217071a5a152217072b5b251217072b571a5
private theorem box30328_20_gram294_checked : box30328_20_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram290_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram294_run (by decide +kernel)

def box30328_20_gram290 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram291 box30328_20_gram294
theorem box30328_20_gram290_checked : box30328_20_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram289_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram290_run box30328_20_gram290_left_eq box30328_20_gram290_right_eq box30328_20_gram291_checked box30328_20_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
