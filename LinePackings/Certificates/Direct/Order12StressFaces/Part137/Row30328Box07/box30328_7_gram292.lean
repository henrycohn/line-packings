module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram230_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_7_gram292_run0 : Option (Grid 12) := box30328_7_gram292_run0Rows.map Grid.ofRows
private theorem box30328_7_gram292_run0_eq : (box30328_7_gram230_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_7_gram292_run0 := by decide +kernel

private theorem box30328_7_gram292_run : box30328_7_gram230_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_7_gram292_run0 :=
  box30328_7_gram292_run0_eq

private def box30328_7_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram292_run0 0 0 0 5 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram292_left : Option (Grid 12) := box30328_7_gram292_leftRows.map Grid.ofRows
private theorem box30328_7_gram292_left_eq : splitChild? row30328Orientation.signs box30328_7_gram292_run0 0 0 0 5 (158290810099673) false = box30328_7_gram292_left := by decide +kernel

private def box30328_7_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram292_run0 0 0 0 5 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram292_right : Option (Grid 12) := box30328_7_gram292_rightRows.map Grid.ofRows
private theorem box30328_7_gram292_right_eq : splitChild? row30328Orientation.signs box30328_7_gram292_run0 0 0 0 5 (158290810099673) true = box30328_7_gram292_right := by decide +kernel

private theorem box30328_7_gram293_run : box30328_7_gram292_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram292_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram292_left

private def box30328_7_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram292_left 0 0 0 7 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram293_left : Option (Grid 12) := box30328_7_gram293_leftRows.map Grid.ofRows
private theorem box30328_7_gram293_left_eq : splitChild? row30328Orientation.signs box30328_7_gram292_left 0 0 0 7 (158290810099673) false = box30328_7_gram293_left := by decide +kernel

private def box30328_7_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram292_left 0 0 0 7 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram293_right : Option (Grid 12) := box30328_7_gram293_rightRows.map Grid.ofRows
private theorem box30328_7_gram293_right_eq : splitChild? row30328Orientation.signs box30328_7_gram292_left 0 0 0 7 (158290810099673) true = box30328_7_gram293_right := by decide +kernel

private theorem box30328_7_gram294_run : box30328_7_gram293_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram293_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram293_left

private def box30328_7_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram293_left 0 0 5 7 (-73749588890059) false).map Grid.toRows)
private def box30328_7_gram294_left : Option (Grid 12) := box30328_7_gram294_leftRows.map Grid.ofRows
private theorem box30328_7_gram294_left_eq : splitChild? row30328Orientation.signs box30328_7_gram293_left 0 0 5 7 (-73749588890059) false = box30328_7_gram294_left := by decide +kernel

private def box30328_7_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram293_left 0 0 5 7 (-73749588890059) true).map Grid.toRows)
private def box30328_7_gram294_right : Option (Grid 12) := box30328_7_gram294_rightRows.map Grid.ofRows
private theorem box30328_7_gram294_right_eq : splitChild? row30328Orientation.signs box30328_7_gram293_left 0 0 5 7 (-73749588890059) true = box30328_7_gram294_right := by decide +kernel

private def box30328_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram294_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_7_gram295_run0 : Option (Grid 12) := box30328_7_gram295_run0Rows.map Grid.ofRows
private theorem box30328_7_gram295_run0_eq : (box30328_7_gram294_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_7_gram295_run0 := by decide +kernel

private theorem box30328_7_gram295_run : box30328_7_gram294_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_7_gram295_run0 :=
  box30328_7_gram295_run0_eq

private def box30328_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram295_run0 0 0 0 5 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram295_left : Option (Grid 12) := box30328_7_gram295_leftRows.map Grid.ofRows
private theorem box30328_7_gram295_left_eq : splitChild? row30328Orientation.signs box30328_7_gram295_run0 0 0 0 5 (134803401766387) false = box30328_7_gram295_left := by decide +kernel

private def box30328_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram295_run0 0 0 0 5 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram295_right : Option (Grid 12) := box30328_7_gram295_rightRows.map Grid.ofRows
private theorem box30328_7_gram295_right_eq : splitChild? row30328Orientation.signs box30328_7_gram295_run0 0 0 0 5 (134803401766387) true = box30328_7_gram295_right := by decide +kernel

private def box30328_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram295_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_7_gram296_run0 : Option (Grid 12) := box30328_7_gram296_run0Rows.map Grid.ofRows
private theorem box30328_7_gram296_run0_eq : (box30328_7_gram295_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150)) = box30328_7_gram296_run0 := by decide +kernel

private theorem box30328_7_gram296_run : box30328_7_gram295_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150) = box30328_7_gram296_run0 :=
  box30328_7_gram296_run0_eq

def box30328_7_gram296 : Tree 12 := .close 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150
private theorem box30328_7_gram296_checked : box30328_7_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram295_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram296_run (by decide +kernel)

private def box30328_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram295_right.bind (run row30328Orientation.signs 10 0x763063b8b38787308052821082b6865081502150))).map Grid.toRows)
private def box30328_7_gram297_run0 : Option (Grid 12) := box30328_7_gram297_run0Rows.map Grid.ofRows
private theorem box30328_7_gram297_run0_eq : (box30328_7_gram295_right.bind (run row30328Orientation.signs 10 0x763063b8b38787308052821082b6865081502150)) = box30328_7_gram297_run0 := by decide +kernel

private theorem box30328_7_gram297_run : box30328_7_gram295_right.bind (run row30328Orientation.signs 10 0x763063b8b38787308052821082b6865081502150) = box30328_7_gram297_run0 :=
  box30328_7_gram297_run0_eq

def box30328_7_gram297 : Tree 12 := .close 10 0x763063b8b38787308052821082b6865081502150
private theorem box30328_7_gram297_checked : box30328_7_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram295_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram297_run (by decide +kernel)

def box30328_7_gram295 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (134803401766387) box30328_7_gram296 box30328_7_gram297
private theorem box30328_7_gram295_checked : box30328_7_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram294_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram295_run box30328_7_gram295_left_eq box30328_7_gram295_right_eq box30328_7_gram296_checked box30328_7_gram297_checked

private def box30328_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram294_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_7_gram298_run0 : Option (Grid 12) := box30328_7_gram298_run0Rows.map Grid.ofRows
private theorem box30328_7_gram298_run0_eq : (box30328_7_gram294_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_7_gram298_run0 := by decide +kernel

private theorem box30328_7_gram298_run : box30328_7_gram294_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_7_gram298_run0 :=
  box30328_7_gram298_run0_eq

def box30328_7_gram298 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_7_gram298_checked : box30328_7_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram298_run (by decide +kernel)

def box30328_7_gram294 : Tree 12 := .split 0 0x0 5 7 (-73749588890059) box30328_7_gram295 box30328_7_gram298
private theorem box30328_7_gram294_checked : box30328_7_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram293_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram294_run box30328_7_gram294_left_eq box30328_7_gram294_right_eq box30328_7_gram295_checked box30328_7_gram298_checked

private def box30328_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram293_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_7_gram299_run0 : Option (Grid 12) := box30328_7_gram299_run0Rows.map Grid.ofRows
private theorem box30328_7_gram299_run0_eq : (box30328_7_gram293_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230)) = box30328_7_gram299_run0 := by decide +kernel

private theorem box30328_7_gram299_run : box30328_7_gram293_right.bind (run row30328Orientation.signs 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230) = box30328_7_gram299_run0 :=
  box30328_7_gram299_run0_eq

def box30328_7_gram299 : Tree 12 := .close 23 0xa32032a772a6a376a273a073a672a3726372a07232707230a320632032a772a6a073a672a372327072a6a6727230
private theorem box30328_7_gram299_checked : box30328_7_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram299_run (by decide +kernel)

def box30328_7_gram293 : Tree 12 := .split 0 0x0 0 7 (158290810099673) box30328_7_gram294 box30328_7_gram299
private theorem box30328_7_gram293_checked : box30328_7_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram293_run box30328_7_gram293_left_eq box30328_7_gram293_right_eq box30328_7_gram294_checked box30328_7_gram299_checked

private def box30328_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram292_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_7_gram300_run0 : Option (Grid 12) := box30328_7_gram300_run0Rows.map Grid.ofRows
private theorem box30328_7_gram300_run0_eq : (box30328_7_gram292_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_7_gram300_run0 := by decide +kernel

private theorem box30328_7_gram300_run : box30328_7_gram292_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_7_gram300_run0 :=
  box30328_7_gram300_run0_eq

private def box30328_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram300_run0 0 0 0 7 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram300_left : Option (Grid 12) := box30328_7_gram300_leftRows.map Grid.ofRows
private theorem box30328_7_gram300_left_eq : splitChild? row30328Orientation.signs box30328_7_gram300_run0 0 0 0 7 (158290810099673) false = box30328_7_gram300_left := by decide +kernel

private def box30328_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram300_run0 0 0 0 7 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram300_right : Option (Grid 12) := box30328_7_gram300_rightRows.map Grid.ofRows
private theorem box30328_7_gram300_right_eq : splitChild? row30328Orientation.signs box30328_7_gram300_run0 0 0 0 7 (158290810099673) true = box30328_7_gram300_right := by decide +kernel

private theorem box30328_7_gram301_run : box30328_7_gram300_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram300_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram300_left

private def box30328_7_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram300_left 0 0 5 7 (-73749588890059) false).map Grid.toRows)
private def box30328_7_gram301_left : Option (Grid 12) := box30328_7_gram301_leftRows.map Grid.ofRows
private theorem box30328_7_gram301_left_eq : splitChild? row30328Orientation.signs box30328_7_gram300_left 0 0 5 7 (-73749588890059) false = box30328_7_gram301_left := by decide +kernel

private def box30328_7_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram300_left 0 0 5 7 (-73749588890059) true).map Grid.toRows)
private def box30328_7_gram301_right : Option (Grid 12) := box30328_7_gram301_rightRows.map Grid.ofRows
private theorem box30328_7_gram301_right_eq : splitChild? row30328Orientation.signs box30328_7_gram300_left 0 0 5 7 (-73749588890059) true = box30328_7_gram301_right := by decide +kernel

private def box30328_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram301_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75))).map Grid.toRows)
private def box30328_7_gram302_run0 : Option (Grid 12) := box30328_7_gram302_run0Rows.map Grid.ofRows
private theorem box30328_7_gram302_run0_eq : (box30328_7_gram301_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75)) = box30328_7_gram302_run0 := by decide +kernel

private theorem box30328_7_gram302_run : box30328_7_gram301_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75) = box30328_7_gram302_run0 :=
  box30328_7_gram302_run0_eq

private def box30328_7_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram302_run0 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram302_left : Option (Grid 12) := box30328_7_gram302_leftRows.map Grid.ofRows
private theorem box30328_7_gram302_left_eq : splitChild? row30328Orientation.signs box30328_7_gram302_run0 0 0 0 5 (181778218432959) false = box30328_7_gram302_left := by decide +kernel

private def box30328_7_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram302_run0 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram302_right : Option (Grid 12) := box30328_7_gram302_rightRows.map Grid.ofRows
private theorem box30328_7_gram302_right_eq : splitChild? row30328Orientation.signs box30328_7_gram302_run0 0 0 0 5 (181778218432959) true = box30328_7_gram302_right := by decide +kernel

private def box30328_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram302_left.bind (run row30328Orientation.signs 7 0xb076605286506520605265206052))).map Grid.toRows)
private def box30328_7_gram303_run0 : Option (Grid 12) := box30328_7_gram303_run0Rows.map Grid.ofRows
private theorem box30328_7_gram303_run0_eq : (box30328_7_gram302_left.bind (run row30328Orientation.signs 7 0xb076605286506520605265206052)) = box30328_7_gram303_run0 := by decide +kernel

private theorem box30328_7_gram303_run : box30328_7_gram302_left.bind (run row30328Orientation.signs 7 0xb076605286506520605265206052) = box30328_7_gram303_run0 :=
  box30328_7_gram303_run0_eq

private def box30328_7_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram303_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram303_left : Option (Grid 12) := box30328_7_gram303_leftRows.map Grid.ofRows
private theorem box30328_7_gram303_left_eq : splitChild? row30328Orientation.signs box30328_7_gram303_run0 0 0 0 7 (134803401766387) false = box30328_7_gram303_left := by decide +kernel

private def box30328_7_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram303_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram303_right : Option (Grid 12) := box30328_7_gram303_rightRows.map Grid.ofRows
private theorem box30328_7_gram303_right_eq : splitChild? row30328Orientation.signs box30328_7_gram303_run0 0 0 0 7 (134803401766387) true = box30328_7_gram303_right := by decide +kernel

private def box30328_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram303_left.bind (run row30328Orientation.signs 8 0x652060b8b0a780b6b085807386708760))).map Grid.toRows)
private def box30328_7_gram304_run0 : Option (Grid 12) := box30328_7_gram304_run0Rows.map Grid.ofRows
private theorem box30328_7_gram304_run0_eq : (box30328_7_gram303_left.bind (run row30328Orientation.signs 8 0x652060b8b0a780b6b085807386708760)) = box30328_7_gram304_run0 := by decide +kernel

private theorem box30328_7_gram304_run : box30328_7_gram303_left.bind (run row30328Orientation.signs 8 0x652060b8b0a780b6b085807386708760) = box30328_7_gram304_run0 :=
  box30328_7_gram304_run0_eq

def box30328_7_gram304 : Tree 12 := .close 8 0x652060b8b0a780b6b085807386708760
private theorem box30328_7_gram304_checked : box30328_7_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram303_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram304_run (by decide +kernel)

private def box30328_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram303_right.bind (run row30328Orientation.signs 8 0x65808560652060b8b0a7b076a0738073))).map Grid.toRows)
private def box30328_7_gram305_run0 : Option (Grid 12) := box30328_7_gram305_run0Rows.map Grid.ofRows
private theorem box30328_7_gram305_run0_eq : (box30328_7_gram303_right.bind (run row30328Orientation.signs 8 0x65808560652060b8b0a7b076a0738073)) = box30328_7_gram305_run0 := by decide +kernel

private theorem box30328_7_gram305_run : box30328_7_gram303_right.bind (run row30328Orientation.signs 8 0x65808560652060b8b0a7b076a0738073) = box30328_7_gram305_run0 :=
  box30328_7_gram305_run0_eq

def box30328_7_gram305 : Tree 12 := .close 8 0x65808560652060b8b0a7b076a0738073
private theorem box30328_7_gram305_checked : box30328_7_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram303_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram305_run (by decide +kernel)

def box30328_7_gram303 : Tree 12 := .split 7 0xb076605286506520605265206052 0 7 (134803401766387) box30328_7_gram304 box30328_7_gram305
private theorem box30328_7_gram303_checked : box30328_7_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram302_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram303_run box30328_7_gram303_left_eq box30328_7_gram303_right_eq box30328_7_gram304_checked box30328_7_gram305_checked

private def box30328_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram302_right.bind (run row30328Orientation.signs 25 0x60b8b076b085867580738052605282a0876082306520a8b782b6876580736052652086758765605232a06520a05260526520))).map Grid.toRows)
private def box30328_7_gram306_run0 : Option (Grid 12) := box30328_7_gram306_run0Rows.map Grid.ofRows
private theorem box30328_7_gram306_run0_eq : (box30328_7_gram302_right.bind (run row30328Orientation.signs 25 0x60b8b076b085867580738052605282a0876082306520a8b782b6876580736052652086758765605232a06520a05260526520)) = box30328_7_gram306_run0 := by decide +kernel

private theorem box30328_7_gram306_run : box30328_7_gram302_right.bind (run row30328Orientation.signs 25 0x60b8b076b085867580738052605282a0876082306520a8b782b6876580736052652086758765605232a06520a05260526520) = box30328_7_gram306_run0 :=
  box30328_7_gram306_run0_eq

def box30328_7_gram306 : Tree 12 := .close 25 0x60b8b076b085867580738052605282a0876082306520a8b782b6876580736052652086758765605232a06520a05260526520
private theorem box30328_7_gram306_checked : box30328_7_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram302_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram306_run (by decide +kernel)

def box30328_7_gram302 : Tree 12 := .split 6 0xb2a68073605265b787b5ba75 0 5 (181778218432959) box30328_7_gram303 box30328_7_gram306
private theorem box30328_7_gram302_checked : box30328_7_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram301_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram302_run box30328_7_gram302_left_eq box30328_7_gram302_right_eq box30328_7_gram303_checked box30328_7_gram306_checked

private def box30328_7_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram301_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_7_gram307_run0 : Option (Grid 12) := box30328_7_gram307_run0Rows.map Grid.ofRows
private theorem box30328_7_gram307_run0_eq : (box30328_7_gram301_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_7_gram307_run0 := by decide +kernel

private theorem box30328_7_gram307_run : box30328_7_gram301_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_7_gram307_run0 :=
  box30328_7_gram307_run0_eq

def box30328_7_gram307 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_7_gram307_checked : box30328_7_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram307_run (by decide +kernel)

def box30328_7_gram301 : Tree 12 := .split 0 0x0 5 7 (-73749588890059) box30328_7_gram302 box30328_7_gram307
private theorem box30328_7_gram301_checked : box30328_7_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram301_run box30328_7_gram301_left_eq box30328_7_gram301_right_eq box30328_7_gram302_checked box30328_7_gram307_checked

private def box30328_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram300_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230))).map Grid.toRows)
private def box30328_7_gram308_run0 : Option (Grid 12) := box30328_7_gram308_run0Rows.map Grid.ofRows
private theorem box30328_7_gram308_run0_eq : (box30328_7_gram300_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230)) = box30328_7_gram308_run0 := by decide +kernel

private theorem box30328_7_gram308_run : box30328_7_gram300_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230) = box30328_7_gram308_run0 :=
  box30328_7_gram308_run0_eq

def box30328_7_gram308 : Tree 12 := .close 9 0xa073a32032a7a37272a6a073a67232707230
private theorem box30328_7_gram308_checked : box30328_7_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram308_run (by decide +kernel)

def box30328_7_gram300 : Tree 12 := .split 1 0xa052 0 7 (158290810099673) box30328_7_gram301 box30328_7_gram308
private theorem box30328_7_gram300_checked : box30328_7_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram292_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram300_run box30328_7_gram300_left_eq box30328_7_gram300_right_eq box30328_7_gram301_checked box30328_7_gram308_checked

def box30328_7_gram292 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (158290810099673) box30328_7_gram293 box30328_7_gram300
theorem box30328_7_gram292_checked : box30328_7_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram292_run box30328_7_gram292_left_eq box30328_7_gram292_right_eq box30328_7_gram293_checked box30328_7_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
