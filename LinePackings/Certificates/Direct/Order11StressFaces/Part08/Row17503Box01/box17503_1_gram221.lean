module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram221_run : box17503_1_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram1_right

private def box17503_1_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram1_right 0 0 1 8 (94845968407414) false).map Grid.toRows)
private def box17503_1_gram221_left : Option (Grid 11) := box17503_1_gram221_leftRows.map Grid.ofRows
private theorem box17503_1_gram221_left_eq : splitChild? row17503Orientation.signs box17503_1_gram1_right 0 0 1 8 (94845968407414) false = box17503_1_gram221_left := by decide +kernel

private def box17503_1_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram1_right 0 0 1 8 (94845968407414) true).map Grid.toRows)
private def box17503_1_gram221_right : Option (Grid 11) := box17503_1_gram221_rightRows.map Grid.ofRows
private theorem box17503_1_gram221_right_eq : splitChild? row17503Orientation.signs box17503_1_gram1_right 0 0 1 8 (94845968407414) true = box17503_1_gram221_right := by decide +kernel

private def box17503_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram221_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a387a87187a1))).map Grid.toRows)
private def box17503_1_gram222_run0 : Option (Grid 11) := box17503_1_gram222_run0Rows.map Grid.ofRows
private theorem box17503_1_gram222_run0_eq : (box17503_1_gram221_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a387a87187a1)) = box17503_1_gram222_run0 := by decide +kernel

private def box17503_1_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram222_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871))).map Grid.toRows)
private def box17503_1_gram222_run8 : Option (Grid 11) := box17503_1_gram222_run8Rows.map Grid.ofRows
private theorem box17503_1_gram222_run8_eq : (box17503_1_gram222_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871)) = box17503_1_gram222_run8 := by decide +kernel

private theorem box17503_1_gram222_run : box17503_1_gram221_left.bind (run row17503Orientation.signs 16 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a387a87187a1) = box17503_1_gram222_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a387a87187a1 box17503_1_gram222_run0_eq (box17503_1_gram222_run8_eq)

def box17503_1_gram222 : Tree 11 := .close 16 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a387a87187a1
private theorem box17503_1_gram222_checked : box17503_1_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram221_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram222_run (by decide +kernel)

private theorem box17503_1_gram223_run : box17503_1_gram221_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram221_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram221_right

private def box17503_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram221_right 0 0 1 10 (39569293513950) false).map Grid.toRows)
private def box17503_1_gram223_left : Option (Grid 11) := box17503_1_gram223_leftRows.map Grid.ofRows
private theorem box17503_1_gram223_left_eq : splitChild? row17503Orientation.signs box17503_1_gram221_right 0 0 1 10 (39569293513950) false = box17503_1_gram223_left := by decide +kernel

private def box17503_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram221_right 0 0 1 10 (39569293513950) true).map Grid.toRows)
private def box17503_1_gram223_right : Option (Grid 11) := box17503_1_gram223_rightRows.map Grid.ofRows
private theorem box17503_1_gram223_right_eq : splitChild? row17503Orientation.signs box17503_1_gram221_right 0 0 1 10 (39569293513950) true = box17503_1_gram223_right := by decide +kernel

private def box17503_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram223_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram224_run0 : Option (Grid 11) := box17503_1_gram224_run0Rows.map Grid.ofRows
private theorem box17503_1_gram224_run0_eq : (box17503_1_gram223_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram224_run0 := by decide +kernel

private theorem box17503_1_gram224_run : box17503_1_gram223_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram224_run0 :=
  box17503_1_gram224_run0_eq

private def box17503_1_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram224_run0 0 0 8 10 (-39569293513950) false).map Grid.toRows)
private def box17503_1_gram224_left : Option (Grid 11) := box17503_1_gram224_leftRows.map Grid.ofRows
private theorem box17503_1_gram224_left_eq : splitChild? row17503Orientation.signs box17503_1_gram224_run0 0 0 8 10 (-39569293513950) false = box17503_1_gram224_left := by decide +kernel

private def box17503_1_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram224_run0 0 0 8 10 (-39569293513950) true).map Grid.toRows)
private def box17503_1_gram224_right : Option (Grid 11) := box17503_1_gram224_rightRows.map Grid.ofRows
private theorem box17503_1_gram224_right_eq : splitChild? row17503Orientation.signs box17503_1_gram224_run0 0 0 8 10 (-39569293513950) true = box17503_1_gram224_right := by decide +kernel

private theorem box17503_1_gram225_run : box17503_1_gram224_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram224_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram224_left

private def box17503_1_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram224_left 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram225_left : Option (Grid 11) := box17503_1_gram225_leftRows.map Grid.ofRows
private theorem box17503_1_gram225_left_eq : splitChild? row17503Orientation.signs box17503_1_gram224_left 0 0 1 8 (144961716234878) false = box17503_1_gram225_left := by decide +kernel

private def box17503_1_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram224_left 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram225_right : Option (Grid 11) := box17503_1_gram225_rightRows.map Grid.ofRows
private theorem box17503_1_gram225_right_eq : splitChild? row17503Orientation.signs box17503_1_gram224_left 0 0 1 8 (144961716234878) true = box17503_1_gram225_right := by decide +kernel

private def box17503_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram225_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram226_run0 : Option (Grid 11) := box17503_1_gram226_run0Rows.map Grid.ofRows
private theorem box17503_1_gram226_run0_eq : (box17503_1_gram225_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram226_run0 := by decide +kernel

private theorem box17503_1_gram226_run : box17503_1_gram225_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram226_run0 :=
  box17503_1_gram226_run0_eq

def box17503_1_gram226 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram226_checked : box17503_1_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram226_run (by decide +kernel)

private def box17503_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram225_right.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_1_gram227_run0 : Option (Grid 11) := box17503_1_gram227_run0Rows.map Grid.ofRows
private theorem box17503_1_gram227_run0_eq : (box17503_1_gram225_right.bind (run row17503Orientation.signs 1 0x9183)) = box17503_1_gram227_run0 := by decide +kernel

private theorem box17503_1_gram227_run : box17503_1_gram225_right.bind (run row17503Orientation.signs 1 0x9183) = box17503_1_gram227_run0 :=
  box17503_1_gram227_run0_eq

private def box17503_1_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram227_run0 0 0 1 10 (13651265089218) false).map Grid.toRows)
private def box17503_1_gram227_left : Option (Grid 11) := box17503_1_gram227_leftRows.map Grid.ofRows
private theorem box17503_1_gram227_left_eq : splitChild? row17503Orientation.signs box17503_1_gram227_run0 0 0 1 10 (13651265089218) false = box17503_1_gram227_left := by decide +kernel

private def box17503_1_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram227_run0 0 0 1 10 (13651265089218) true).map Grid.toRows)
private def box17503_1_gram227_right : Option (Grid 11) := box17503_1_gram227_rightRows.map Grid.ofRows
private theorem box17503_1_gram227_right_eq : splitChild? row17503Orientation.signs box17503_1_gram227_run0 0 0 1 10 (13651265089218) true = box17503_1_gram227_right := by decide +kernel

private def box17503_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram227_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram228_run0 : Option (Grid 11) := box17503_1_gram228_run0Rows.map Grid.ofRows
private theorem box17503_1_gram228_run0_eq : (box17503_1_gram227_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram228_run0 := by decide +kernel

private theorem box17503_1_gram228_run : box17503_1_gram227_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram228_run0 :=
  box17503_1_gram228_run0_eq

def box17503_1_gram228 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram228_checked : box17503_1_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram228_run (by decide +kernel)

private def box17503_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram227_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_1_gram229_run0 : Option (Grid 11) := box17503_1_gram229_run0Rows.map Grid.ofRows
private theorem box17503_1_gram229_run0_eq : (box17503_1_gram227_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_1_gram229_run0 := by decide +kernel

private theorem box17503_1_gram229_run : box17503_1_gram227_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_1_gram229_run0 :=
  box17503_1_gram229_run0_eq

private def box17503_1_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram229_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram229_left : Option (Grid 11) := box17503_1_gram229_leftRows.map Grid.ofRows
private theorem box17503_1_gram229_left_eq : splitChild? row17503Orientation.signs box17503_1_gram229_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram229_left := by decide +kernel

private def box17503_1_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram229_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram229_right : Option (Grid 11) := box17503_1_gram229_rightRows.map Grid.ofRows
private theorem box17503_1_gram229_right_eq : splitChild? row17503Orientation.signs box17503_1_gram229_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram229_right := by decide +kernel

private def box17503_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram229_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371a2518731843171a851a881a787a3a381))).map Grid.toRows)
private def box17503_1_gram230_run0 : Option (Grid 11) := box17503_1_gram230_run0Rows.map Grid.ofRows
private theorem box17503_1_gram230_run0_eq : (box17503_1_gram229_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371a2518731843171a851a881a787a3a381)) = box17503_1_gram230_run0 := by decide +kernel

private def box17503_1_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram230_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371))).map Grid.toRows)
private def box17503_1_gram230_run8 : Option (Grid 11) := box17503_1_gram230_run8Rows.map Grid.ofRows
private theorem box17503_1_gram230_run8_eq : (box17503_1_gram230_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371)) = box17503_1_gram230_run8 := by decide +kernel

private def box17503_1_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram230_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a0837083))).map Grid.toRows)
private def box17503_1_gram230_run16 : Option (Grid 11) := box17503_1_gram230_run16Rows.map Grid.ofRows
private theorem box17503_1_gram230_run16_eq : (box17503_1_gram230_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a1875187a087927672859184a974a0837083)) = box17503_1_gram230_run16 := by decide +kernel

private def box17503_1_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram230_run16.bind (run row17503Orientation.signs 4 0xa291a25121a0a187))).map Grid.toRows)
private def box17503_1_gram230_run24 : Option (Grid 11) := box17503_1_gram230_run24Rows.map Grid.ofRows
private theorem box17503_1_gram230_run24_eq : (box17503_1_gram230_run16.bind (run row17503Orientation.signs 4 0xa291a25121a0a187)) = box17503_1_gram230_run24 := by decide +kernel

private theorem box17503_1_gram230_run : box17503_1_gram229_left.bind (run row17503Orientation.signs 28 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371a2518731843171a851a881a787a3a381) = box17503_1_gram230_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371a2518731843171a851a881a787a3a381 box17503_1_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371 box17503_1_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a25121a0a1875187a087927672859184a974a0837083 box17503_1_gram230_run16_eq (box17503_1_gram230_run24_eq)))

def box17503_1_gram230 : Tree 11 := .close 28 0xa291a25121a0a1875187a087927672859184a974a083708375a184a174a182a197817481a871a371a2518731843171a851a881a787a3a381
private theorem box17503_1_gram230_checked : box17503_1_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram230_run (by decide +kernel)

private def box17503_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram229_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_1_gram231_run0 : Option (Grid 11) := box17503_1_gram231_run0Rows.map Grid.ofRows
private theorem box17503_1_gram231_run0_eq : (box17503_1_gram229_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_1_gram231_run0 := by decide +kernel

private theorem box17503_1_gram231_run : box17503_1_gram229_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_1_gram231_run0 :=
  box17503_1_gram231_run0_eq

def box17503_1_gram231 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_1_gram231_checked : box17503_1_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram231_run (by decide +kernel)

def box17503_1_gram229 : Tree 11 := .split 3 0x518353a8a381 8 10 (-65487321938682) box17503_1_gram230 box17503_1_gram231
private theorem box17503_1_gram229_checked : box17503_1_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram229_run box17503_1_gram229_left_eq box17503_1_gram229_right_eq box17503_1_gram230_checked box17503_1_gram231_checked

def box17503_1_gram227 : Tree 11 := .split 1 0x9183 1 10 (13651265089218) box17503_1_gram228 box17503_1_gram229
private theorem box17503_1_gram227_checked : box17503_1_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram227_run box17503_1_gram227_left_eq box17503_1_gram227_right_eq box17503_1_gram228_checked box17503_1_gram229_checked

def box17503_1_gram225 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram226 box17503_1_gram227
private theorem box17503_1_gram225_checked : box17503_1_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram224_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram225_run box17503_1_gram225_left_eq box17503_1_gram225_right_eq box17503_1_gram226_checked box17503_1_gram227_checked

private def box17503_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram224_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram232_run0 : Option (Grid 11) := box17503_1_gram232_run0Rows.map Grid.ofRows
private theorem box17503_1_gram232_run0_eq : (box17503_1_gram224_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram232_run0 := by decide +kernel

private theorem box17503_1_gram232_run : box17503_1_gram224_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram232_run0 :=
  box17503_1_gram232_run0_eq

def box17503_1_gram232 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram232_checked : box17503_1_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram224_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram232_run (by decide +kernel)

def box17503_1_gram224 : Tree 11 := .split 1 0xa371 8 10 (-39569293513950) box17503_1_gram225 box17503_1_gram232
private theorem box17503_1_gram224_checked : box17503_1_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram223_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram224_run box17503_1_gram224_left_eq box17503_1_gram224_right_eq box17503_1_gram225_checked box17503_1_gram232_checked

private theorem box17503_1_gram233_run : box17503_1_gram223_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram223_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram223_right

private def box17503_1_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram223_right 0 0 8 10 (-39569293513950) false).map Grid.toRows)
private def box17503_1_gram233_left : Option (Grid 11) := box17503_1_gram233_leftRows.map Grid.ofRows
private theorem box17503_1_gram233_left_eq : splitChild? row17503Orientation.signs box17503_1_gram223_right 0 0 8 10 (-39569293513950) false = box17503_1_gram233_left := by decide +kernel

private def box17503_1_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram223_right 0 0 8 10 (-39569293513950) true).map Grid.toRows)
private def box17503_1_gram233_right : Option (Grid 11) := box17503_1_gram233_rightRows.map Grid.ofRows
private theorem box17503_1_gram233_right_eq : splitChild? row17503Orientation.signs box17503_1_gram223_right 0 0 8 10 (-39569293513950) true = box17503_1_gram233_right := by decide +kernel

private theorem box17503_1_gram234_run : box17503_1_gram233_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram233_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram233_left

private def box17503_1_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram233_left 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram234_left : Option (Grid 11) := box17503_1_gram234_leftRows.map Grid.ofRows
private theorem box17503_1_gram234_left_eq : splitChild? row17503Orientation.signs box17503_1_gram233_left 0 0 1 8 (144961716234878) false = box17503_1_gram234_left := by decide +kernel

private def box17503_1_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram233_left 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram234_right : Option (Grid 11) := box17503_1_gram234_rightRows.map Grid.ofRows
private theorem box17503_1_gram234_right_eq : splitChild? row17503Orientation.signs box17503_1_gram233_left 0 0 1 8 (144961716234878) true = box17503_1_gram234_right := by decide +kernel

private def box17503_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram234_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram235_run0 : Option (Grid 11) := box17503_1_gram235_run0Rows.map Grid.ofRows
private theorem box17503_1_gram235_run0_eq : (box17503_1_gram234_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram235_run0 := by decide +kernel

private theorem box17503_1_gram235_run : box17503_1_gram234_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram235_run0 :=
  box17503_1_gram235_run0_eq

private def box17503_1_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram235_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram235_left : Option (Grid 11) := box17503_1_gram235_leftRows.map Grid.ofRows
private theorem box17503_1_gram235_left_eq : splitChild? row17503Orientation.signs box17503_1_gram235_run0 0 0 1 10 (65487321938682) false = box17503_1_gram235_left := by decide +kernel

private def box17503_1_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram235_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram235_right : Option (Grid 11) := box17503_1_gram235_rightRows.map Grid.ofRows
private theorem box17503_1_gram235_right_eq : splitChild? row17503Orientation.signs box17503_1_gram235_run0 0 0 1 10 (65487321938682) true = box17503_1_gram235_right := by decide +kernel

private def box17503_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram235_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram236_run0 : Option (Grid 11) := box17503_1_gram236_run0Rows.map Grid.ofRows
private theorem box17503_1_gram236_run0_eq : (box17503_1_gram235_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram236_run0 := by decide +kernel

private theorem box17503_1_gram236_run : box17503_1_gram235_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram236_run0 :=
  box17503_1_gram236_run0_eq

def box17503_1_gram236 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram236_checked : box17503_1_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram236_run (by decide +kernel)

private def box17503_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram235_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_1_gram237_run0 : Option (Grid 11) := box17503_1_gram237_run0Rows.map Grid.ofRows
private theorem box17503_1_gram237_run0_eq : (box17503_1_gram235_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_1_gram237_run0 := by decide +kernel

private theorem box17503_1_gram237_run : box17503_1_gram235_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_1_gram237_run0 :=
  box17503_1_gram237_run0_eq

private def box17503_1_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram237_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram237_left : Option (Grid 11) := box17503_1_gram237_leftRows.map Grid.ofRows
private theorem box17503_1_gram237_left_eq : splitChild? row17503Orientation.signs box17503_1_gram237_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram237_left := by decide +kernel

private def box17503_1_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram237_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram237_right : Option (Grid 11) := box17503_1_gram237_rightRows.map Grid.ofRows
private theorem box17503_1_gram237_right_eq : splitChild? row17503Orientation.signs box17503_1_gram237_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram237_right := by decide +kernel

private def box17503_1_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram237_left.bind (run row17503Orientation.signs 8 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381))).map Grid.toRows)
private def box17503_1_gram238_run0 : Option (Grid 11) := box17503_1_gram238_run0Rows.map Grid.ofRows
private theorem box17503_1_gram238_run0_eq : (box17503_1_gram237_left.bind (run row17503Orientation.signs 8 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381)) = box17503_1_gram238_run0 := by decide +kernel

private def box17503_1_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram238_run0.bind (run row17503Orientation.signs 8 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1))).map Grid.toRows)
private def box17503_1_gram238_run8 : Option (Grid 11) := box17503_1_gram238_run8Rows.map Grid.ofRows
private theorem box17503_1_gram238_run8_eq : (box17503_1_gram238_run0.bind (run row17503Orientation.signs 8 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1)) = box17503_1_gram238_run8 := by decide +kernel

private def box17503_1_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram238_run8.bind (run row17503Orientation.signs 5 0x817387a187a575a175a2))).map Grid.toRows)
private def box17503_1_gram238_run16 : Option (Grid 11) := box17503_1_gram238_run16Rows.map Grid.ofRows
private theorem box17503_1_gram238_run16_eq : (box17503_1_gram238_run8.bind (run row17503Orientation.signs 5 0x817387a187a575a175a2)) = box17503_1_gram238_run16 := by decide +kernel

private theorem box17503_1_gram238_run : box17503_1_gram237_left.bind (run row17503Orientation.signs 21 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381) = box17503_1_gram238_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381 box17503_1_gram238_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1 box17503_1_gram238_run8_eq (box17503_1_gram238_run16_eq))

def box17503_1_gram238 : Tree 11 := .close 21 0x817387a187a575a175a272a1a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381
private theorem box17503_1_gram238_checked : box17503_1_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram237_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram238_run (by decide +kernel)

private def box17503_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram237_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram239_run0 : Option (Grid 11) := box17503_1_gram239_run0Rows.map Grid.ofRows
private theorem box17503_1_gram239_run0_eq : (box17503_1_gram237_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram239_run0 := by decide +kernel

private theorem box17503_1_gram239_run : box17503_1_gram237_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram239_run0 :=
  box17503_1_gram239_run0_eq

def box17503_1_gram239 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram239_checked : box17503_1_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram237_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram239_run (by decide +kernel)

def box17503_1_gram237 : Tree 11 := .split 2 0xa371a041 8 10 (-65487321938682) box17503_1_gram238 box17503_1_gram239
private theorem box17503_1_gram237_checked : box17503_1_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram235_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram237_run box17503_1_gram237_left_eq box17503_1_gram237_right_eq box17503_1_gram238_checked box17503_1_gram239_checked

def box17503_1_gram235 : Tree 11 := .split 1 0x8031 1 10 (65487321938682) box17503_1_gram236 box17503_1_gram237
private theorem box17503_1_gram235_checked : box17503_1_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram235_run box17503_1_gram235_left_eq box17503_1_gram235_right_eq box17503_1_gram236_checked box17503_1_gram237_checked

private def box17503_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram234_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_1_gram240_run0 : Option (Grid 11) := box17503_1_gram240_run0Rows.map Grid.ofRows
private theorem box17503_1_gram240_run0_eq : (box17503_1_gram234_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram240_run0 := by decide +kernel

private theorem box17503_1_gram240_run : box17503_1_gram234_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram240_run0 :=
  box17503_1_gram240_run0_eq

private def box17503_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram240_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram240_left : Option (Grid 11) := box17503_1_gram240_leftRows.map Grid.ofRows
private theorem box17503_1_gram240_left_eq : splitChild? row17503Orientation.signs box17503_1_gram240_run0 0 0 1 10 (65487321938682) false = box17503_1_gram240_left := by decide +kernel

private def box17503_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram240_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram240_right : Option (Grid 11) := box17503_1_gram240_rightRows.map Grid.ofRows
private theorem box17503_1_gram240_right_eq : splitChild? row17503Orientation.signs box17503_1_gram240_run0 0 0 1 10 (65487321938682) true = box17503_1_gram240_right := by decide +kernel

private def box17503_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram240_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram241_run0 : Option (Grid 11) := box17503_1_gram241_run0Rows.map Grid.ofRows
private theorem box17503_1_gram241_run0_eq : (box17503_1_gram240_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram241_run0 := by decide +kernel

private theorem box17503_1_gram241_run : box17503_1_gram240_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram241_run0 :=
  box17503_1_gram241_run0_eq

private def box17503_1_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram241_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram241_left : Option (Grid 11) := box17503_1_gram241_leftRows.map Grid.ofRows
private theorem box17503_1_gram241_left_eq : splitChild? row17503Orientation.signs box17503_1_gram241_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram241_left := by decide +kernel

private def box17503_1_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram241_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram241_right : Option (Grid 11) := box17503_1_gram241_rightRows.map Grid.ofRows
private theorem box17503_1_gram241_right_eq : splitChild? row17503Orientation.signs box17503_1_gram241_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram241_right := by decide +kernel

private def box17503_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram241_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_1_gram242_run0 : Option (Grid 11) := box17503_1_gram242_run0Rows.map Grid.ofRows
private theorem box17503_1_gram242_run0_eq : (box17503_1_gram241_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_1_gram242_run0 := by decide +kernel

private theorem box17503_1_gram242_run : box17503_1_gram241_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_1_gram242_run0 :=
  box17503_1_gram242_run0_eq

private def box17503_1_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram242_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram242_left : Option (Grid 11) := box17503_1_gram242_leftRows.map Grid.ofRows
private theorem box17503_1_gram242_left_eq : splitChild? row17503Orientation.signs box17503_1_gram242_run0 0 0 1 8 (170019590148610) false = box17503_1_gram242_left := by decide +kernel

private def box17503_1_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram242_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram242_right : Option (Grid 11) := box17503_1_gram242_rightRows.map Grid.ofRows
private theorem box17503_1_gram242_right_eq : splitChild? row17503Orientation.signs box17503_1_gram242_run0 0 0 1 8 (170019590148610) true = box17503_1_gram242_right := by decide +kernel

private def box17503_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram242_left.bind (run row17503Orientation.signs 8 0x21a992769184a97484a174a172a197817481a871a251873171a851a881a787a391835183a381))).map Grid.toRows)
private def box17503_1_gram243_run0 : Option (Grid 11) := box17503_1_gram243_run0Rows.map Grid.ofRows
private theorem box17503_1_gram243_run0_eq : (box17503_1_gram242_left.bind (run row17503Orientation.signs 8 0x21a992769184a97484a174a172a197817481a871a251873171a851a881a787a391835183a381)) = box17503_1_gram243_run0 := by decide +kernel

private def box17503_1_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram243_run0.bind (run row17503Orientation.signs 8 0x21a992769184a97484a174a172a197817481a871a251))).map Grid.toRows)
private def box17503_1_gram243_run8 : Option (Grid 11) := box17503_1_gram243_run8Rows.map Grid.ofRows
private theorem box17503_1_gram243_run8_eq : (box17503_1_gram243_run0.bind (run row17503Orientation.signs 8 0x21a992769184a97484a174a172a197817481a871a251)) = box17503_1_gram243_run8 := by decide +kernel

private def box17503_1_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram243_run8.bind (run row17503Orientation.signs 3 0x21a992769184))).map Grid.toRows)
private def box17503_1_gram243_run16 : Option (Grid 11) := box17503_1_gram243_run16Rows.map Grid.ofRows
private theorem box17503_1_gram243_run16_eq : (box17503_1_gram243_run8.bind (run row17503Orientation.signs 3 0x21a992769184)) = box17503_1_gram243_run16 := by decide +kernel

private theorem box17503_1_gram243_run : box17503_1_gram242_left.bind (run row17503Orientation.signs 19 0x21a992769184a97484a174a172a197817481a871a251873171a851a881a787a391835183a381) = box17503_1_gram243_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a992769184a97484a174a172a197817481a871a251873171a851a881a787a391835183a381 box17503_1_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a992769184a97484a174a172a197817481a871a251 box17503_1_gram243_run8_eq (box17503_1_gram243_run16_eq))

def box17503_1_gram243 : Tree 11 := .close 19 0x21a992769184a97484a174a172a197817481a871a251873171a851a881a787a391835183a381
private theorem box17503_1_gram243_checked : box17503_1_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram242_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram243_run (by decide +kernel)

private def box17503_1_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram242_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a0879183708387a1938175a887a39183a38184318031))).map Grid.toRows)
private def box17503_1_gram244_run0 : Option (Grid 11) := box17503_1_gram244_run0Rows.map Grid.ofRows
private theorem box17503_1_gram244_run0_eq : (box17503_1_gram242_right.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a0879183708387a1938175a887a39183a38184318031)) = box17503_1_gram244_run0 := by decide +kernel

private def box17503_1_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram244_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a08791837083))).map Grid.toRows)
private def box17503_1_gram244_run8 : Option (Grid 11) := box17503_1_gram244_run8Rows.map Grid.ofRows
private theorem box17503_1_gram244_run8_eq : (box17503_1_gram244_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a08791837083)) = box17503_1_gram244_run8 := by decide +kernel

private def box17503_1_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram244_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251))).map Grid.toRows)
private def box17503_1_gram244_run16 : Option (Grid 11) := box17503_1_gram244_run16Rows.map Grid.ofRows
private theorem box17503_1_gram244_run16_eq : (box17503_1_gram244_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251)) = box17503_1_gram244_run16 := by decide +kernel

private def box17503_1_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram244_run16.bind (run row17503Orientation.signs 7 0x9276976297a192a1a251725121a0))).map Grid.toRows)
private def box17503_1_gram244_run24 : Option (Grid 11) := box17503_1_gram244_run24Rows.map Grid.ofRows
private theorem box17503_1_gram244_run24_eq : (box17503_1_gram244_run16.bind (run row17503Orientation.signs 7 0x9276976297a192a1a251725121a0)) = box17503_1_gram244_run24 := by decide +kernel

private theorem box17503_1_gram244_run : box17503_1_gram242_right.bind (run row17503Orientation.signs 31 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a0879183708387a1938175a887a39183a38184318031) = box17503_1_gram244_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a0879183708387a1938175a887a39183a38184318031 box17503_1_gram244_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a08791837083 box17503_1_gram244_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251 box17503_1_gram244_run16_eq (box17503_1_gram244_run24_eq)))

def box17503_1_gram244 : Tree 11 := .close 31 0x9276976297a192a1a251725121a051879276a97475a174a197817481a251725175a871a851a85187a0879183708387a1938175a887a39183a38184318031
private theorem box17503_1_gram244_checked : box17503_1_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram242_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram244_run (by decide +kernel)

def box17503_1_gram242 : Tree 11 := .split 2 0x53a8a381 1 8 (170019590148610) box17503_1_gram243 box17503_1_gram244
private theorem box17503_1_gram242_checked : box17503_1_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram241_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram242_run box17503_1_gram242_left_eq box17503_1_gram242_right_eq box17503_1_gram243_checked box17503_1_gram244_checked

private def box17503_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram241_right.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a787a575a1518375a853a887a3a083a381))).map Grid.toRows)
private def box17503_1_gram245_run0 : Option (Grid 11) := box17503_1_gram245_run0Rows.map Grid.ofRows
private theorem box17503_1_gram245_run0_eq : (box17503_1_gram241_right.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a787a575a1518375a853a887a3a083a381)) = box17503_1_gram245_run0 := by decide +kernel

private def box17503_1_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run0.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a7))).map Grid.toRows)
private def box17503_1_gram245_run8 : Option (Grid 11) := box17503_1_gram245_run8Rows.map Grid.ofRows
private theorem box17503_1_gram245_run8_eq : (box17503_1_gram245_run0.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a7)) = box17503_1_gram245_run8 := by decide +kernel

private def box17503_1_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run8.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481))).map Grid.toRows)
private def box17503_1_gram245_run16 : Option (Grid 11) := box17503_1_gram245_run16Rows.map Grid.ofRows
private theorem box17503_1_gram245_run16_eq : (box17503_1_gram245_run8.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481)) = box17503_1_gram245_run16 := by decide +kernel

private def box17503_1_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run16.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187))).map Grid.toRows)
private def box17503_1_gram245_run24 : Option (Grid 11) := box17503_1_gram245_run24Rows.map Grid.ofRows
private theorem box17503_1_gram245_run24_eq : (box17503_1_gram245_run16.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187)) = box17503_1_gram245_run24 := by decide +kernel

private def box17503_1_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run24.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a8))).map Grid.toRows)
private def box17503_1_gram245_run32 : Option (Grid 11) := box17503_1_gram245_run32Rows.map Grid.ofRows
private theorem box17503_1_gram245_run32_eq : (box17503_1_gram245_run24.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a8)) = box17503_1_gram245_run32 := by decide +kernel

private def box17503_1_gram245_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run32.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a0813271))).map Grid.toRows)
private def box17503_1_gram245_run40 : Option (Grid 11) := box17503_1_gram245_run40Rows.map Grid.ofRows
private theorem box17503_1_gram245_run40_eq : (box17503_1_gram245_run32.bind (run row17503Orientation.signs 8 0x6054654365826372607254a150a140a14381a0813271)) = box17503_1_gram245_run40 := by decide +kernel

private def box17503_1_gram245_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram245_run40.bind (run row17503Orientation.signs 3 0x605465436582))).map Grid.toRows)
private def box17503_1_gram245_run48 : Option (Grid 11) := box17503_1_gram245_run48Rows.map Grid.ofRows
private theorem box17503_1_gram245_run48_eq : (box17503_1_gram245_run40.bind (run row17503Orientation.signs 3 0x605465436582)) = box17503_1_gram245_run48 := by decide +kernel

private theorem box17503_1_gram245_run : box17503_1_gram241_right.bind (run row17503Orientation.signs 51 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a787a575a1518375a853a887a3a083a381) = box17503_1_gram245_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a787a575a1518375a853a887a3a083a381 box17503_1_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a7 box17503_1_gram245_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481 box17503_1_gram245_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187 box17503_1_gram245_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a8 box17503_1_gram245_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x6054654365826372607254a150a140a14381a0813271 box17503_1_gram245_run40_eq (box17503_1_gram245_run48_eq))))))

def box17503_1_gram245 : Tree 11 := .close 51 0x6054654365826372607254a150a140a14381a08132717251803182a021a08670a25075a853a871a851a850a884a781a7a387a1875187a08770838073607387a175a174a17481a87187318431703171a851a870a881a787a575a1518375a853a887a3a083a381
private theorem box17503_1_gram245_checked : box17503_1_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram241_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram245_run (by decide +kernel)

def box17503_1_gram241 : Tree 11 := .split 1 0xa041 8 10 (-65487321938682) box17503_1_gram242 box17503_1_gram245
private theorem box17503_1_gram241_checked : box17503_1_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram240_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram241_run box17503_1_gram241_left_eq box17503_1_gram241_right_eq box17503_1_gram242_checked box17503_1_gram245_checked

private def box17503_1_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram240_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram246_run0 : Option (Grid 11) := box17503_1_gram246_run0Rows.map Grid.ofRows
private theorem box17503_1_gram246_run0_eq : (box17503_1_gram240_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram246_run0 := by decide +kernel

private theorem box17503_1_gram246_run : box17503_1_gram240_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram246_run0 :=
  box17503_1_gram246_run0_eq

private def box17503_1_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram246_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram246_left : Option (Grid 11) := box17503_1_gram246_leftRows.map Grid.ofRows
private theorem box17503_1_gram246_left_eq : splitChild? row17503Orientation.signs box17503_1_gram246_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram246_left := by decide +kernel

private def box17503_1_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram246_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram246_right : Option (Grid 11) := box17503_1_gram246_rightRows.map Grid.ofRows
private theorem box17503_1_gram246_right_eq : splitChild? row17503Orientation.signs box17503_1_gram246_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram246_right := by decide +kernel

private theorem box17503_1_gram247_run : box17503_1_gram246_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram246_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram246_left

private def box17503_1_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram246_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram247_left : Option (Grid 11) := box17503_1_gram247_leftRows.map Grid.ofRows
private theorem box17503_1_gram247_left_eq : splitChild? row17503Orientation.signs box17503_1_gram246_left 0 0 1 8 (170019590148610) false = box17503_1_gram247_left := by decide +kernel

private def box17503_1_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram246_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram247_right : Option (Grid 11) := box17503_1_gram247_rightRows.map Grid.ofRows
private theorem box17503_1_gram247_right_eq : splitChild? row17503Orientation.signs box17503_1_gram246_left 0 0 1 8 (170019590148610) true = box17503_1_gram247_right := by decide +kernel

private def box17503_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram247_left.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a887a3a08384a1a38143818031))).map Grid.toRows)
private def box17503_1_gram248_run0 : Option (Grid 11) := box17503_1_gram248_run0Rows.map Grid.ofRows
private theorem box17503_1_gram248_run0_eq : (box17503_1_gram247_left.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a887a3a08384a1a38143818031)) = box17503_1_gram248_run0 := by decide +kernel

private def box17503_1_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram248_run0.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081))).map Grid.toRows)
private def box17503_1_gram248_run8 : Option (Grid 11) := box17503_1_gram248_run8Rows.map Grid.ofRows
private theorem box17503_1_gram248_run8_eq : (box17503_1_gram248_run0.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081)) = box17503_1_gram248_run8 := by decide +kernel

private def box17503_1_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram248_run8.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a8))).map Grid.toRows)
private def box17503_1_gram248_run16 : Option (Grid 11) := box17503_1_gram248_run16Rows.map Grid.ofRows
private theorem box17503_1_gram248_run16_eq : (box17503_1_gram248_run8.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a8)) = box17503_1_gram248_run16 := by decide +kernel

private def box17503_1_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram248_run16.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a1))).map Grid.toRows)
private def box17503_1_gram248_run24 : Option (Grid 11) := box17503_1_gram248_run24Rows.map Grid.ofRows
private theorem box17503_1_gram248_run24_eq : (box17503_1_gram248_run16.bind (run row17503Orientation.signs 8 0x512021a95187508792769184a97475a1)) = box17503_1_gram248_run24 := by decide +kernel

private theorem box17503_1_gram248_run : box17503_1_gram247_left.bind (run row17503Orientation.signs 32 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a887a3a08384a1a38143818031) = box17503_1_gram248_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a887a3a08384a1a38143818031 box17503_1_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081 box17503_1_gram248_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a8 box17503_1_gram248_run16_eq (box17503_1_gram248_run24_eq)))

def box17503_1_gram248 : Tree 11 := .close 32 0x512021a95187508792769184a97475a174a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a887a3a08384a1a38143818031
private theorem box17503_1_gram248_checked : box17503_1_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram248_run (by decide +kernel)

private def box17503_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram247_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_1_gram249_run0 : Option (Grid 11) := box17503_1_gram249_run0Rows.map Grid.ofRows
private theorem box17503_1_gram249_run0_eq : (box17503_1_gram247_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_1_gram249_run0 := by decide +kernel

private theorem box17503_1_gram249_run : box17503_1_gram247_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_1_gram249_run0 :=
  box17503_1_gram249_run0_eq

private def box17503_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram249_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram249_left : Option (Grid 11) := box17503_1_gram249_leftRows.map Grid.ofRows
private theorem box17503_1_gram249_left_eq : splitChild? row17503Orientation.signs box17503_1_gram249_run0 0 0 1 10 (78446336151048) false = box17503_1_gram249_left := by decide +kernel

private def box17503_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram249_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram249_right : Option (Grid 11) := box17503_1_gram249_rightRows.map Grid.ofRows
private theorem box17503_1_gram249_right_eq : splitChild? row17503Orientation.signs box17503_1_gram249_run0 0 0 1 10 (78446336151048) true = box17503_1_gram249_right := by decide +kernel

private def box17503_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram249_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087518387a1a08175a853a887a3a083a381))).map Grid.toRows)
private def box17503_1_gram250_run0 : Option (Grid 11) := box17503_1_gram250_run0Rows.map Grid.ofRows
private theorem box17503_1_gram250_run0_eq : (box17503_1_gram249_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087518387a1a08175a853a887a3a083a381)) = box17503_1_gram250_run0 := by decide +kernel

private def box17503_1_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram250_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087))).map Grid.toRows)
private def box17503_1_gram250_run8 : Option (Grid 11) := box17503_1_gram250_run8Rows.map Grid.ofRows
private theorem box17503_1_gram250_run8_eq : (box17503_1_gram250_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087)) = box17503_1_gram250_run8 := by decide +kernel

private def box17503_1_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram250_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187))).map Grid.toRows)
private def box17503_1_gram250_run16 : Option (Grid 11) := box17503_1_gram250_run16Rows.map Grid.ofRows
private theorem box17503_1_gram250_run16_eq : (box17503_1_gram250_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187)) = box17503_1_gram250_run16 := by decide +kernel

private theorem box17503_1_gram250_run : box17503_1_gram249_left.bind (run row17503Orientation.signs 24 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087518387a1a08175a853a887a3a083a381) = box17503_1_gram250_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087518387a1a08175a853a887a3a083a381 box17503_1_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087 box17503_1_gram250_run8_eq (box17503_1_gram250_run16_eq))

def box17503_1_gram250 : Tree 11 := .close 24 0xa21021a99276a974a251725121a0518797a475a174a17481a25151a85187a087518387a1a08175a853a887a3a083a381
private theorem box17503_1_gram250_checked : box17503_1_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram250_run (by decide +kernel)

private def box17503_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram249_right.bind (run row17503Orientation.signs 8 0x75a154a175a851a851a487a3a083a381a371))).map Grid.toRows)
private def box17503_1_gram251_run0 : Option (Grid 11) := box17503_1_gram251_run0Rows.map Grid.ofRows
private theorem box17503_1_gram251_run0_eq : (box17503_1_gram249_right.bind (run row17503Orientation.signs 8 0x75a154a175a851a851a487a3a083a381a371)) = box17503_1_gram251_run0 := by decide +kernel

private def box17503_1_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram251_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_1_gram251_run8 : Option (Grid 11) := box17503_1_gram251_run8Rows.map Grid.ofRows
private theorem box17503_1_gram251_run8_eq : (box17503_1_gram251_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_1_gram251_run8 := by decide +kernel

private theorem box17503_1_gram251_run : box17503_1_gram249_right.bind (run row17503Orientation.signs 9 0x75a154a175a851a851a487a3a083a381a371) = box17503_1_gram251_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a154a175a851a851a487a3a083a381a371 box17503_1_gram251_run0_eq (box17503_1_gram251_run8_eq)

private def box17503_1_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram251_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram251_left : Option (Grid 11) := box17503_1_gram251_leftRows.map Grid.ofRows
private theorem box17503_1_gram251_left_eq : splitChild? row17503Orientation.signs box17503_1_gram251_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram251_left := by decide +kernel

private def box17503_1_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram251_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram251_right : Option (Grid 11) := box17503_1_gram251_rightRows.map Grid.ofRows
private theorem box17503_1_gram251_right_eq : splitChild? row17503Orientation.signs box17503_1_gram251_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram251_right := by decide +kernel

private def box17503_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram251_left.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381a0817451a25151a89184a08384a1a381))).map Grid.toRows)
private def box17503_1_gram252_run0 : Option (Grid 11) := box17503_1_gram252_run0Rows.map Grid.ofRows
private theorem box17503_1_gram252_run0_eq : (box17503_1_gram251_left.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381a0817451a25151a89184a08384a1a381)) = box17503_1_gram252_run0 := by decide +kernel

private def box17503_1_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram252_run0.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381))).map Grid.toRows)
private def box17503_1_gram252_run8 : Option (Grid 11) := box17503_1_gram252_run8Rows.map Grid.ofRows
private theorem box17503_1_gram252_run8_eq : (box17503_1_gram252_run0.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381)) = box17503_1_gram252_run8 := by decide +kernel

private def box17503_1_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram252_run8.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371))).map Grid.toRows)
private def box17503_1_gram252_run16 : Option (Grid 11) := box17503_1_gram252_run16Rows.map Grid.ofRows
private theorem box17503_1_gram252_run16_eq : (box17503_1_gram252_run8.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371)) = box17503_1_gram252_run16 := by decide +kernel

private def box17503_1_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram252_run16.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a84296))).map Grid.toRows)
private def box17503_1_gram252_run24 : Option (Grid 11) := box17503_1_gram252_run24Rows.map Grid.ofRows
private theorem box17503_1_gram252_run24_eq : (box17503_1_gram252_run16.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a84296)) = box17503_1_gram252_run24 := by decide +kernel

private def box17503_1_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram252_run24.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a251))).map Grid.toRows)
private def box17503_1_gram252_run32 : Option (Grid 11) := box17503_1_gram252_run32Rows.map Grid.ofRows
private theorem box17503_1_gram252_run32_eq : (box17503_1_gram252_run24.bind (run row17503Orientation.signs 8 0xa19291729762a942a93292a142a1a251)) = box17503_1_gram252_run32 := by decide +kernel

private theorem box17503_1_gram252_run : box17503_1_gram251_left.bind (run row17503Orientation.signs 40 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381a0817451a25151a89184a08384a1a381) = box17503_1_gram252_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381a0817451a25151a89184a08384a1a381 box17503_1_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381 box17503_1_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371 box17503_1_gram252_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a84296 box17503_1_gram252_run24_eq (box17503_1_gram252_run32_eq))))

def box17503_1_gram252 : Tree 11 := .close 40 0xa19291729762a942a93292a142a1a2517251425121305120321021a950a842969276a28597a4a9749183a08374a1a371725182a097a471a4938475a174a14381a0817451a25151a89184a08384a1a381
private theorem box17503_1_gram252_checked : box17503_1_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram252_run (by decide +kernel)

private def box17503_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram251_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a17451a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram253_run0 : Option (Grid 11) := box17503_1_gram253_run0Rows.map Grid.ofRows
private theorem box17503_1_gram253_run0_eq : (box17503_1_gram251_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a17451a25151a8918487a384a1a381a081)) = box17503_1_gram253_run0 := by decide +kernel

private def box17503_1_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram253_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a1))).map Grid.toRows)
private def box17503_1_gram253_run8 : Option (Grid 11) := box17503_1_gram253_run8Rows.map Grid.ofRows
private theorem box17503_1_gram253_run8_eq : (box17503_1_gram253_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a251725121a05187a08797a487a175a174a1)) = box17503_1_gram253_run8 := by decide +kernel

private def box17503_1_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram253_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a974a251))).map Grid.toRows)
private def box17503_1_gram253_run16 : Option (Grid 11) := box17503_1_gram253_run16Rows.map Grid.ofRows
private theorem box17503_1_gram253_run16_eq : (box17503_1_gram253_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a974a251)) = box17503_1_gram253_run16 := by decide +kernel

private theorem box17503_1_gram253_run : box17503_1_gram251_right.bind (run row17503Orientation.signs 21 0xa21021a99276a974a251725121a05187a08797a487a175a174a17451a25151a8918487a384a1a381a081) = box17503_1_gram253_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a974a251725121a05187a08797a487a175a174a17451a25151a8918487a384a1a381a081 box17503_1_gram253_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a974a251725121a05187a08797a487a175a174a1 box17503_1_gram253_run8_eq (box17503_1_gram253_run16_eq))

def box17503_1_gram253 : Tree 11 := .close 21 0xa21021a99276a974a251725121a05187a08797a487a175a174a17451a25151a8918487a384a1a381a081
private theorem box17503_1_gram253_checked : box17503_1_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram251_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram253_run (by decide +kernel)

def box17503_1_gram251 : Tree 11 := .split 9 0x75a154a175a851a851a487a3a083a381a371 8 10 (-78446336151048) box17503_1_gram252 box17503_1_gram253
private theorem box17503_1_gram251_checked : box17503_1_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram249_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram251_run box17503_1_gram251_left_eq box17503_1_gram251_right_eq box17503_1_gram252_checked box17503_1_gram253_checked

def box17503_1_gram249 : Tree 11 := .split 2 0x84318031 1 10 (78446336151048) box17503_1_gram250 box17503_1_gram251
private theorem box17503_1_gram249_checked : box17503_1_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram247_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram249_run box17503_1_gram249_left_eq box17503_1_gram249_right_eq box17503_1_gram250_checked box17503_1_gram251_checked

def box17503_1_gram247 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram248 box17503_1_gram249
private theorem box17503_1_gram247_checked : box17503_1_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram246_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram247_run box17503_1_gram247_left_eq box17503_1_gram247_right_eq box17503_1_gram248_checked box17503_1_gram249_checked

private def box17503_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram246_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_1_gram254_run0 : Option (Grid 11) := box17503_1_gram254_run0Rows.map Grid.ofRows
private theorem box17503_1_gram254_run0_eq : (box17503_1_gram246_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_1_gram254_run0 := by decide +kernel

private theorem box17503_1_gram254_run : box17503_1_gram246_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_1_gram254_run0 :=
  box17503_1_gram254_run0_eq

private def box17503_1_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram254_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram254_left : Option (Grid 11) := box17503_1_gram254_leftRows.map Grid.ofRows
private theorem box17503_1_gram254_left_eq : splitChild? row17503Orientation.signs box17503_1_gram254_run0 0 0 1 8 (170019590148610) false = box17503_1_gram254_left := by decide +kernel

private def box17503_1_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram254_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram254_right : Option (Grid 11) := box17503_1_gram254_rightRows.map Grid.ofRows
private theorem box17503_1_gram254_right_eq : splitChild? row17503Orientation.signs box17503_1_gram254_run0 0 0 1 8 (170019590148610) true = box17503_1_gram254_right := by decide +kernel

private def box17503_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram254_left.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a251873171a851a8918487a39183518384a1a381))).map Grid.toRows)
private def box17503_1_gram255_run0 : Option (Grid 11) := box17503_1_gram255_run0Rows.map Grid.ofRows
private theorem box17503_1_gram255_run0_eq : (box17503_1_gram254_left.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a251873171a851a8918487a39183518384a1a381)) = box17503_1_gram255_run0 := by decide +kernel

private def box17503_1_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram255_run0.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a2518731))).map Grid.toRows)
private def box17503_1_gram255_run8 : Option (Grid 11) := box17503_1_gram255_run8Rows.map Grid.ofRows
private theorem box17503_1_gram255_run8_eq : (box17503_1_gram255_run0.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a2518731)) = box17503_1_gram255_run8 := by decide +kernel

private def box17503_1_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram255_run8.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a9747083))).map Grid.toRows)
private def box17503_1_gram255_run16 : Option (Grid 11) := box17503_1_gram255_run16Rows.map Grid.ofRows
private theorem box17503_1_gram255_run16_eq : (box17503_1_gram255_run8.bind (run row17503Orientation.signs 8 0xa21021a991a8a08792767285a9747083)) = box17503_1_gram255_run16 := by decide +kernel

private theorem box17503_1_gram255_run : box17503_1_gram254_left.bind (run row17503Orientation.signs 24 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a251873171a851a8918487a39183518384a1a381) = box17503_1_gram255_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a251873171a851a8918487a39183518384a1a381 box17503_1_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a2518731 box17503_1_gram255_run8_eq (box17503_1_gram255_run16_eq))

def box17503_1_gram255 : Tree 11 := .close 24 0xa21021a991a8a08792767285a974708387a175a174a182a197817481a251873171a851a8918487a39183518384a1a381
private theorem box17503_1_gram255_checked : box17503_1_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram254_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram255_run (by decide +kernel)

private def box17503_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram254_right.bind (run row17503Orientation.signs 8 0x918351839381a08175a853a8918487a39183a08384a1a38184318031))).map Grid.toRows)
private def box17503_1_gram256_run0 : Option (Grid 11) := box17503_1_gram256_run0Rows.map Grid.ofRows
private theorem box17503_1_gram256_run0_eq : (box17503_1_gram254_right.bind (run row17503Orientation.signs 8 0x918351839381a08175a853a8918487a39183a08384a1a38184318031)) = box17503_1_gram256_run0 := by decide +kernel

private def box17503_1_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram256_run0.bind (run row17503Orientation.signs 6 0x918351839381a08175a853a8))).map Grid.toRows)
private def box17503_1_gram256_run8 : Option (Grid 11) := box17503_1_gram256_run8Rows.map Grid.ofRows
private theorem box17503_1_gram256_run8_eq : (box17503_1_gram256_run0.bind (run row17503Orientation.signs 6 0x918351839381a08175a853a8)) = box17503_1_gram256_run8 := by decide +kernel

private theorem box17503_1_gram256_run : box17503_1_gram254_right.bind (run row17503Orientation.signs 14 0x918351839381a08175a853a8918487a39183a08384a1a38184318031) = box17503_1_gram256_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918351839381a08175a853a8918487a39183a08384a1a38184318031 box17503_1_gram256_run0_eq (box17503_1_gram256_run8_eq)

private def box17503_1_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram256_run8 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram256_left : Option (Grid 11) := box17503_1_gram256_leftRows.map Grid.ofRows
private theorem box17503_1_gram256_left_eq : splitChild? row17503Orientation.signs box17503_1_gram256_run8 0 0 1 10 (78446336151048) false = box17503_1_gram256_left := by decide +kernel

private def box17503_1_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram256_run8 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram256_right : Option (Grid 11) := box17503_1_gram256_rightRows.map Grid.ofRows
private theorem box17503_1_gram256_right_eq : splitChild? row17503Orientation.signs box17503_1_gram256_run8 0 0 1 10 (78446336151048) true = box17503_1_gram256_right := by decide +kernel

private def box17503_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram256_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381))).map Grid.toRows)
private def box17503_1_gram257_run0 : Option (Grid 11) := box17503_1_gram257_run0Rows.map Grid.ofRows
private theorem box17503_1_gram257_run0_eq : (box17503_1_gram256_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381)) = box17503_1_gram257_run0 := by decide +kernel

private def box17503_1_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram257_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a2518731))).map Grid.toRows)
private def box17503_1_gram257_run8 : Option (Grid 11) := box17503_1_gram257_run8Rows.map Grid.ofRows
private theorem box17503_1_gram257_run8_eq : (box17503_1_gram257_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a2518731)) = box17503_1_gram257_run8 := by decide +kernel

private def box17503_1_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram257_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a9747083))).map Grid.toRows)
private def box17503_1_gram257_run16 : Option (Grid 11) := box17503_1_gram257_run16Rows.map Grid.ofRows
private theorem box17503_1_gram257_run16_eq : (box17503_1_gram257_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187a087927697a4a9747083)) = box17503_1_gram257_run16 := by decide +kernel

private def box17503_1_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram257_run16.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251))).map Grid.toRows)
private def box17503_1_gram257_run24 : Option (Grid 11) := box17503_1_gram257_run24Rows.map Grid.ofRows
private theorem box17503_1_gram257_run24_eq : (box17503_1_gram257_run16.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251)) = box17503_1_gram257_run24 := by decide +kernel

private theorem box17503_1_gram257_run : box17503_1_gram256_left.bind (run row17503Orientation.signs 29 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381) = box17503_1_gram257_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381 box17503_1_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a2518731 box17503_1_gram257_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a2517251a92121a05187a087927697a4a9747083 box17503_1_gram257_run16_eq (box17503_1_gram257_run24_eq)))

def box17503_1_gram257 : Tree 11 := .close 29 0x976297a192a1a2517251a92121a05187a087927697a4a974708387a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381
private theorem box17503_1_gram257_checked : box17503_1_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram256_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram257_run (by decide +kernel)

private def box17503_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram256_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1938151a4918487a3918384a19381a371))).map Grid.toRows)
private def box17503_1_gram258_run0 : Option (Grid 11) := box17503_1_gram258_run0Rows.map Grid.ofRows
private theorem box17503_1_gram258_run0_eq : (box17503_1_gram256_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1938151a4918487a3918384a19381a371)) = box17503_1_gram258_run0 := by decide +kernel

private def box17503_1_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram258_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1))).map Grid.toRows)
private def box17503_1_gram258_run8 : Option (Grid 11) := box17503_1_gram258_run8Rows.map Grid.ofRows
private theorem box17503_1_gram258_run8_eq : (box17503_1_gram258_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1)) = box17503_1_gram258_run8 := by decide +kernel

private def box17503_1_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram258_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a8))).map Grid.toRows)
private def box17503_1_gram258_run16 : Option (Grid 11) := box17503_1_gram258_run16Rows.map Grid.ofRows
private theorem box17503_1_gram258_run16_eq : (box17503_1_gram258_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a8)) = box17503_1_gram258_run16 := by decide +kernel

private def box17503_1_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram258_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a974))).map Grid.toRows)
private def box17503_1_gram258_run24 : Option (Grid 11) := box17503_1_gram258_run24Rows.map Grid.ofRows
private theorem box17503_1_gram258_run24_eq : (box17503_1_gram258_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a2512130321021a990a8518750879276a974)) = box17503_1_gram258_run24 := by decide +kernel

private def box17503_1_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram258_run24.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a251))).map Grid.toRows)
private def box17503_1_gram258_run32 : Option (Grid 11) := box17503_1_gram258_run32Rows.map Grid.ofRows
private theorem box17503_1_gram258_run32_eq : (box17503_1_gram258_run24.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a251)) = box17503_1_gram258_run32 := by decide +kernel

private theorem box17503_1_gram258_run : box17503_1_gram256_right.bind (run row17503Orientation.signs 37 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1938151a4918487a3918384a19381a371) = box17503_1_gram258_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1938151a4918487a3918384a19381a371 box17503_1_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1 box17503_1_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a8 box17503_1_gram258_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a1a2512130321021a990a8518750879276a974 box17503_1_gram258_run24_eq (box17503_1_gram258_run32_eq))))

def box17503_1_gram258 : Tree 11 := .close 37 0x90a2a092905292a1a2512130321021a990a8518750879276a97475a174a197817451a2517251903175a871a851a85187a087918387a175a154a1938151a4918487a3918384a19381a371
private theorem box17503_1_gram258_checked : box17503_1_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram258_run (by decide +kernel)

def box17503_1_gram256 : Tree 11 := .split 14 0x918351839381a08175a853a8918487a39183a08384a1a38184318031 1 10 (78446336151048) box17503_1_gram257 box17503_1_gram258
private theorem box17503_1_gram256_checked : box17503_1_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram254_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram256_run box17503_1_gram256_left_eq box17503_1_gram256_right_eq box17503_1_gram257_checked box17503_1_gram258_checked

def box17503_1_gram254 : Tree 11 := .split 2 0x53a8a381 1 8 (170019590148610) box17503_1_gram255 box17503_1_gram256
private theorem box17503_1_gram254_checked : box17503_1_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram246_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram254_run box17503_1_gram254_left_eq box17503_1_gram254_right_eq box17503_1_gram255_checked box17503_1_gram256_checked

def box17503_1_gram246 : Tree 11 := .split 1 0xa371 8 10 (-65487321938682) box17503_1_gram247 box17503_1_gram254
private theorem box17503_1_gram246_checked : box17503_1_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram240_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram246_run box17503_1_gram246_left_eq box17503_1_gram246_right_eq box17503_1_gram247_checked box17503_1_gram254_checked

def box17503_1_gram240 : Tree 11 := .split 1 0x8431 1 10 (65487321938682) box17503_1_gram241 box17503_1_gram246
private theorem box17503_1_gram240_checked : box17503_1_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram240_run box17503_1_gram240_left_eq box17503_1_gram240_right_eq box17503_1_gram241_checked box17503_1_gram246_checked

def box17503_1_gram234 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram235 box17503_1_gram240
private theorem box17503_1_gram234_checked : box17503_1_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram233_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram234_run box17503_1_gram234_left_eq box17503_1_gram234_right_eq box17503_1_gram235_checked box17503_1_gram240_checked

private theorem box17503_1_gram259_run : box17503_1_gram233_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram233_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram233_right

private def box17503_1_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram233_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram259_left : Option (Grid 11) := box17503_1_gram259_leftRows.map Grid.ofRows
private theorem box17503_1_gram259_left_eq : splitChild? row17503Orientation.signs box17503_1_gram233_right 0 0 1 8 (144961716234878) false = box17503_1_gram259_left := by decide +kernel

private def box17503_1_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram233_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram259_right : Option (Grid 11) := box17503_1_gram259_rightRows.map Grid.ofRows
private theorem box17503_1_gram259_right_eq : splitChild? row17503Orientation.signs box17503_1_gram233_right 0 0 1 8 (144961716234878) true = box17503_1_gram259_right := by decide +kernel

private def box17503_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram260_run0 : Option (Grid 11) := box17503_1_gram260_run0Rows.map Grid.ofRows
private theorem box17503_1_gram260_run0_eq : (box17503_1_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram260_run0 := by decide +kernel

private theorem box17503_1_gram260_run : box17503_1_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram260_run0 :=
  box17503_1_gram260_run0_eq

def box17503_1_gram260 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram260_checked : box17503_1_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram259_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram260_run (by decide +kernel)

private theorem box17503_1_gram261_run : box17503_1_gram259_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram259_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram259_right

private def box17503_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram259_right 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram261_left : Option (Grid 11) := box17503_1_gram261_leftRows.map Grid.ofRows
private theorem box17503_1_gram261_left_eq : splitChild? row17503Orientation.signs box17503_1_gram259_right 0 0 1 10 (65487321938682) false = box17503_1_gram261_left := by decide +kernel

private def box17503_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram259_right 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram261_right : Option (Grid 11) := box17503_1_gram261_rightRows.map Grid.ofRows
private theorem box17503_1_gram261_right_eq : splitChild? row17503Orientation.signs box17503_1_gram259_right 0 0 1 10 (65487321938682) true = box17503_1_gram261_right := by decide +kernel

private def box17503_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram261_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram262_run0 : Option (Grid 11) := box17503_1_gram262_run0Rows.map Grid.ofRows
private theorem box17503_1_gram262_run0_eq : (box17503_1_gram261_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram262_run0 := by decide +kernel

private theorem box17503_1_gram262_run : box17503_1_gram261_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram262_run0 :=
  box17503_1_gram262_run0_eq

def box17503_1_gram262 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram262_checked : box17503_1_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram262_run (by decide +kernel)

private theorem box17503_1_gram263_run : box17503_1_gram261_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram261_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram261_right

private def box17503_1_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram261_right 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram263_left : Option (Grid 11) := box17503_1_gram263_leftRows.map Grid.ofRows
private theorem box17503_1_gram263_left_eq : splitChild? row17503Orientation.signs box17503_1_gram261_right 0 0 8 10 (-13651265089218) false = box17503_1_gram263_left := by decide +kernel

private def box17503_1_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram261_right 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram263_right : Option (Grid 11) := box17503_1_gram263_rightRows.map Grid.ofRows
private theorem box17503_1_gram263_right_eq : splitChild? row17503Orientation.signs box17503_1_gram261_right 0 0 8 10 (-13651265089218) true = box17503_1_gram263_right := by decide +kernel

private def box17503_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram263_left.bind (run row17503Orientation.signs 5 0x71a887a3a38787a3a381))).map Grid.toRows)
private def box17503_1_gram264_run0 : Option (Grid 11) := box17503_1_gram264_run0Rows.map Grid.ofRows
private theorem box17503_1_gram264_run0_eq : (box17503_1_gram263_left.bind (run row17503Orientation.signs 5 0x71a887a3a38787a3a381)) = box17503_1_gram264_run0 := by decide +kernel

private theorem box17503_1_gram264_run : box17503_1_gram263_left.bind (run row17503Orientation.signs 5 0x71a887a3a38787a3a381) = box17503_1_gram264_run0 :=
  box17503_1_gram264_run0_eq

private def box17503_1_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram264_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram264_left : Option (Grid 11) := box17503_1_gram264_leftRows.map Grid.ofRows
private theorem box17503_1_gram264_left_eq : splitChild? row17503Orientation.signs box17503_1_gram264_run0 0 0 1 8 (170019590148610) false = box17503_1_gram264_left := by decide +kernel

private def box17503_1_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram264_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram264_right : Option (Grid 11) := box17503_1_gram264_rightRows.map Grid.ofRows
private theorem box17503_1_gram264_right_eq : splitChild? row17503Orientation.signs box17503_1_gram264_run0 0 0 1 8 (170019590148610) true = box17503_1_gram264_right := by decide +kernel

private def box17503_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram264_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_1_gram265_run0 : Option (Grid 11) := box17503_1_gram265_run0Rows.map Grid.ofRows
private theorem box17503_1_gram265_run0_eq : (box17503_1_gram264_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_1_gram265_run0 := by decide +kernel

private theorem box17503_1_gram265_run : box17503_1_gram264_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_1_gram265_run0 :=
  box17503_1_gram265_run0_eq

def box17503_1_gram265 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_1_gram265_checked : box17503_1_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram264_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram265_run (by decide +kernel)

private def box17503_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram264_right.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a86194918487a3918384a1a38184318031))).map Grid.toRows)
private def box17503_1_gram266_run0 : Option (Grid 11) := box17503_1_gram266_run0Rows.map Grid.ofRows
private theorem box17503_1_gram266_run0_eq : (box17503_1_gram264_right.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a86194918487a3918384a1a38184318031)) = box17503_1_gram266_run0 := by decide +kernel

private def box17503_1_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram266_run0.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a8))).map Grid.toRows)
private def box17503_1_gram266_run8 : Option (Grid 11) := box17503_1_gram266_run8Rows.map Grid.ofRows
private theorem box17503_1_gram266_run8_eq : (box17503_1_gram266_run0.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a8)) = box17503_1_gram266_run8 := by decide +kernel

private def box17503_1_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram266_run8.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a087))).map Grid.toRows)
private def box17503_1_gram266_run16 : Option (Grid 11) := box17503_1_gram266_run16Rows.map Grid.ofRows
private theorem box17503_1_gram266_run16_eq : (box17503_1_gram266_run8.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a087)) = box17503_1_gram266_run16 := by decide +kernel

private def box17503_1_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram266_run16.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0))).map Grid.toRows)
private def box17503_1_gram266_run24 : Option (Grid 11) := box17503_1_gram266_run24Rows.map Grid.ofRows
private theorem box17503_1_gram266_run24_eq : (box17503_1_gram266_run16.bind (run row17503Orientation.signs 8 0x6054607365929582605254a192a140a195716571a251a94182a021a0)) = box17503_1_gram266_run24 := by decide +kernel

private def box17503_1_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram266_run24.bind (run row17503Orientation.signs 6 0x6054607365929582605254a1))).map Grid.toRows)
private def box17503_1_gram266_run32 : Option (Grid 11) := box17503_1_gram266_run32Rows.map Grid.ofRows
private theorem box17503_1_gram266_run32_eq : (box17503_1_gram266_run24.bind (run row17503Orientation.signs 6 0x6054607365929582605254a1)) = box17503_1_gram266_run32 := by decide +kernel

private theorem box17503_1_gram266_run : box17503_1_gram264_right.bind (run row17503Orientation.signs 38 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a86194918487a3918384a1a38184318031) = box17503_1_gram266_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a86194918487a3918384a1a38184318031 box17503_1_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a8 box17503_1_gram266_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a087 box17503_1_gram266_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x6054607365929582605254a192a140a195716571a251a94182a021a0 box17503_1_gram266_run24_eq (box17503_1_gram266_run32_eq))))

def box17503_1_gram266 : Tree 11 := .close 38 0x6054607365929582605254a192a140a195716571a251a94182a021a0a25075a851a850a881a7a1875187a0879183708387a19381a871873175a871a86194918487a3918384a1a38184318031
private theorem box17503_1_gram266_checked : box17503_1_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram264_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram266_run (by decide +kernel)

def box17503_1_gram264 : Tree 11 := .split 5 0x71a887a3a38787a3a381 1 8 (170019590148610) box17503_1_gram265 box17503_1_gram266
private theorem box17503_1_gram264_checked : box17503_1_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram263_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram264_run box17503_1_gram264_left_eq box17503_1_gram264_right_eq box17503_1_gram265_checked box17503_1_gram266_checked

private def box17503_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram263_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram267_run0 : Option (Grid 11) := box17503_1_gram267_run0Rows.map Grid.ofRows
private theorem box17503_1_gram267_run0_eq : (box17503_1_gram263_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram267_run0 := by decide +kernel

private theorem box17503_1_gram267_run : box17503_1_gram263_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram267_run0 :=
  box17503_1_gram267_run0_eq

def box17503_1_gram267 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram267_checked : box17503_1_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram267_run (by decide +kernel)

def box17503_1_gram263 : Tree 11 := .split 0 0x0 8 10 (-13651265089218) box17503_1_gram264 box17503_1_gram267
private theorem box17503_1_gram263_checked : box17503_1_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram261_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram263_run box17503_1_gram263_left_eq box17503_1_gram263_right_eq box17503_1_gram264_checked box17503_1_gram267_checked

def box17503_1_gram261 : Tree 11 := .split 0 0x0 1 10 (65487321938682) box17503_1_gram262 box17503_1_gram263
private theorem box17503_1_gram261_checked : box17503_1_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram261_run box17503_1_gram261_left_eq box17503_1_gram261_right_eq box17503_1_gram262_checked box17503_1_gram263_checked

def box17503_1_gram259 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram260 box17503_1_gram261
private theorem box17503_1_gram259_checked : box17503_1_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram259_run box17503_1_gram259_left_eq box17503_1_gram259_right_eq box17503_1_gram260_checked box17503_1_gram261_checked

def box17503_1_gram233 : Tree 11 := .split 0 0x0 8 10 (-39569293513950) box17503_1_gram234 box17503_1_gram259
private theorem box17503_1_gram233_checked : box17503_1_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram223_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram233_run box17503_1_gram233_left_eq box17503_1_gram233_right_eq box17503_1_gram234_checked box17503_1_gram259_checked

def box17503_1_gram223 : Tree 11 := .split 0 0x0 1 10 (39569293513950) box17503_1_gram224 box17503_1_gram233
private theorem box17503_1_gram223_checked : box17503_1_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram221_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram223_run box17503_1_gram223_left_eq box17503_1_gram223_right_eq box17503_1_gram224_checked box17503_1_gram233_checked

def box17503_1_gram221 : Tree 11 := .split 0 0x0 1 8 (94845968407414) box17503_1_gram222 box17503_1_gram223
theorem box17503_1_gram221_checked : box17503_1_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram221_run box17503_1_gram221_left_eq box17503_1_gram221_right_eq box17503_1_gram222_checked box17503_1_gram223_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
