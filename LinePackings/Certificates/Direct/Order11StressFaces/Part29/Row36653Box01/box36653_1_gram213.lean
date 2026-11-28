module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_1_gram213_run : box36653_1_gram212_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram212_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram212_left

private def box36653_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram212_left 0 0 0 5 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram213_left : Option (Grid 11) := box36653_1_gram213_leftRows.map Grid.ofRows
private theorem box36653_1_gram213_left_eq : splitChild? row36653Orientation.signs box36653_1_gram212_left 0 0 0 5 (143241407212878) false = box36653_1_gram213_left := by decide +kernel

private def box36653_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram212_left 0 0 0 5 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram213_right : Option (Grid 11) := box36653_1_gram213_rightRows.map Grid.ofRows
private theorem box36653_1_gram213_right_eq : splitChild? row36653Orientation.signs box36653_1_gram212_left 0 0 0 5 (143241407212878) true = box36653_1_gram213_right := by decide +kernel

private def box36653_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram213_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram214_run0 : Option (Grid 11) := box36653_1_gram214_run0Rows.map Grid.ofRows
private theorem box36653_1_gram214_run0_eq : (box36653_1_gram213_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram214_run0 := by decide +kernel

private theorem box36653_1_gram214_run : box36653_1_gram213_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram214_run0 :=
  box36653_1_gram214_run0_eq

private def box36653_1_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram214_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram214_left : Option (Grid 11) := box36653_1_gram214_leftRows.map Grid.ofRows
private theorem box36653_1_gram214_left_eq : splitChild? row36653Orientation.signs box36653_1_gram214_run0 0 0 0 8 (143241407212878) false = box36653_1_gram214_left := by decide +kernel

private def box36653_1_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram214_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram214_right : Option (Grid 11) := box36653_1_gram214_rightRows.map Grid.ofRows
private theorem box36653_1_gram214_right_eq : splitChild? row36653Orientation.signs box36653_1_gram214_run0 0 0 0 8 (143241407212878) true = box36653_1_gram214_right := by decide +kernel

private def box36653_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram214_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram215_run0 : Option (Grid 11) := box36653_1_gram215_run0Rows.map Grid.ofRows
private theorem box36653_1_gram215_run0_eq : (box36653_1_gram214_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram215_run0 := by decide +kernel

private theorem box36653_1_gram215_run : box36653_1_gram214_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram215_run0 :=
  box36653_1_gram215_run0_eq

private def box36653_1_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram215_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram215_left : Option (Grid 11) := box36653_1_gram215_leftRows.map Grid.ofRows
private theorem box36653_1_gram215_left_eq : splitChild? row36653Orientation.signs box36653_1_gram215_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram215_left := by decide +kernel

private def box36653_1_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram215_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram215_right : Option (Grid 11) := box36653_1_gram215_rightRows.map Grid.ofRows
private theorem box36653_1_gram215_right_eq : splitChild? row36653Orientation.signs box36653_1_gram215_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram215_right := by decide +kernel

private def box36653_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram215_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285605265a854a853a882a5))).map Grid.toRows)
private def box36653_1_gram216_run0 : Option (Grid 11) := box36653_1_gram216_run0Rows.map Grid.ofRows
private theorem box36653_1_gram216_run0_eq : (box36653_1_gram215_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285605265a854a853a882a5)) = box36653_1_gram216_run0 := by decide +kernel

private def box36653_1_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram216_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_1_gram216_run8 : Option (Grid 11) := box36653_1_gram216_run8Rows.map Grid.ofRows
private theorem box36653_1_gram216_run8_eq : (box36653_1_gram216_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_1_gram216_run8 := by decide +kernel

private theorem box36653_1_gram216_run : box36653_1_gram215_left.bind (run row36653Orientation.signs 9 0xa0523260a685a285605265a854a853a882a5) = box36653_1_gram216_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa0523260a685a285605265a854a853a882a5 box36653_1_gram216_run0_eq (box36653_1_gram216_run8_eq)

private def box36653_1_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram216_run8 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram216_left : Option (Grid 11) := box36653_1_gram216_leftRows.map Grid.ofRows
private theorem box36653_1_gram216_left_eq : splitChild? row36653Orientation.signs box36653_1_gram216_run8 0 0 0 5 (117323378788146) false = box36653_1_gram216_left := by decide +kernel

private def box36653_1_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram216_run8 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram216_right : Option (Grid 11) := box36653_1_gram216_rightRows.map Grid.ofRows
private theorem box36653_1_gram216_right_eq : splitChild? row36653Orientation.signs box36653_1_gram216_run8 0 0 0 5 (117323378788146) true = box36653_1_gram216_right := by decide +kernel

private def box36653_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram216_left.bind (run row36653Orientation.signs 4 0x64a0a05281502150))).map Grid.toRows)
private def box36653_1_gram217_run0 : Option (Grid 11) := box36653_1_gram217_run0Rows.map Grid.ofRows
private theorem box36653_1_gram217_run0_eq : (box36653_1_gram216_left.bind (run row36653Orientation.signs 4 0x64a0a05281502150)) = box36653_1_gram217_run0 := by decide +kernel

private theorem box36653_1_gram217_run : box36653_1_gram216_left.bind (run row36653Orientation.signs 4 0x64a0a05281502150) = box36653_1_gram217_run0 :=
  box36653_1_gram217_run0_eq

private def box36653_1_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram217_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram217_left : Option (Grid 11) := box36653_1_gram217_leftRows.map Grid.ofRows
private theorem box36653_1_gram217_left_eq : splitChild? row36653Orientation.signs box36653_1_gram217_run0 0 0 0 8 (117323378788146) false = box36653_1_gram217_left := by decide +kernel

private def box36653_1_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram217_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram217_right : Option (Grid 11) := box36653_1_gram217_rightRows.map Grid.ofRows
private theorem box36653_1_gram217_right_eq : splitChild? row36653Orientation.signs box36653_1_gram217_run0 0 0 0 8 (117323378788146) true = box36653_1_gram217_right := by decide +kernel

private def box36653_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram217_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083))).map Grid.toRows)
private def box36653_1_gram218_run0 : Option (Grid 11) := box36653_1_gram218_run0Rows.map Grid.ofRows
private theorem box36653_1_gram218_run0_eq : (box36653_1_gram217_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083)) = box36653_1_gram218_run0 := by decide +kernel

private theorem box36653_1_gram218_run : box36653_1_gram217_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083) = box36653_1_gram218_run0 :=
  box36653_1_gram218_run0_eq

def box36653_1_gram218 : Tree 11 := .close 6 0xa450541040a5a083a360a083
private theorem box36653_1_gram218_checked : box36653_1_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram217_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram218_run (by decide +kernel)

private def box36653_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram217_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a052a342438042104286a28540858210))).map Grid.toRows)
private def box36653_1_gram219_run0 : Option (Grid 11) := box36653_1_gram219_run0Rows.map Grid.ofRows
private theorem box36653_1_gram219_run0_eq : (box36653_1_gram217_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a052a342438042104286a28540858210)) = box36653_1_gram219_run0 := by decide +kernel

private def box36653_1_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram219_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360))).map Grid.toRows)
private def box36653_1_gram219_run8 : Option (Grid 11) := box36653_1_gram219_run8Rows.map Grid.ofRows
private theorem box36653_1_gram219_run8_eq : (box36653_1_gram219_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360)) = box36653_1_gram219_run8 := by decide +kernel

private theorem box36653_1_gram219_run : box36653_1_gram217_right.bind (run row36653Orientation.signs 13 0xa450541040a5a083a360a052a342438042104286a28540858210) = box36653_1_gram219_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa450541040a5a083a360a052a342438042104286a28540858210 box36653_1_gram219_run0_eq (box36653_1_gram219_run8_eq)

def box36653_1_gram219 : Tree 11 := .close 13 0xa450541040a5a083a360a052a342438042104286a28540858210
private theorem box36653_1_gram219_checked : box36653_1_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram217_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram219_run (by decide +kernel)

def box36653_1_gram217 : Tree 11 := .split 4 0x64a0a05281502150 0 8 (117323378788146) box36653_1_gram218 box36653_1_gram219
private theorem box36653_1_gram217_checked : box36653_1_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram216_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram217_run box36653_1_gram217_left_eq box36653_1_gram217_right_eq box36653_1_gram218_checked box36653_1_gram219_checked

private def box36653_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram216_right.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685a285a083a36053608260652060524051))).map Grid.toRows)
private def box36653_1_gram220_run0 : Option (Grid 11) := box36653_1_gram220_run0Rows.map Grid.ofRows
private theorem box36653_1_gram220_run0_eq : (box36653_1_gram216_right.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685a285a083a36053608260652060524051)) = box36653_1_gram220_run0 := by decide +kernel

private def box36653_1_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram220_run0.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685))).map Grid.toRows)
private def box36653_1_gram220_run8 : Option (Grid 11) := box36653_1_gram220_run8Rows.map Grid.ofRows
private theorem box36653_1_gram220_run8_eq : (box36653_1_gram220_run0.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685)) = box36653_1_gram220_run8 := by decide +kernel

private def box36653_1_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram220_run8.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083))).map Grid.toRows)
private def box36653_1_gram220_run16 : Option (Grid 11) := box36653_1_gram220_run16Rows.map Grid.ofRows
private theorem box36653_1_gram220_run16_eq : (box36653_1_gram220_run8.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083)) = box36653_1_gram220_run16 := by decide +kernel

private def box36653_1_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram220_run16.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350))).map Grid.toRows)
private def box36653_1_gram220_run24 : Option (Grid 11) := box36653_1_gram220_run24Rows.map Grid.ofRows
private theorem box36653_1_gram220_run24_eq : (box36653_1_gram220_run16.bind (run row36653Orientation.signs 8 0x605464536543605265a054a0a4504350)) = box36653_1_gram220_run24 := by decide +kernel

private theorem box36653_1_gram220_run : box36653_1_gram216_right.bind (run row36653Orientation.signs 32 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685a285a083a36053608260652060524051) = box36653_1_gram220_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685a285a083a36053608260652060524051 box36653_1_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685 box36653_1_gram220_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083 box36653_1_gram220_run16_eq (box36653_1_gram220_run24_eq)))

def box36653_1_gram220 : Tree 11 := .close 32 0x605464536543605265a054a0a4504350a640541053a8408640a5a354a054a083a05264a04380a360541053a840a6a685a285a083a36053608260652060524051
private theorem box36653_1_gram220_checked : box36653_1_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram220_run (by decide +kernel)

def box36653_1_gram216 : Tree 11 := .split 9 0xa0523260a685a285605265a854a853a882a5 0 5 (117323378788146) box36653_1_gram217 box36653_1_gram220
private theorem box36653_1_gram216_checked : box36653_1_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram216_run box36653_1_gram216_left_eq box36653_1_gram216_right_eq box36653_1_gram217_checked box36653_1_gram220_checked

private theorem box36653_1_gram221_run : box36653_1_gram215_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram215_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram215_right

private def box36653_1_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram215_right 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram221_left : Option (Grid 11) := box36653_1_gram221_leftRows.map Grid.ofRows
private theorem box36653_1_gram221_left_eq : splitChild? row36653Orientation.signs box36653_1_gram215_right 0 0 0 5 (117323378788146) false = box36653_1_gram221_left := by decide +kernel

private def box36653_1_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram215_right 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram221_right : Option (Grid 11) := box36653_1_gram221_rightRows.map Grid.ofRows
private theorem box36653_1_gram221_right_eq : splitChild? row36653Orientation.signs box36653_1_gram215_right 0 0 0 5 (117323378788146) true = box36653_1_gram221_right := by decide +kernel

private def box36653_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram221_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram222_run0 : Option (Grid 11) := box36653_1_gram222_run0Rows.map Grid.ofRows
private theorem box36653_1_gram222_run0_eq : (box36653_1_gram221_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram222_run0 := by decide +kernel

private theorem box36653_1_gram222_run : box36653_1_gram221_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram222_run0 :=
  box36653_1_gram222_run0_eq

private def box36653_1_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram222_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram222_left : Option (Grid 11) := box36653_1_gram222_leftRows.map Grid.ofRows
private theorem box36653_1_gram222_left_eq : splitChild? row36653Orientation.signs box36653_1_gram222_run0 0 0 0 8 (117323378788146) false = box36653_1_gram222_left := by decide +kernel

private def box36653_1_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram222_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram222_right : Option (Grid 11) := box36653_1_gram222_rightRows.map Grid.ofRows
private theorem box36653_1_gram222_right_eq : splitChild? row36653Orientation.signs box36653_1_gram222_run0 0 0 0 8 (117323378788146) true = box36653_1_gram222_right := by decide +kernel

private def box36653_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram222_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_1_gram223_run0 : Option (Grid 11) := box36653_1_gram223_run0Rows.map Grid.ofRows
private theorem box36653_1_gram223_run0_eq : (box36653_1_gram222_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_1_gram223_run0 := by decide +kernel

private theorem box36653_1_gram223_run : box36653_1_gram222_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_1_gram223_run0 :=
  box36653_1_gram223_run0_eq

private def box36653_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram223_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram223_left : Option (Grid 11) := box36653_1_gram223_leftRows.map Grid.ofRows
private theorem box36653_1_gram223_left_eq : splitChild? row36653Orientation.signs box36653_1_gram223_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram223_left := by decide +kernel

private def box36653_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram223_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram223_right : Option (Grid 11) := box36653_1_gram223_rightRows.map Grid.ofRows
private theorem box36653_1_gram223_right_eq : splitChild? row36653Orientation.signs box36653_1_gram223_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram223_right := by decide +kernel

private def box36653_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram223_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a180318032608150215050a8a085a052a285))).map Grid.toRows)
private def box36653_1_gram224_run0 : Option (Grid 11) := box36653_1_gram224_run0Rows.map Grid.ofRows
private theorem box36653_1_gram224_run0_eq : (box36653_1_gram223_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a180318032608150215050a8a085a052a285)) = box36653_1_gram224_run0 := by decide +kernel

private def box36653_1_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram224_run0.bind (run row36653Orientation.signs 4 0xa32132a0a380a180))).map Grid.toRows)
private def box36653_1_gram224_run8 : Option (Grid 11) := box36653_1_gram224_run8Rows.map Grid.ofRows
private theorem box36653_1_gram224_run8_eq : (box36653_1_gram224_run0.bind (run row36653Orientation.signs 4 0xa32132a0a380a180)) = box36653_1_gram224_run8 := by decide +kernel

private theorem box36653_1_gram224_run : box36653_1_gram223_left.bind (run row36653Orientation.signs 12 0xa32132a0a380a180318032608150215050a8a085a052a285) = box36653_1_gram224_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa32132a0a380a180318032608150215050a8a085a052a285 box36653_1_gram224_run0_eq (box36653_1_gram224_run8_eq)

def box36653_1_gram224 : Tree 11 := .close 12 0xa32132a0a380a180318032608150215050a8a085a052a285
private theorem box36653_1_gram224_checked : box36653_1_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram223_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram224_run (by decide +kernel)

private def box36653_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram223_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_1_gram225_run0 : Option (Grid 11) := box36653_1_gram225_run0Rows.map Grid.ofRows
private theorem box36653_1_gram225_run0_eq : (box36653_1_gram223_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150)) = box36653_1_gram225_run0 := by decide +kernel

private def box36653_1_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram225_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_1_gram225_run8 : Option (Grid 11) := box36653_1_gram225_run8Rows.map Grid.ofRows
private theorem box36653_1_gram225_run8_eq : (box36653_1_gram225_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_1_gram225_run8 := by decide +kernel

private theorem box36653_1_gram225_run : box36653_1_gram223_right.bind (run row36653Orientation.signs 10 0x80535380531053a8a386a6856582318082508150) = box36653_1_gram225_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a386a6856582318082508150 box36653_1_gram225_run0_eq (box36653_1_gram225_run8_eq)

def box36653_1_gram225 : Tree 11 := .close 10 0x80535380531053a8a386a6856582318082508150
private theorem box36653_1_gram225_checked : box36653_1_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram223_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram225_run (by decide +kernel)

def box36653_1_gram223 : Tree 11 := .split 3 0x8210a0838150 5 8 (-117323378788146) box36653_1_gram224 box36653_1_gram225
private theorem box36653_1_gram223_checked : box36653_1_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram222_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram223_run box36653_1_gram223_left_eq box36653_1_gram223_right_eq box36653_1_gram224_checked box36653_1_gram225_checked

private def box36653_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram222_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150))).map Grid.toRows)
private def box36653_1_gram226_run0 : Option (Grid 11) := box36653_1_gram226_run0Rows.map Grid.ofRows
private theorem box36653_1_gram226_run0_eq : (box36653_1_gram222_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150)) = box36653_1_gram226_run0 := by decide +kernel

private theorem box36653_1_gram226_run : box36653_1_gram222_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150) = box36653_1_gram226_run0 :=
  box36653_1_gram226_run0_eq

private def box36653_1_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram226_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram226_left : Option (Grid 11) := box36653_1_gram226_leftRows.map Grid.ofRows
private theorem box36653_1_gram226_left_eq : splitChild? row36653Orientation.signs box36653_1_gram226_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram226_left := by decide +kernel

private def box36653_1_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram226_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram226_right : Option (Grid 11) := box36653_1_gram226_rightRows.map Grid.ofRows
private theorem box36653_1_gram226_right_eq : splitChild? row36653Orientation.signs box36653_1_gram226_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram226_right := by decide +kernel

private def box36653_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram226_left.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a34254a84286a28531808250))).map Grid.toRows)
private def box36653_1_gram227_run0 : Option (Grid 11) := box36653_1_gram227_run0Rows.map Grid.ofRows
private theorem box36653_1_gram227_run0_eq : (box36653_1_gram226_left.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a34254a84286a28531808250)) = box36653_1_gram227_run0 := by decide +kernel

private def box36653_1_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram227_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4))).map Grid.toRows)
private def box36653_1_gram227_run8 : Option (Grid 11) := box36653_1_gram227_run8Rows.map Grid.ofRows
private theorem box36653_1_gram227_run8_eq : (box36653_1_gram227_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4)) = box36653_1_gram227_run8 := by decide +kernel

private def box36653_1_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram227_run8.bind (run row36653Orientation.signs 2 0xa085a054))).map Grid.toRows)
private def box36653_1_gram227_run16 : Option (Grid 11) := box36653_1_gram227_run16Rows.map Grid.ofRows
private theorem box36653_1_gram227_run16_eq : (box36653_1_gram227_run8.bind (run row36653Orientation.signs 2 0xa085a054)) = box36653_1_gram227_run16 := by decide +kernel

private theorem box36653_1_gram227_run : box36653_1_gram226_left.bind (run row36653Orientation.signs 18 0xa085a054a083a351543131505320a12053a832a4a083a052a34254a84286a28531808250) = box36653_1_gram227_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a054a083a351543131505320a12053a832a4a083a052a34254a84286a28531808250 box36653_1_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a054a083a351543131505320a12053a832a4 box36653_1_gram227_run8_eq (box36653_1_gram227_run16_eq))

def box36653_1_gram227 : Tree 11 := .close 18 0xa085a054a083a351543131505320a12053a832a4a083a052a34254a84286a28531808250
private theorem box36653_1_gram227_checked : box36653_1_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram227_run (by decide +kernel)

private def box36653_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram226_right.bind (run row36653Orientation.signs 8 0x80535380532053a832a4a3424286a2858250))).map Grid.toRows)
private def box36653_1_gram228_run0 : Option (Grid 11) := box36653_1_gram228_run0Rows.map Grid.ofRows
private theorem box36653_1_gram228_run0_eq : (box36653_1_gram226_right.bind (run row36653Orientation.signs 8 0x80535380532053a832a4a3424286a2858250)) = box36653_1_gram228_run0 := by decide +kernel

private def box36653_1_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram228_run0.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_1_gram228_run8 : Option (Grid 11) := box36653_1_gram228_run8Rows.map Grid.ofRows
private theorem box36653_1_gram228_run8_eq : (box36653_1_gram228_run0.bind (run row36653Orientation.signs 1 0x8053)) = box36653_1_gram228_run8 := by decide +kernel

private theorem box36653_1_gram228_run : box36653_1_gram226_right.bind (run row36653Orientation.signs 9 0x80535380532053a832a4a3424286a2858250) = box36653_1_gram228_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80535380532053a832a4a3424286a2858250 box36653_1_gram228_run0_eq (box36653_1_gram228_run8_eq)

def box36653_1_gram228 : Tree 11 := .close 9 0x80535380532053a832a4a3424286a2858250
private theorem box36653_1_gram228_checked : box36653_1_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram228_run (by decide +kernel)

def box36653_1_gram226 : Tree 11 := .split 8 0x64834380326082104210608340838150 5 8 (-117323378788146) box36653_1_gram227 box36653_1_gram228
private theorem box36653_1_gram226_checked : box36653_1_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram222_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram226_run box36653_1_gram226_left_eq box36653_1_gram226_right_eq box36653_1_gram227_checked box36653_1_gram228_checked

def box36653_1_gram222 : Tree 11 := .split 1 0x2150 0 8 (117323378788146) box36653_1_gram223 box36653_1_gram226
private theorem box36653_1_gram222_checked : box36653_1_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram221_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram222_run box36653_1_gram222_left_eq box36653_1_gram222_right_eq box36653_1_gram223_checked box36653_1_gram226_checked

private def box36653_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram221_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_1_gram229_run0 : Option (Grid 11) := box36653_1_gram229_run0Rows.map Grid.ofRows
private theorem box36653_1_gram229_run0_eq : (box36653_1_gram221_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_1_gram229_run0 := by decide +kernel

private theorem box36653_1_gram229_run : box36653_1_gram221_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_1_gram229_run0 :=
  box36653_1_gram229_run0_eq

private def box36653_1_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram229_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram229_left : Option (Grid 11) := box36653_1_gram229_leftRows.map Grid.ofRows
private theorem box36653_1_gram229_left_eq : splitChild? row36653Orientation.signs box36653_1_gram229_run0 0 0 0 8 (117323378788146) false = box36653_1_gram229_left := by decide +kernel

private def box36653_1_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram229_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram229_right : Option (Grid 11) := box36653_1_gram229_rightRows.map Grid.ofRows
private theorem box36653_1_gram229_right_eq : splitChild? row36653Orientation.signs box36653_1_gram229_run0 0 0 0 8 (117323378788146) true = box36653_1_gram229_right := by decide +kernel

private def box36653_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram229_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_1_gram230_run0 : Option (Grid 11) := box36653_1_gram230_run0Rows.map Grid.ofRows
private theorem box36653_1_gram230_run0_eq : (box36653_1_gram229_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_1_gram230_run0 := by decide +kernel

private theorem box36653_1_gram230_run : box36653_1_gram229_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_1_gram230_run0 :=
  box36653_1_gram230_run0_eq

private def box36653_1_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram230_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram230_left : Option (Grid 11) := box36653_1_gram230_leftRows.map Grid.ofRows
private theorem box36653_1_gram230_left_eq : splitChild? row36653Orientation.signs box36653_1_gram230_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram230_left := by decide +kernel

private def box36653_1_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram230_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram230_right : Option (Grid 11) := box36653_1_gram230_rightRows.map Grid.ofRows
private theorem box36653_1_gram230_right_eq : splitChild? row36653Orientation.signs box36653_1_gram230_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram230_right := by decide +kernel

private def box36653_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram230_left.bind (run row36653Orientation.signs 8 0xa085a054a08354314380a36053a840a6a083a052a360a685a285a05260525310821065a8a28531808150))).map Grid.toRows)
private def box36653_1_gram231_run0 : Option (Grid 11) := box36653_1_gram231_run0Rows.map Grid.ofRows
private theorem box36653_1_gram231_run0_eq : (box36653_1_gram230_left.bind (run row36653Orientation.signs 8 0xa085a054a08354314380a36053a840a6a083a052a360a685a285a05260525310821065a8a28531808150)) = box36653_1_gram231_run0 := by decide +kernel

private def box36653_1_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram231_run0.bind (run row36653Orientation.signs 8 0xa085a054a08354314380a36053a840a6a083a052a360a685a285))).map Grid.toRows)
private def box36653_1_gram231_run8 : Option (Grid 11) := box36653_1_gram231_run8Rows.map Grid.ofRows
private theorem box36653_1_gram231_run8_eq : (box36653_1_gram231_run0.bind (run row36653Orientation.signs 8 0xa085a054a08354314380a36053a840a6a083a052a360a685a285)) = box36653_1_gram231_run8 := by decide +kernel

private def box36653_1_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram231_run8.bind (run row36653Orientation.signs 5 0xa085a054a08354314380))).map Grid.toRows)
private def box36653_1_gram231_run16 : Option (Grid 11) := box36653_1_gram231_run16Rows.map Grid.ofRows
private theorem box36653_1_gram231_run16_eq : (box36653_1_gram231_run8.bind (run row36653Orientation.signs 5 0xa085a054a08354314380)) = box36653_1_gram231_run16 := by decide +kernel

private theorem box36653_1_gram231_run : box36653_1_gram230_left.bind (run row36653Orientation.signs 21 0xa085a054a08354314380a36053a840a6a083a052a360a685a285a05260525310821065a8a28531808150) = box36653_1_gram231_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa085a054a08354314380a36053a840a6a083a052a360a685a285a05260525310821065a8a28531808150 box36653_1_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a054a08354314380a36053a840a6a083a052a360a685a285 box36653_1_gram231_run8_eq (box36653_1_gram231_run16_eq))

def box36653_1_gram231 : Tree 11 := .close 21 0xa085a054a08354314380a36053a840a6a083a052a360a685a285a05260525310821065a8a28531808150
private theorem box36653_1_gram231_checked : box36653_1_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram231_run (by decide +kernel)

private def box36653_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram230_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram232_run0 : Option (Grid 11) := box36653_1_gram232_run0Rows.map Grid.ofRows
private theorem box36653_1_gram232_run0_eq : (box36653_1_gram230_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram232_run0 := by decide +kernel

private theorem box36653_1_gram232_run : box36653_1_gram230_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram232_run0 :=
  box36653_1_gram232_run0_eq

private def box36653_1_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram232_run0 0 0 0 5 (130282393000512) false).map Grid.toRows)
private def box36653_1_gram232_left : Option (Grid 11) := box36653_1_gram232_leftRows.map Grid.ofRows
private theorem box36653_1_gram232_left_eq : splitChild? row36653Orientation.signs box36653_1_gram232_run0 0 0 0 5 (130282393000512) false = box36653_1_gram232_left := by decide +kernel

private def box36653_1_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram232_run0 0 0 0 5 (130282393000512) true).map Grid.toRows)
private def box36653_1_gram232_right : Option (Grid 11) := box36653_1_gram232_rightRows.map Grid.ofRows
private theorem box36653_1_gram232_right_eq : splitChild? row36653Orientation.signs box36653_1_gram232_run0 0 0 0 5 (130282393000512) true = box36653_1_gram232_right := by decide +kernel

private def box36653_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram232_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_1_gram233_run0 : Option (Grid 11) := box36653_1_gram233_run0Rows.map Grid.ofRows
private theorem box36653_1_gram233_run0_eq : (box36653_1_gram232_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150)) = box36653_1_gram233_run0 := by decide +kernel

private def box36653_1_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram233_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_1_gram233_run8 : Option (Grid 11) := box36653_1_gram233_run8Rows.map Grid.ofRows
private theorem box36653_1_gram233_run8_eq : (box36653_1_gram233_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_1_gram233_run8 := by decide +kernel

private theorem box36653_1_gram233_run : box36653_1_gram232_left.bind (run row36653Orientation.signs 10 0x80535380531053a8a386a6856582318082508150) = box36653_1_gram233_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a386a6856582318082508150 box36653_1_gram233_run0_eq (box36653_1_gram233_run8_eq)

def box36653_1_gram233 : Tree 11 := .close 10 0x80535380531053a8a386a6856582318082508150
private theorem box36653_1_gram233_checked : box36653_1_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram232_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram233_run (by decide +kernel)

private def box36653_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram232_right.bind (run row36653Orientation.signs 8 0x53a8a365a36453805310a6856582318082508150))).map Grid.toRows)
private def box36653_1_gram234_run0 : Option (Grid 11) := box36653_1_gram234_run0Rows.map Grid.ofRows
private theorem box36653_1_gram234_run0_eq : (box36653_1_gram232_right.bind (run row36653Orientation.signs 8 0x53a8a365a36453805310a6856582318082508150)) = box36653_1_gram234_run0 := by decide +kernel

private def box36653_1_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram234_run0.bind (run row36653Orientation.signs 2 0x53a8a365))).map Grid.toRows)
private def box36653_1_gram234_run8 : Option (Grid 11) := box36653_1_gram234_run8Rows.map Grid.ofRows
private theorem box36653_1_gram234_run8_eq : (box36653_1_gram234_run0.bind (run row36653Orientation.signs 2 0x53a8a365)) = box36653_1_gram234_run8 := by decide +kernel

private theorem box36653_1_gram234_run : box36653_1_gram232_right.bind (run row36653Orientation.signs 10 0x53a8a365a36453805310a6856582318082508150) = box36653_1_gram234_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a365a36453805310a6856582318082508150 box36653_1_gram234_run0_eq (box36653_1_gram234_run8_eq)

def box36653_1_gram234 : Tree 11 := .close 10 0x53a8a365a36453805310a6856582318082508150
private theorem box36653_1_gram234_checked : box36653_1_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram232_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram234_run (by decide +kernel)

def box36653_1_gram232 : Tree 11 := .split 1 0x53a8 0 5 (130282393000512) box36653_1_gram233 box36653_1_gram234
private theorem box36653_1_gram232_checked : box36653_1_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram230_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram232_run box36653_1_gram232_left_eq box36653_1_gram232_right_eq box36653_1_gram233_checked box36653_1_gram234_checked

def box36653_1_gram230 : Tree 11 := .split 3 0xa083a3844380 5 8 (-117323378788146) box36653_1_gram231 box36653_1_gram232
private theorem box36653_1_gram230_checked : box36653_1_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram229_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram230_run box36653_1_gram230_left_eq box36653_1_gram230_right_eq box36653_1_gram231_checked box36653_1_gram232_checked

private def box36653_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram229_right.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150))).map Grid.toRows)
private def box36653_1_gram235_run0 : Option (Grid 11) := box36653_1_gram235_run0Rows.map Grid.ofRows
private theorem box36653_1_gram235_run0_eq : (box36653_1_gram229_right.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150)) = box36653_1_gram235_run0 := by decide +kernel

private def box36653_1_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram235_run0.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a8))).map Grid.toRows)
private def box36653_1_gram235_run8 : Option (Grid 11) := box36653_1_gram235_run8Rows.map Grid.ofRows
private theorem box36653_1_gram235_run8_eq : (box36653_1_gram235_run0.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a8)) = box36653_1_gram235_run8 := by decide +kernel

private def box36653_1_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram235_run8.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a3605360826064306520))).map Grid.toRows)
private def box36653_1_gram235_run16 : Option (Grid 11) := box36653_1_gram235_run16Rows.map Grid.ofRows
private theorem box36653_1_gram235_run16_eq : (box36653_1_gram235_run8.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a3605360826064306520)) = box36653_1_gram235_run16 := by decide +kernel

private def box36653_1_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram235_run16.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354))).map Grid.toRows)
private def box36653_1_gram235_run24 : Option (Grid 11) := box36653_1_gram235_run24Rows.map Grid.ofRows
private theorem box36653_1_gram235_run24_eq : (box36653_1_gram235_run16.bind (run row36653Orientation.signs 8 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354)) = box36653_1_gram235_run24 := by decide +kernel

private def box36653_1_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram235_run24.bind (run row36653Orientation.signs 6 0x5462653265a054a042a03260))).map Grid.toRows)
private def box36653_1_gram235_run32 : Option (Grid 11) := box36653_1_gram235_run32Rows.map Grid.ofRows
private theorem box36653_1_gram235_run32_eq : (box36653_1_gram235_run24.bind (run row36653Orientation.signs 6 0x5462653265a054a042a03260)) = box36653_1_gram235_run32 := by decide +kernel

private theorem box36653_1_gram235_run : box36653_1_gram229_right.bind (run row36653Orientation.signs 38 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150) = box36653_1_gram235_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150 box36653_1_gram235_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a8 box36653_1_gram235_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a3605360826064306520 box36653_1_gram235_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354 box36653_1_gram235_run24_eq (box36653_1_gram235_run32_eq))))

def box36653_1_gram235 : Tree 11 := .close 38 0x5462653265a054a042a03260a4506350a25053a84086a685a285a354a054a0836543a36053608260643065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150
private theorem box36653_1_gram235_checked : box36653_1_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram229_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram235_run (by decide +kernel)

def box36653_1_gram229 : Tree 11 := .split 2 0x40512150 0 8 (117323378788146) box36653_1_gram230 box36653_1_gram235
private theorem box36653_1_gram229_checked : box36653_1_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram221_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram229_run box36653_1_gram229_left_eq box36653_1_gram229_right_eq box36653_1_gram230_checked box36653_1_gram235_checked

def box36653_1_gram221 : Tree 11 := .split 0 0x0 0 5 (117323378788146) box36653_1_gram222 box36653_1_gram229
private theorem box36653_1_gram221_checked : box36653_1_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram215_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram221_run box36653_1_gram221_left_eq box36653_1_gram221_right_eq box36653_1_gram222_checked box36653_1_gram229_checked

def box36653_1_gram215 : Tree 11 := .split 1 0xa083 5 8 (-143241407212878) box36653_1_gram216 box36653_1_gram221
private theorem box36653_1_gram215_checked : box36653_1_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram214_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram215_run box36653_1_gram215_left_eq box36653_1_gram215_right_eq box36653_1_gram216_checked box36653_1_gram221_checked

private def box36653_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram214_right.bind (run row36653Orientation.signs 5 0x43804083326060838130))).map Grid.toRows)
private def box36653_1_gram236_run0 : Option (Grid 11) := box36653_1_gram236_run0Rows.map Grid.ofRows
private theorem box36653_1_gram236_run0_eq : (box36653_1_gram214_right.bind (run row36653Orientation.signs 5 0x43804083326060838130)) = box36653_1_gram236_run0 := by decide +kernel

private theorem box36653_1_gram236_run : box36653_1_gram214_right.bind (run row36653Orientation.signs 5 0x43804083326060838130) = box36653_1_gram236_run0 :=
  box36653_1_gram236_run0_eq

private def box36653_1_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram236_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram236_left : Option (Grid 11) := box36653_1_gram236_leftRows.map Grid.ofRows
private theorem box36653_1_gram236_left_eq : splitChild? row36653Orientation.signs box36653_1_gram236_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram236_left := by decide +kernel

private def box36653_1_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram236_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram236_right : Option (Grid 11) := box36653_1_gram236_rightRows.map Grid.ofRows
private theorem box36653_1_gram236_right_eq : splitChild? row36653Orientation.signs box36653_1_gram236_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram236_right := by decide +kernel

private def box36653_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram236_left.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210421082a581a5a6854085536260526580))).map Grid.toRows)
private def box36653_1_gram237_run0 : Option (Grid 11) := box36653_1_gram237_run0Rows.map Grid.ofRows
private theorem box36653_1_gram237_run0_eq : (box36653_1_gram236_left.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210421082a581a5a6854085536260526580)) = box36653_1_gram237_run0 := by decide +kernel

private def box36653_1_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run0.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210))).map Grid.toRows)
private def box36653_1_gram237_run8 : Option (Grid 11) := box36653_1_gram237_run8Rows.map Grid.ofRows
private theorem box36653_1_gram237_run8_eq : (box36653_1_gram237_run0.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210)) = box36653_1_gram237_run8 := by decide +kernel

private def box36653_1_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run8.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a285))).map Grid.toRows)
private def box36653_1_gram237_run16 : Option (Grid 11) := box36653_1_gram237_run16Rows.map Grid.ofRows
private theorem box36653_1_gram237_run16_eq : (box36653_1_gram237_run8.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a285)) = box36653_1_gram237_run16 := by decide +kernel

private def box36653_1_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run16.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a84286))).map Grid.toRows)
private def box36653_1_gram237_run24 : Option (Grid 11) := box36653_1_gram237_run24Rows.map Grid.ofRows
private theorem box36653_1_gram237_run24_eq : (box36653_1_gram237_run16.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a84286)) = box36653_1_gram237_run24 := by decide +kernel

private def box36653_1_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run24.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a163))).map Grid.toRows)
private def box36653_1_gram237_run32 : Option (Grid 11) := box36653_1_gram237_run32Rows.map Grid.ofRows
private theorem box36653_1_gram237_run32_eq : (box36653_1_gram237_run24.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a163)) = box36653_1_gram237_run32 := by decide +kernel

private def box36653_1_gram237_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run32.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160))).map Grid.toRows)
private def box36653_1_gram237_run40 : Option (Grid 11) := box36653_1_gram237_run40Rows.map Grid.ofRows
private theorem box36653_1_gram237_run40_eq : (box36653_1_gram237_run32.bind (run row36653Orientation.signs 8 0x531053a831a5a154a18381535062a3518531653154313160)) = box36653_1_gram237_run40 := by decide +kernel

private def box36653_1_gram237_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram237_run40.bind (run row36653Orientation.signs 4 0x531053a831a5a154))).map Grid.toRows)
private def box36653_1_gram237_run48 : Option (Grid 11) := box36653_1_gram237_run48Rows.map Grid.ofRows
private theorem box36653_1_gram237_run48_eq : (box36653_1_gram237_run40.bind (run row36653Orientation.signs 4 0x531053a831a5a154)) = box36653_1_gram237_run48 := by decide +kernel

private theorem box36653_1_gram237_run : box36653_1_gram236_left.bind (run row36653Orientation.signs 52 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210421082a581a5a6854085536260526580) = box36653_1_gram237_run48 :=
  run_from_eq row36653Orientation.signs 8 44 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210421082a581a5a6854085536260526580 box36653_1_gram237_run0_eq (run_from_eq row36653Orientation.signs 8 36 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210 box36653_1_gram237_run8_eq (run_from_eq row36653Orientation.signs 8 28 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a285 box36653_1_gram237_run16_eq (run_from_eq row36653Orientation.signs 8 20 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a84286 box36653_1_gram237_run24_eq (run_from_eq row36653Orientation.signs 8 12 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a163 box36653_1_gram237_run32_eq (run_from_eq row36653Orientation.signs 8 4 0x531053a831a5a154a18381535062a3518531653154313160 box36653_1_gram237_run40_eq (box36653_1_gram237_run48_eq))))))

def box36653_1_gram237 : Tree 11 := .close 52 0x531053a831a5a154a18381535062a3518531653154313160532053a832a86184a354a254a154a16381536052653154313160821053a8428661848152a3426431316082104286a28561848152438053603260643061208210421082a581a5a6854085536260526580
private theorem box36653_1_gram237_checked : box36653_1_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram236_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram237_run (by decide +kernel)

private theorem box36653_1_gram238_run : box36653_1_gram236_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram236_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram236_right

private def box36653_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram236_right 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram238_left : Option (Grid 11) := box36653_1_gram238_leftRows.map Grid.ofRows
private theorem box36653_1_gram238_left_eq : splitChild? row36653Orientation.signs box36653_1_gram236_right 0 0 0 5 (117323378788146) false = box36653_1_gram238_left := by decide +kernel

private def box36653_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram236_right 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram238_right : Option (Grid 11) := box36653_1_gram238_rightRows.map Grid.ofRows
private theorem box36653_1_gram238_right_eq : splitChild? row36653Orientation.signs box36653_1_gram236_right 0 0 0 5 (117323378788146) true = box36653_1_gram238_right := by decide +kernel

private def box36653_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram238_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram239_run0 : Option (Grid 11) := box36653_1_gram239_run0Rows.map Grid.ofRows
private theorem box36653_1_gram239_run0_eq : (box36653_1_gram238_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram239_run0 := by decide +kernel

private theorem box36653_1_gram239_run : box36653_1_gram238_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram239_run0 :=
  box36653_1_gram239_run0_eq

private def box36653_1_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram239_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram239_left : Option (Grid 11) := box36653_1_gram239_leftRows.map Grid.ofRows
private theorem box36653_1_gram239_left_eq : splitChild? row36653Orientation.signs box36653_1_gram239_run0 0 0 0 8 (169159435637610) false = box36653_1_gram239_left := by decide +kernel

private def box36653_1_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram239_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram239_right : Option (Grid 11) := box36653_1_gram239_rightRows.map Grid.ofRows
private theorem box36653_1_gram239_right_eq : splitChild? row36653Orientation.signs box36653_1_gram239_run0 0 0 0 8 (169159435637610) true = box36653_1_gram239_right := by decide +kernel

private def box36653_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram239_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a285a3545431536054105310821053a8a384438031808150))).map Grid.toRows)
private def box36653_1_gram240_run0 : Option (Grid 11) := box36653_1_gram240_run0Rows.map Grid.ofRows
private theorem box36653_1_gram240_run0_eq : (box36653_1_gram239_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a285a3545431536054105310821053a8a384438031808150)) = box36653_1_gram240_run0 := by decide +kernel

private def box36653_1_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram240_run0.bind (run row36653Orientation.signs 8 0x3250532053a832a8a285a35454315360))).map Grid.toRows)
private def box36653_1_gram240_run8 : Option (Grid 11) := box36653_1_gram240_run8Rows.map Grid.ofRows
private theorem box36653_1_gram240_run8_eq : (box36653_1_gram240_run0.bind (run row36653Orientation.signs 8 0x3250532053a832a8a285a35454315360)) = box36653_1_gram240_run8 := by decide +kernel

private theorem box36653_1_gram240_run : box36653_1_gram239_left.bind (run row36653Orientation.signs 16 0x3250532053a832a8a285a3545431536054105310821053a8a384438031808150) = box36653_1_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x3250532053a832a8a285a3545431536054105310821053a8a384438031808150 box36653_1_gram240_run0_eq (box36653_1_gram240_run8_eq)

def box36653_1_gram240 : Tree 11 := .close 16 0x3250532053a832a8a285a3545431536054105310821053a8a384438031808150
private theorem box36653_1_gram240_checked : box36653_1_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram240_run (by decide +kernel)

private def box36653_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram239_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360541053108210421053a84286a28540833180815081308210))).map Grid.toRows)
private def box36653_1_gram241_run0 : Option (Grid 11) := box36653_1_gram241_run0Rows.map Grid.ofRows
private theorem box36653_1_gram241_run0_eq : (box36653_1_gram239_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360541053108210421053a84286a28540833180815081308210)) = box36653_1_gram241_run0 := by decide +kernel

private def box36653_1_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram241_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410531082104210))).map Grid.toRows)
private def box36653_1_gram241_run8 : Option (Grid 11) := box36653_1_gram241_run8Rows.map Grid.ofRows
private theorem box36653_1_gram241_run8_eq : (box36653_1_gram241_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410531082104210)) = box36653_1_gram241_run8 := by decide +kernel

private def box36653_1_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram241_run8.bind (run row36653Orientation.signs 3 0x532053a832a8))).map Grid.toRows)
private def box36653_1_gram241_run16 : Option (Grid 11) := box36653_1_gram241_run16Rows.map Grid.ofRows
private theorem box36653_1_gram241_run16_eq : (box36653_1_gram241_run8.bind (run row36653Orientation.signs 3 0x532053a832a8)) = box36653_1_gram241_run16 := by decide +kernel

private theorem box36653_1_gram241_run : box36653_1_gram239_right.bind (run row36653Orientation.signs 19 0x532053a832a8a354a34243805360541053108210421053a84286a28540833180815081308210) = box36653_1_gram241_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x532053a832a8a354a34243805360541053108210421053a84286a28540833180815081308210 box36653_1_gram241_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a832a8a354a342438053605410531082104210 box36653_1_gram241_run8_eq (box36653_1_gram241_run16_eq))

def box36653_1_gram241 : Tree 11 := .close 19 0x532053a832a8a354a34243805360541053108210421053a84286a28540833180815081308210
private theorem box36653_1_gram241_checked : box36653_1_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram239_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram241_run (by decide +kernel)

def box36653_1_gram239 : Tree 11 := .split 1 0x2150 0 8 (169159435637610) box36653_1_gram240 box36653_1_gram241
private theorem box36653_1_gram239_checked : box36653_1_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram238_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram239_run box36653_1_gram239_left_eq box36653_1_gram239_right_eq box36653_1_gram240_checked box36653_1_gram241_checked

private def box36653_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram238_right.bind (run row36653Orientation.signs 8 0x61846430612060524051658081502150))).map Grid.toRows)
private def box36653_1_gram242_run0 : Option (Grid 11) := box36653_1_gram242_run0Rows.map Grid.ofRows
private theorem box36653_1_gram242_run0_eq : (box36653_1_gram238_right.bind (run row36653Orientation.signs 8 0x61846430612060524051658081502150)) = box36653_1_gram242_run0 := by decide +kernel

private theorem box36653_1_gram242_run : box36653_1_gram238_right.bind (run row36653Orientation.signs 8 0x61846430612060524051658081502150) = box36653_1_gram242_run0 :=
  box36653_1_gram242_run0_eq

private def box36653_1_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram242_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram242_left : Option (Grid 11) := box36653_1_gram242_leftRows.map Grid.ofRows
private theorem box36653_1_gram242_left_eq : splitChild? row36653Orientation.signs box36653_1_gram242_run0 0 0 0 8 (169159435637610) false = box36653_1_gram242_left := by decide +kernel

private def box36653_1_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram242_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram242_right : Option (Grid 11) := box36653_1_gram242_rightRows.map Grid.ofRows
private theorem box36653_1_gram242_right_eq : splitChild? row36653Orientation.signs box36653_1_gram242_run0 0 0 0 8 (169159435637610) true = box36653_1_gram242_right := by decide +kernel

private def box36653_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram242_left.bind (run row36653Orientation.signs 8 0x546065205410408640636052643165a86184a643438031808150))).map Grid.toRows)
private def box36653_1_gram243_run0 : Option (Grid 11) := box36653_1_gram243_run0Rows.map Grid.ofRows
private theorem box36653_1_gram243_run0_eq : (box36653_1_gram242_left.bind (run row36653Orientation.signs 8 0x546065205410408640636052643165a86184a643438031808150)) = box36653_1_gram243_run0 := by decide +kernel

private def box36653_1_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram243_run0.bind (run row36653Orientation.signs 5 0x54606520541040864063))).map Grid.toRows)
private def box36653_1_gram243_run8 : Option (Grid 11) := box36653_1_gram243_run8Rows.map Grid.ofRows
private theorem box36653_1_gram243_run8_eq : (box36653_1_gram243_run0.bind (run row36653Orientation.signs 5 0x54606520541040864063)) = box36653_1_gram243_run8 := by decide +kernel

private theorem box36653_1_gram243_run : box36653_1_gram242_left.bind (run row36653Orientation.signs 13 0x546065205410408640636052643165a86184a643438031808150) = box36653_1_gram243_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x546065205410408640636052643165a86184a643438031808150 box36653_1_gram243_run0_eq (box36653_1_gram243_run8_eq)

def box36653_1_gram243 : Tree 11 := .close 13 0x546065205410408640636052643165a86184a643438031808150
private theorem box36653_1_gram243_checked : box36653_1_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram242_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram243_run (by decide +kernel)

private def box36653_1_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram242_right.bind (run row36653Orientation.signs 8 0x6431436031606120618440636052643165804380318081508130))).map Grid.toRows)
private def box36653_1_gram244_run0 : Option (Grid 11) := box36653_1_gram244_run0Rows.map Grid.ofRows
private theorem box36653_1_gram244_run0_eq : (box36653_1_gram242_right.bind (run row36653Orientation.signs 8 0x6431436031606120618440636052643165804380318081508130)) = box36653_1_gram244_run0 := by decide +kernel

private def box36653_1_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram244_run0.bind (run row36653Orientation.signs 5 0x64314360316061206184))).map Grid.toRows)
private def box36653_1_gram244_run8 : Option (Grid 11) := box36653_1_gram244_run8Rows.map Grid.ofRows
private theorem box36653_1_gram244_run8_eq : (box36653_1_gram244_run0.bind (run row36653Orientation.signs 5 0x64314360316061206184)) = box36653_1_gram244_run8 := by decide +kernel

private theorem box36653_1_gram244_run : box36653_1_gram242_right.bind (run row36653Orientation.signs 13 0x6431436031606120618440636052643165804380318081508130) = box36653_1_gram244_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6431436031606120618440636052643165804380318081508130 box36653_1_gram244_run0_eq (box36653_1_gram244_run8_eq)

def box36653_1_gram244 : Tree 11 := .close 13 0x6431436031606120618440636052643165804380318081508130
private theorem box36653_1_gram244_checked : box36653_1_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram242_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram244_run (by decide +kernel)

def box36653_1_gram242 : Tree 11 := .split 8 0x61846430612060524051658081502150 0 8 (169159435637610) box36653_1_gram243 box36653_1_gram244
private theorem box36653_1_gram242_checked : box36653_1_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram238_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram242_run box36653_1_gram242_left_eq box36653_1_gram242_right_eq box36653_1_gram243_checked box36653_1_gram244_checked

def box36653_1_gram238 : Tree 11 := .split 0 0x0 0 5 (117323378788146) box36653_1_gram239 box36653_1_gram242
private theorem box36653_1_gram238_checked : box36653_1_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram238_run box36653_1_gram238_left_eq box36653_1_gram238_right_eq box36653_1_gram239_checked box36653_1_gram242_checked

def box36653_1_gram236 : Tree 11 := .split 5 0x43804083326060838130 5 8 (-143241407212878) box36653_1_gram237 box36653_1_gram238
private theorem box36653_1_gram236_checked : box36653_1_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram236_run box36653_1_gram236_left_eq box36653_1_gram236_right_eq box36653_1_gram237_checked box36653_1_gram238_checked

def box36653_1_gram214 : Tree 11 := .split 1 0x2150 0 8 (143241407212878) box36653_1_gram215 box36653_1_gram236
private theorem box36653_1_gram214_checked : box36653_1_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram213_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram214_run box36653_1_gram214_left_eq box36653_1_gram214_right_eq box36653_1_gram215_checked box36653_1_gram236_checked

private def box36653_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram213_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_1_gram245_run0 : Option (Grid 11) := box36653_1_gram245_run0Rows.map Grid.ofRows
private theorem box36653_1_gram245_run0_eq : (box36653_1_gram213_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_1_gram245_run0 := by decide +kernel

private theorem box36653_1_gram245_run : box36653_1_gram213_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_1_gram245_run0 :=
  box36653_1_gram245_run0_eq

private def box36653_1_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram245_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram245_left : Option (Grid 11) := box36653_1_gram245_leftRows.map Grid.ofRows
private theorem box36653_1_gram245_left_eq : splitChild? row36653Orientation.signs box36653_1_gram245_run0 0 0 0 8 (143241407212878) false = box36653_1_gram245_left := by decide +kernel

private def box36653_1_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram245_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram245_right : Option (Grid 11) := box36653_1_gram245_rightRows.map Grid.ofRows
private theorem box36653_1_gram245_right_eq : splitChild? row36653Orientation.signs box36653_1_gram245_run0 0 0 0 8 (143241407212878) true = box36653_1_gram245_right := by decide +kernel

private theorem box36653_1_gram246_run : box36653_1_gram245_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram245_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram245_left

private def box36653_1_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram245_left 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram246_left : Option (Grid 11) := box36653_1_gram246_leftRows.map Grid.ofRows
private theorem box36653_1_gram246_left_eq : splitChild? row36653Orientation.signs box36653_1_gram245_left 0 0 5 8 (-143241407212878) false = box36653_1_gram246_left := by decide +kernel

private def box36653_1_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram245_left 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram246_right : Option (Grid 11) := box36653_1_gram246_rightRows.map Grid.ofRows
private theorem box36653_1_gram246_right_eq : splitChild? row36653Orientation.signs box36653_1_gram245_left 0 0 5 8 (-143241407212878) true = box36653_1_gram246_right := by decide +kernel

private def box36653_1_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram246_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_1_gram247_run0 : Option (Grid 11) := box36653_1_gram247_run0Rows.map Grid.ofRows
private theorem box36653_1_gram247_run0_eq : (box36653_1_gram246_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480)) = box36653_1_gram247_run0 := by decide +kernel

private def box36653_1_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram247_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643))).map Grid.toRows)
private def box36653_1_gram247_run8 : Option (Grid 11) := box36653_1_gram247_run8Rows.map Grid.ofRows
private theorem box36653_1_gram247_run8_eq : (box36653_1_gram247_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643)) = box36653_1_gram247_run8 := by decide +kernel

private def box36653_1_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram247_run8.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_1_gram247_run16 : Option (Grid 11) := box36653_1_gram247_run16Rows.map Grid.ofRows
private theorem box36653_1_gram247_run16_eq : (box36653_1_gram247_run8.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_1_gram247_run16 := by decide +kernel

private theorem box36653_1_gram247_run : box36653_1_gram246_left.bind (run row36653Orientation.signs 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480) = box36653_1_gram247_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480 box36653_1_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086506260526430652065a8a643 box36653_1_gram247_run8_eq (box36653_1_gram247_run16_eq))

def box36653_1_gram247 : Tree 11 := .close 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480
private theorem box36653_1_gram247_checked : box36653_1_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram246_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram247_run (by decide +kernel)

private def box36653_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram246_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_1_gram248_run0 : Option (Grid 11) := box36653_1_gram248_run0Rows.map Grid.ofRows
private theorem box36653_1_gram248_run0_eq : (box36653_1_gram246_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_1_gram248_run0 := by decide +kernel

private theorem box36653_1_gram248_run : box36653_1_gram246_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_1_gram248_run0 :=
  box36653_1_gram248_run0_eq

private def box36653_1_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram248_run0 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram248_left : Option (Grid 11) := box36653_1_gram248_leftRows.map Grid.ofRows
private theorem box36653_1_gram248_left_eq : splitChild? row36653Orientation.signs box36653_1_gram248_run0 0 0 0 5 (169159435637610) false = box36653_1_gram248_left := by decide +kernel

private def box36653_1_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram248_run0 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram248_right : Option (Grid 11) := box36653_1_gram248_rightRows.map Grid.ofRows
private theorem box36653_1_gram248_right_eq : splitChild? row36653Orientation.signs box36653_1_gram248_run0 0 0 0 5 (169159435637610) true = box36653_1_gram248_right := by decide +kernel

private def box36653_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram248_left.bind (run row36653Orientation.signs 3 0xa05240512150))).map Grid.toRows)
private def box36653_1_gram249_run0 : Option (Grid 11) := box36653_1_gram249_run0Rows.map Grid.ofRows
private theorem box36653_1_gram249_run0_eq : (box36653_1_gram248_left.bind (run row36653Orientation.signs 3 0xa05240512150)) = box36653_1_gram249_run0 := by decide +kernel

private theorem box36653_1_gram249_run : box36653_1_gram248_left.bind (run row36653Orientation.signs 3 0xa05240512150) = box36653_1_gram249_run0 :=
  box36653_1_gram249_run0_eq

private def box36653_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram249_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram249_left : Option (Grid 11) := box36653_1_gram249_leftRows.map Grid.ofRows
private theorem box36653_1_gram249_left_eq : splitChild? row36653Orientation.signs box36653_1_gram249_run0 0 0 0 8 (117323378788146) false = box36653_1_gram249_left := by decide +kernel

private def box36653_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram249_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram249_right : Option (Grid 11) := box36653_1_gram249_rightRows.map Grid.ofRows
private theorem box36653_1_gram249_right_eq : splitChild? row36653Orientation.signs box36653_1_gram249_run0 0 0 0 8 (117323378788146) true = box36653_1_gram249_right := by decide +kernel

private def box36653_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram249_left.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8a6434051548043805310405154803180))).map Grid.toRows)
private def box36653_1_gram250_run0 : Option (Grid 11) := box36653_1_gram250_run0Rows.map Grid.ofRows
private theorem box36653_1_gram250_run0_eq : (box36653_1_gram249_left.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8a6434051548043805310405154803180)) = box36653_1_gram250_run0 := by decide +kernel

private def box36653_1_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram250_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8))).map Grid.toRows)
private def box36653_1_gram250_run8 : Option (Grid 11) := box36653_1_gram250_run8Rows.map Grid.ofRows
private theorem box36653_1_gram250_run8_eq : (box36653_1_gram250_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8)) = box36653_1_gram250_run8 := by decide +kernel

private def box36653_1_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram250_run8.bind (run row36653Orientation.signs 8 0x6052652065a8a083a643605243806520))).map Grid.toRows)
private def box36653_1_gram250_run16 : Option (Grid 11) := box36653_1_gram250_run16Rows.map Grid.ofRows
private theorem box36653_1_gram250_run16_eq : (box36653_1_gram250_run8.bind (run row36653Orientation.signs 8 0x6052652065a8a083a643605243806520)) = box36653_1_gram250_run16 := by decide +kernel

private theorem box36653_1_gram250_run : box36653_1_gram249_left.bind (run row36653Orientation.signs 24 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8a6434051548043805310405154803180) = box36653_1_gram250_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8a6434051548043805310405154803180 box36653_1_gram250_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8 box36653_1_gram250_run8_eq (box36653_1_gram250_run16_eq))

private def box36653_1_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram250_run16 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram250_left : Option (Grid 11) := box36653_1_gram250_leftRows.map Grid.ofRows
private theorem box36653_1_gram250_left_eq : splitChild? row36653Orientation.signs box36653_1_gram250_run16 0 0 5 8 (-117323378788146) false = box36653_1_gram250_left := by decide +kernel

private def box36653_1_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram250_run16 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram250_right : Option (Grid 11) := box36653_1_gram250_rightRows.map Grid.ofRows
private theorem box36653_1_gram250_right_eq : splitChild? row36653Orientation.signs box36653_1_gram250_run16 0 0 5 8 (-117323378788146) true = box36653_1_gram250_right := by decide +kernel

private def box36653_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram250_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085))).map Grid.toRows)
private def box36653_1_gram251_run0 : Option (Grid 11) := box36653_1_gram251_run0Rows.map Grid.ofRows
private theorem box36653_1_gram251_run0_eq : (box36653_1_gram250_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085)) = box36653_1_gram251_run0 := by decide +kernel

private theorem box36653_1_gram251_run : box36653_1_gram250_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085) = box36653_1_gram251_run0 :=
  box36653_1_gram251_run0_eq

def box36653_1_gram251 : Tree 11 := .close 6 0x408640636052643065a84085
private theorem box36653_1_gram251_checked : box36653_1_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram250_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram251_run (by decide +kernel)

private def box36653_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram250_right.bind (run row36653Orientation.signs 8 0x5460652065106410541040866084406361436052405165316431543143803160541053a840a6a68561845360815064306120))).map Grid.toRows)
private def box36653_1_gram252_run0 : Option (Grid 11) := box36653_1_gram252_run0Rows.map Grid.ofRows
private theorem box36653_1_gram252_run0_eq : (box36653_1_gram250_right.bind (run row36653Orientation.signs 8 0x5460652065106410541040866084406361436052405165316431543143803160541053a840a6a68561845360815064306120)) = box36653_1_gram252_run0 := by decide +kernel

private def box36653_1_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram252_run0.bind (run row36653Orientation.signs 8 0x54606520651064105410408660844063614360524051653164315431438031605410))).map Grid.toRows)
private def box36653_1_gram252_run8 : Option (Grid 11) := box36653_1_gram252_run8Rows.map Grid.ofRows
private theorem box36653_1_gram252_run8_eq : (box36653_1_gram252_run0.bind (run row36653Orientation.signs 8 0x54606520651064105410408660844063614360524051653164315431438031605410)) = box36653_1_gram252_run8 := by decide +kernel

private def box36653_1_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram252_run8.bind (run row36653Orientation.signs 8 0x546065206510641054104086608440636143))).map Grid.toRows)
private def box36653_1_gram252_run16 : Option (Grid 11) := box36653_1_gram252_run16Rows.map Grid.ofRows
private theorem box36653_1_gram252_run16_eq : (box36653_1_gram252_run8.bind (run row36653Orientation.signs 8 0x546065206510641054104086608440636143)) = box36653_1_gram252_run16 := by decide +kernel

private def box36653_1_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram252_run16.bind (run row36653Orientation.signs 1 0x5460))).map Grid.toRows)
private def box36653_1_gram252_run24 : Option (Grid 11) := box36653_1_gram252_run24Rows.map Grid.ofRows
private theorem box36653_1_gram252_run24_eq : (box36653_1_gram252_run16.bind (run row36653Orientation.signs 1 0x5460)) = box36653_1_gram252_run24 := by decide +kernel

private theorem box36653_1_gram252_run : box36653_1_gram250_right.bind (run row36653Orientation.signs 25 0x5460652065106410541040866084406361436052405165316431543143803160541053a840a6a68561845360815064306120) = box36653_1_gram252_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5460652065106410541040866084406361436052405165316431543143803160541053a840a6a68561845360815064306120 box36653_1_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x54606520651064105410408660844063614360524051653164315431438031605410 box36653_1_gram252_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x546065206510641054104086608440636143 box36653_1_gram252_run16_eq (box36653_1_gram252_run24_eq)))

def box36653_1_gram252 : Tree 11 := .close 25 0x5460652065106410541040866084406361436052405165316431543143803160541053a840a6a68561845360815064306120
private theorem box36653_1_gram252_checked : box36653_1_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram250_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram252_run (by decide +kernel)

def box36653_1_gram250 : Tree 11 := .split 24 0x6052652065a8a083a64360524380652065a8a384a643605240515480438065a8a6434051548043805310405154803180 5 8 (-117323378788146) box36653_1_gram251 box36653_1_gram252
private theorem box36653_1_gram250_checked : box36653_1_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram249_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram250_run box36653_1_gram250_left_eq box36653_1_gram250_right_eq box36653_1_gram251_checked box36653_1_gram252_checked

private def box36653_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram249_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a6436052438065a84083a6434380))).map Grid.toRows)
private def box36653_1_gram253_run0 : Option (Grid 11) := box36653_1_gram253_run0Rows.map Grid.ofRows
private theorem box36653_1_gram253_run0_eq : (box36653_1_gram249_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a6436052438065a84083a6434380)) = box36653_1_gram253_run0 := by decide +kernel

private def box36653_1_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram253_run0.bind (run row36653Orientation.signs 5 0x40864063605264306520))).map Grid.toRows)
private def box36653_1_gram253_run8 : Option (Grid 11) := box36653_1_gram253_run8Rows.map Grid.ofRows
private theorem box36653_1_gram253_run8_eq : (box36653_1_gram253_run0.bind (run row36653Orientation.signs 5 0x40864063605264306520)) = box36653_1_gram253_run8 := by decide +kernel

private theorem box36653_1_gram253_run : box36653_1_gram249_right.bind (run row36653Orientation.signs 13 0x4086406360526430652065a8a6436052438065a84083a6434380) = box36653_1_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4086406360526430652065a8a6436052438065a84083a6434380 box36653_1_gram253_run0_eq (box36653_1_gram253_run8_eq)

def box36653_1_gram253 : Tree 11 := .close 13 0x4086406360526430652065a8a6436052438065a84083a6434380
private theorem box36653_1_gram253_checked : box36653_1_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram249_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram253_run (by decide +kernel)

def box36653_1_gram249 : Tree 11 := .split 3 0xa05240512150 0 8 (117323378788146) box36653_1_gram250 box36653_1_gram253
private theorem box36653_1_gram249_checked : box36653_1_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram248_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram249_run box36653_1_gram249_left_eq box36653_1_gram249_right_eq box36653_1_gram250_checked box36653_1_gram253_checked

private def box36653_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram248_right.bind (run row36653Orientation.signs 6 0x405154804051548040515480))).map Grid.toRows)
private def box36653_1_gram254_run0 : Option (Grid 11) := box36653_1_gram254_run0Rows.map Grid.ofRows
private theorem box36653_1_gram254_run0_eq : (box36653_1_gram248_right.bind (run row36653Orientation.signs 6 0x405154804051548040515480)) = box36653_1_gram254_run0 := by decide +kernel

private theorem box36653_1_gram254_run : box36653_1_gram248_right.bind (run row36653Orientation.signs 6 0x405154804051548040515480) = box36653_1_gram254_run0 :=
  box36653_1_gram254_run0_eq

private def box36653_1_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram254_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram254_left : Option (Grid 11) := box36653_1_gram254_leftRows.map Grid.ofRows
private theorem box36653_1_gram254_left_eq : splitChild? row36653Orientation.signs box36653_1_gram254_run0 0 0 0 8 (117323378788146) false = box36653_1_gram254_left := by decide +kernel

private def box36653_1_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram254_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram254_right : Option (Grid 11) := box36653_1_gram254_rightRows.map Grid.ofRows
private theorem box36653_1_gram254_right_eq : splitChild? row36653Orientation.signs box36653_1_gram254_run0 0 0 0 8 (117323378788146) true = box36653_1_gram254_right := by decide +kernel

private def box36653_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram254_left.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a643605240515480438065a8a643405154804380))).map Grid.toRows)
private def box36653_1_gram255_run0 : Option (Grid 11) := box36653_1_gram255_run0Rows.map Grid.ofRows
private theorem box36653_1_gram255_run0_eq : (box36653_1_gram254_left.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a643605240515480438065a8a643405154804380)) = box36653_1_gram255_run0 := by decide +kernel

private def box36653_1_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram255_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a6436052))).map Grid.toRows)
private def box36653_1_gram255_run8 : Option (Grid 11) := box36653_1_gram255_run8Rows.map Grid.ofRows
private theorem box36653_1_gram255_run8_eq : (box36653_1_gram255_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a6436052)) = box36653_1_gram255_run8 := by decide +kernel

private def box36653_1_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram255_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a643))).map Grid.toRows)
private def box36653_1_gram255_run16 : Option (Grid 11) := box36653_1_gram255_run16Rows.map Grid.ofRows
private theorem box36653_1_gram255_run16_eq : (box36653_1_gram255_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a643)) = box36653_1_gram255_run16 := by decide +kernel

private def box36653_1_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram255_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384))).map Grid.toRows)
private def box36653_1_gram255_run24 : Option (Grid 11) := box36653_1_gram255_run24Rows.map Grid.ofRows
private theorem box36653_1_gram255_run24_eq : (box36653_1_gram255_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384)) = box36653_1_gram255_run24 := by decide +kernel

private def box36653_1_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram255_run24.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685))).map Grid.toRows)
private def box36653_1_gram255_run32 : Option (Grid 11) := box36653_1_gram255_run32Rows.map Grid.ofRows
private theorem box36653_1_gram255_run32_eq : (box36653_1_gram255_run24.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a685)) = box36653_1_gram255_run32 := by decide +kernel

private def box36653_1_gram255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram255_run32.bind (run row36653Orientation.signs 5 0x40866084406360524051))).map Grid.toRows)
private def box36653_1_gram255_run40 : Option (Grid 11) := box36653_1_gram255_run40Rows.map Grid.ofRows
private theorem box36653_1_gram255_run40_eq : (box36653_1_gram255_run32.bind (run row36653Orientation.signs 5 0x40866084406360524051)) = box36653_1_gram255_run40 := by decide +kernel

private theorem box36653_1_gram255_run : box36653_1_gram254_left.bind (run row36653Orientation.signs 45 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a643605240515480438065a8a643405154804380) = box36653_1_gram255_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a643605240515480438065a8a643405154804380 box36653_1_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a6436052 box36653_1_gram255_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a643 box36653_1_gram255_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384 box36653_1_gram255_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x408660844063605240516480438064306520541065a840a6a685 box36653_1_gram255_run32_eq (box36653_1_gram255_run40_eq)))))

def box36653_1_gram255 : Tree 11 := .close 45 0x408660844063605240516480438064306520541065a840a6a685a084a083a64360524380652065a8a384a6436052405154804380652065a8a6436052405154804380652065a8a643605240515480438065a8a643405154804380
private theorem box36653_1_gram255_checked : box36653_1_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram255_run (by decide +kernel)

private def box36653_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram254_right.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a3544063a64360524051438032606520541053104085605240516580548031808150))).map Grid.toRows)
private def box36653_1_gram256_run0 : Option (Grid 11) := box36653_1_gram256_run0Rows.map Grid.ofRows
private theorem box36653_1_gram256_run0_eq : (box36653_1_gram254_right.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a3544063a64360524051438032606520541053104085605240516580548031808150)) = box36653_1_gram256_run0 := by decide +kernel

private def box36653_1_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram256_run0.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a3544063a643605240514380326065205410))).map Grid.toRows)
private def box36653_1_gram256_run8 : Option (Grid 11) := box36653_1_gram256_run8Rows.map Grid.ofRows
private theorem box36653_1_gram256_run8_eq : (box36653_1_gram256_run0.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a3544063a643605240514380326065205410)) = box36653_1_gram256_run8 := by decide +kernel

private def box36653_1_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram256_run8.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a354))).map Grid.toRows)
private def box36653_1_gram256_run16 : Option (Grid 11) := box36653_1_gram256_run16Rows.map Grid.ofRows
private theorem box36653_1_gram256_run16_eq : (box36653_1_gram256_run8.bind (run row36653Orientation.signs 8 0x1054546340635362506260526520541065a853a8a354)) = box36653_1_gram256_run16 := by decide +kernel

private def box36653_1_gram256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram256_run16.bind (run row36653Orientation.signs 3 0x105454634063))).map Grid.toRows)
private def box36653_1_gram256_run24 : Option (Grid 11) := box36653_1_gram256_run24Rows.map Grid.ofRows
private theorem box36653_1_gram256_run24_eq : (box36653_1_gram256_run16.bind (run row36653Orientation.signs 3 0x105454634063)) = box36653_1_gram256_run24 := by decide +kernel

private theorem box36653_1_gram256_run : box36653_1_gram254_right.bind (run row36653Orientation.signs 27 0x1054546340635362506260526520541065a853a8a3544063a64360524051438032606520541053104085605240516580548031808150) = box36653_1_gram256_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x1054546340635362506260526520541065a853a8a3544063a64360524051438032606520541053104085605240516580548031808150 box36653_1_gram256_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x1054546340635362506260526520541065a853a8a3544063a643605240514380326065205410 box36653_1_gram256_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x1054546340635362506260526520541065a853a8a354 box36653_1_gram256_run16_eq (box36653_1_gram256_run24_eq)))

def box36653_1_gram256 : Tree 11 := .close 27 0x1054546340635362506260526520541065a853a8a3544063a64360524051438032606520541053104085605240516580548031808150
private theorem box36653_1_gram256_checked : box36653_1_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram254_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram256_run (by decide +kernel)

def box36653_1_gram254 : Tree 11 := .split 6 0x405154804051548040515480 0 8 (117323378788146) box36653_1_gram255 box36653_1_gram256
private theorem box36653_1_gram254_checked : box36653_1_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram248_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram254_run box36653_1_gram254_left_eq box36653_1_gram254_right_eq box36653_1_gram255_checked box36653_1_gram256_checked

def box36653_1_gram248 : Tree 11 := .split 1 0xa285 0 5 (169159435637610) box36653_1_gram249 box36653_1_gram254
private theorem box36653_1_gram248_checked : box36653_1_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram248_run box36653_1_gram248_left_eq box36653_1_gram248_right_eq box36653_1_gram249_checked box36653_1_gram254_checked

def box36653_1_gram246 : Tree 11 := .split 0 0x0 5 8 (-143241407212878) box36653_1_gram247 box36653_1_gram248
private theorem box36653_1_gram246_checked : box36653_1_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram245_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram246_run box36653_1_gram246_left_eq box36653_1_gram246_right_eq box36653_1_gram247_checked box36653_1_gram248_checked

private def box36653_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram245_right.bind (run row36653Orientation.signs 8 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052405143803160652061205410618440636052438064306520406360524051438065205410408560524051658054808130))).map Grid.toRows)
private def box36653_1_gram257_run0 : Option (Grid 11) := box36653_1_gram257_run0Rows.map Grid.ofRows
private theorem box36653_1_gram257_run0_eq : (box36653_1_gram245_right.bind (run row36653Orientation.signs 8 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052405143803160652061205410618440636052438064306520406360524051438065205410408560524051658054808130)) = box36653_1_gram257_run0 := by decide +kernel

private def box36653_1_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram257_run0.bind (run row36653Orientation.signs 8 0x6043605243614051634165315431436031605320612061436052326143803160652065104063614360524051438031606520612054106184406360524380643065204063605240514380))).map Grid.toRows)
private def box36653_1_gram257_run8 : Option (Grid 11) := box36653_1_gram257_run8Rows.map Grid.ofRows
private theorem box36653_1_gram257_run8_eq : (box36653_1_gram257_run0.bind (run row36653Orientation.signs 8 0x6043605243614051634165315431436031605320612061436052326143803160652065104063614360524051438031606520612054106184406360524380643065204063605240514380)) = box36653_1_gram257_run8 := by decide +kernel

private def box36653_1_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram257_run8.bind (run row36653Orientation.signs 8 0x60436052436140516341653154314360316053206120614360523261438031606520651040636143605240514380316065206120541061844063))).map Grid.toRows)
private def box36653_1_gram257_run16 : Option (Grid 11) := box36653_1_gram257_run16Rows.map Grid.ofRows
private theorem box36653_1_gram257_run16_eq : (box36653_1_gram257_run8.bind (run row36653Orientation.signs 8 0x60436052436140516341653154314360316053206120614360523261438031606520651040636143605240514380316065206120541061844063)) = box36653_1_gram257_run16 := by decide +kernel

private def box36653_1_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram257_run16.bind (run row36653Orientation.signs 8 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052))).map Grid.toRows)
private def box36653_1_gram257_run24 : Option (Grid 11) := box36653_1_gram257_run24Rows.map Grid.ofRows
private theorem box36653_1_gram257_run24_eq : (box36653_1_gram257_run16.bind (run row36653Orientation.signs 8 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052)) = box36653_1_gram257_run24 := by decide +kernel

private def box36653_1_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram257_run24.bind (run row36653Orientation.signs 8 0x6043605243614051634165315431436031605320612061436052))).map Grid.toRows)
private def box36653_1_gram257_run32 : Option (Grid 11) := box36653_1_gram257_run32Rows.map Grid.ofRows
private theorem box36653_1_gram257_run32_eq : (box36653_1_gram257_run24.bind (run row36653Orientation.signs 8 0x6043605243614051634165315431436031605320612061436052)) = box36653_1_gram257_run32 := by decide +kernel

private def box36653_1_gram257_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram257_run32.bind (run row36653Orientation.signs 5 0x60436052436140516341))).map Grid.toRows)
private def box36653_1_gram257_run40 : Option (Grid 11) := box36653_1_gram257_run40Rows.map Grid.ofRows
private theorem box36653_1_gram257_run40_eq : (box36653_1_gram257_run32.bind (run row36653Orientation.signs 5 0x60436052436140516341)) = box36653_1_gram257_run40 := by decide +kernel

private theorem box36653_1_gram257_run : box36653_1_gram245_right.bind (run row36653Orientation.signs 45 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052405143803160652061205410618440636052438064306520406360524051438065205410408560524051658054808130) = box36653_1_gram257_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052405143803160652061205410618440636052438064306520406360524051438065205410408560524051658054808130 box36653_1_gram257_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x6043605243614051634165315431436031605320612061436052326143803160652065104063614360524051438031606520612054106184406360524380643065204063605240514380 box36653_1_gram257_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x60436052436140516341653154314360316053206120614360523261438031606520651040636143605240514380316065206120541061844063 box36653_1_gram257_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052 box36653_1_gram257_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x6043605243614051634165315431436031605320612061436052 box36653_1_gram257_run32_eq (box36653_1_gram257_run40_eq)))))

def box36653_1_gram257 : Tree 11 := .close 45 0x604360524361405163416531543143603160532061206143605232614380316065206510406361436052405143803160652061205410618440636052438064306520406360524051438065205410408560524051658054808130
private theorem box36653_1_gram257_checked : box36653_1_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram245_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram257_run (by decide +kernel)

def box36653_1_gram245 : Tree 11 := .split 2 0x40512150 0 8 (143241407212878) box36653_1_gram246 box36653_1_gram257
private theorem box36653_1_gram245_checked : box36653_1_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram213_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram245_run box36653_1_gram245_left_eq box36653_1_gram245_right_eq box36653_1_gram246_checked box36653_1_gram257_checked

def box36653_1_gram213 : Tree 11 := .split 0 0x0 0 5 (143241407212878) box36653_1_gram214 box36653_1_gram245
theorem box36653_1_gram213_checked : box36653_1_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram213_run box36653_1_gram213_left_eq box36653_1_gram213_right_eq box36653_1_gram214_checked box36653_1_gram245_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
