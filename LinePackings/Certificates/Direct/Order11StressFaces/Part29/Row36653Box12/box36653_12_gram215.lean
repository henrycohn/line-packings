module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram214_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram215_run0 : Option (Grid 11) := box36653_12_gram215_run0Rows.map Grid.ofRows
private theorem box36653_12_gram215_run0_eq : (box36653_12_gram214_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram215_run0 := by decide +kernel

private theorem box36653_12_gram215_run : box36653_12_gram214_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram215_run0 :=
  box36653_12_gram215_run0_eq

private def box36653_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram215_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram215_left : Option (Grid 11) := box36653_12_gram215_leftRows.map Grid.ofRows
private theorem box36653_12_gram215_left_eq : splitChild? row36653Orientation.signs box36653_12_gram215_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram215_left := by decide +kernel

private def box36653_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram215_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram215_right : Option (Grid 11) := box36653_12_gram215_rightRows.map Grid.ofRows
private theorem box36653_12_gram215_right_eq : splitChild? row36653Orientation.signs box36653_12_gram215_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram215_right := by decide +kernel

private def box36653_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram215_left.bind (run row36653Orientation.signs 3 0x605265a881a5))).map Grid.toRows)
private def box36653_12_gram216_run0 : Option (Grid 11) := box36653_12_gram216_run0Rows.map Grid.ofRows
private theorem box36653_12_gram216_run0_eq : (box36653_12_gram215_left.bind (run row36653Orientation.signs 3 0x605265a881a5)) = box36653_12_gram216_run0 := by decide +kernel

private theorem box36653_12_gram216_run : box36653_12_gram215_left.bind (run row36653Orientation.signs 3 0x605265a881a5) = box36653_12_gram216_run0 :=
  box36653_12_gram216_run0_eq

private def box36653_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram216_run0 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram216_left : Option (Grid 11) := box36653_12_gram216_leftRows.map Grid.ofRows
private theorem box36653_12_gram216_left_eq : splitChild? row36653Orientation.signs box36653_12_gram216_run0 0 0 0 5 (174951694146125) false = box36653_12_gram216_left := by decide +kernel

private def box36653_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram216_run0 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram216_right : Option (Grid 11) := box36653_12_gram216_rightRows.map Grid.ofRows
private theorem box36653_12_gram216_right_eq : splitChild? row36653Orientation.signs box36653_12_gram216_run0 0 0 0 5 (174951694146125) true = box36653_12_gram216_right := by decide +kernel

private def box36653_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram216_left.bind (run row36653Orientation.signs 8 0x806440516480643054104086605264a0a680a685a0526520a28560526520821060522150))).map Grid.toRows)
private def box36653_12_gram217_run0 : Option (Grid 11) := box36653_12_gram217_run0Rows.map Grid.ofRows
private theorem box36653_12_gram217_run0_eq : (box36653_12_gram216_left.bind (run row36653Orientation.signs 8 0x806440516480643054104086605264a0a680a685a0526520a28560526520821060522150)) = box36653_12_gram217_run0 := by decide +kernel

private def box36653_12_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram217_run0.bind (run row36653Orientation.signs 8 0x806440516480643054104086605264a0a680a685))).map Grid.toRows)
private def box36653_12_gram217_run8 : Option (Grid 11) := box36653_12_gram217_run8Rows.map Grid.ofRows
private theorem box36653_12_gram217_run8_eq : (box36653_12_gram217_run0.bind (run row36653Orientation.signs 8 0x806440516480643054104086605264a0a680a685)) = box36653_12_gram217_run8 := by decide +kernel

private def box36653_12_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram217_run8.bind (run row36653Orientation.signs 2 0x80644051))).map Grid.toRows)
private def box36653_12_gram217_run16 : Option (Grid 11) := box36653_12_gram217_run16Rows.map Grid.ofRows
private theorem box36653_12_gram217_run16_eq : (box36653_12_gram217_run8.bind (run row36653Orientation.signs 2 0x80644051)) = box36653_12_gram217_run16 := by decide +kernel

private theorem box36653_12_gram217_run : box36653_12_gram216_left.bind (run row36653Orientation.signs 18 0x806440516480643054104086605264a0a680a685a0526520a28560526520821060522150) = box36653_12_gram217_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x806440516480643054104086605264a0a680a685a0526520a28560526520821060522150 box36653_12_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x806440516480643054104086605264a0a680a685 box36653_12_gram217_run8_eq (box36653_12_gram217_run16_eq))

def box36653_12_gram217 : Tree 11 := .close 18 0x806440516480643054104086605264a0a680a685a0526520a28560526520821060522150
private theorem box36653_12_gram217_checked : box36653_12_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram216_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram217_run (by decide +kernel)

private def box36653_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram216_right.bind (run row36653Orientation.signs 8 0x8064405164806450541040866052652064a8a685605265206052652060526520))).map Grid.toRows)
private def box36653_12_gram218_run0 : Option (Grid 11) := box36653_12_gram218_run0Rows.map Grid.ofRows
private theorem box36653_12_gram218_run0_eq : (box36653_12_gram216_right.bind (run row36653Orientation.signs 8 0x8064405164806450541040866052652064a8a685605265206052652060526520)) = box36653_12_gram218_run0 := by decide +kernel

private def box36653_12_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram218_run0.bind (run row36653Orientation.signs 8 0x80644051648064505410408660526520))).map Grid.toRows)
private def box36653_12_gram218_run8 : Option (Grid 11) := box36653_12_gram218_run8Rows.map Grid.ofRows
private theorem box36653_12_gram218_run8_eq : (box36653_12_gram218_run0.bind (run row36653Orientation.signs 8 0x80644051648064505410408660526520)) = box36653_12_gram218_run8 := by decide +kernel

private theorem box36653_12_gram218_run : box36653_12_gram216_right.bind (run row36653Orientation.signs 16 0x8064405164806450541040866052652064a8a685605265206052652060526520) = box36653_12_gram218_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8064405164806450541040866052652064a8a685605265206052652060526520 box36653_12_gram218_run0_eq (box36653_12_gram218_run8_eq)

def box36653_12_gram218 : Tree 11 := .close 16 0x8064405164806450541040866052652064a8a685605265206052652060526520
private theorem box36653_12_gram218_checked : box36653_12_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram218_run (by decide +kernel)

def box36653_12_gram216 : Tree 11 := .split 3 0x605265a881a5 0 5 (174951694146125) box36653_12_gram217 box36653_12_gram218
private theorem box36653_12_gram216_checked : box36653_12_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram216_run box36653_12_gram216_left_eq box36653_12_gram216_right_eq box36653_12_gram217_checked box36653_12_gram218_checked

private theorem box36653_12_gram219_run : box36653_12_gram215_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram215_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram215_right

private def box36653_12_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram215_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram219_left : Option (Grid 11) := box36653_12_gram219_leftRows.map Grid.ofRows
private theorem box36653_12_gram219_left_eq : splitChild? row36653Orientation.signs box36653_12_gram215_right 0 0 0 5 (174951694146125) false = box36653_12_gram219_left := by decide +kernel

private def box36653_12_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram215_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram219_right : Option (Grid 11) := box36653_12_gram219_rightRows.map Grid.ofRows
private theorem box36653_12_gram219_right_eq : splitChild? row36653Orientation.signs box36653_12_gram215_right 0 0 0 5 (174951694146125) true = box36653_12_gram219_right := by decide +kernel

private def box36653_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram219_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram220_run0 : Option (Grid 11) := box36653_12_gram220_run0Rows.map Grid.ofRows
private theorem box36653_12_gram220_run0_eq : (box36653_12_gram219_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram220_run0 := by decide +kernel

private theorem box36653_12_gram220_run : box36653_12_gram219_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram220_run0 :=
  box36653_12_gram220_run0_eq

private def box36653_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram220_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram220_left : Option (Grid 11) := box36653_12_gram220_leftRows.map Grid.ofRows
private theorem box36653_12_gram220_left_eq : splitChild? row36653Orientation.signs box36653_12_gram220_run0 0 0 0 8 (25825980293135) false = box36653_12_gram220_left := by decide +kernel

private def box36653_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram220_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram220_right : Option (Grid 11) := box36653_12_gram220_rightRows.map Grid.ofRows
private theorem box36653_12_gram220_right_eq : splitChild? row36653Orientation.signs box36653_12_gram220_run0 0 0 0 8 (25825980293135) true = box36653_12_gram220_right := by decide +kernel

private def box36653_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram220_left.bind (run row36653Orientation.signs 3 0x652061206083))).map Grid.toRows)
private def box36653_12_gram221_run0 : Option (Grid 11) := box36653_12_gram221_run0Rows.map Grid.ofRows
private theorem box36653_12_gram221_run0_eq : (box36653_12_gram220_left.bind (run row36653Orientation.signs 3 0x652061206083)) = box36653_12_gram221_run0 := by decide +kernel

private theorem box36653_12_gram221_run : box36653_12_gram220_left.bind (run row36653Orientation.signs 3 0x652061206083) = box36653_12_gram221_run0 :=
  box36653_12_gram221_run0_eq

private def box36653_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram221_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram221_left : Option (Grid 11) := box36653_12_gram221_leftRows.map Grid.ofRows
private theorem box36653_12_gram221_left_eq : splitChild? row36653Orientation.signs box36653_12_gram221_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram221_left := by decide +kernel

private def box36653_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram221_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram221_right : Option (Grid 11) := box36653_12_gram221_rightRows.map Grid.ofRows
private theorem box36653_12_gram221_right_eq : splitChild? row36653Orientation.signs box36653_12_gram221_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram221_right := by decide +kernel

private def box36653_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram221_left.bind (run row36653Orientation.signs 8 0x106565a461848164a6546480652061205410408661846052405165a864a854a8a6858150))).map Grid.toRows)
private def box36653_12_gram222_run0 : Option (Grid 11) := box36653_12_gram222_run0Rows.map Grid.ofRows
private theorem box36653_12_gram222_run0_eq : (box36653_12_gram221_left.bind (run row36653Orientation.signs 8 0x106565a461848164a6546480652061205410408661846052405165a864a854a8a6858150)) = box36653_12_gram222_run0 := by decide +kernel

private def box36653_12_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram222_run0.bind (run row36653Orientation.signs 8 0x106565a461848164a65464806520612054104086))).map Grid.toRows)
private def box36653_12_gram222_run8 : Option (Grid 11) := box36653_12_gram222_run8Rows.map Grid.ofRows
private theorem box36653_12_gram222_run8_eq : (box36653_12_gram222_run0.bind (run row36653Orientation.signs 8 0x106565a461848164a65464806520612054104086)) = box36653_12_gram222_run8 := by decide +kernel

private def box36653_12_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram222_run8.bind (run row36653Orientation.signs 2 0x106565a4))).map Grid.toRows)
private def box36653_12_gram222_run16 : Option (Grid 11) := box36653_12_gram222_run16Rows.map Grid.ofRows
private theorem box36653_12_gram222_run16_eq : (box36653_12_gram222_run8.bind (run row36653Orientation.signs 2 0x106565a4)) = box36653_12_gram222_run16 := by decide +kernel

private theorem box36653_12_gram222_run : box36653_12_gram221_left.bind (run row36653Orientation.signs 18 0x106565a461848164a6546480652061205410408661846052405165a864a854a8a6858150) = box36653_12_gram222_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x106565a461848164a6546480652061205410408661846052405165a864a854a8a6858150 box36653_12_gram222_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x106565a461848164a65464806520612054104086 box36653_12_gram222_run8_eq (box36653_12_gram222_run16_eq))

def box36653_12_gram222 : Tree 11 := .close 18 0x106565a461848164a6546480652061205410408661846052405165a864a854a8a6858150
private theorem box36653_12_gram222_checked : box36653_12_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram222_run (by decide +kernel)

private def box36653_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram221_right.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a0525310321064a8a685a285318082508150))).map Grid.toRows)
private def box36653_12_gram223_run0 : Option (Grid 11) := box36653_12_gram223_run0Rows.map Grid.ofRows
private theorem box36653_12_gram223_run0_eq : (box36653_12_gram221_right.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a0525310321064a8a685a285318082508150)) = box36653_12_gram223_run0 := by decide +kernel

private def box36653_12_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram223_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a052))).map Grid.toRows)
private def box36653_12_gram223_run8 : Option (Grid 11) := box36653_12_gram223_run8Rows.map Grid.ofRows
private theorem box36653_12_gram223_run8_eq : (box36653_12_gram223_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a052)) = box36653_12_gram223_run8 := by decide +kernel

private def box36653_12_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram223_run8.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a1656532))).map Grid.toRows)
private def box36653_12_gram223_run16 : Option (Grid 11) := box36653_12_gram223_run16Rows.map Grid.ofRows
private theorem box36653_12_gram223_run16_eq : (box36653_12_gram223_run8.bind (run row36653Orientation.signs 8 0x50415420428640866084605264a1405154a6a1656532)) = box36653_12_gram223_run16 := by decide +kernel

private def box36653_12_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram223_run16.bind (run row36653Orientation.signs 3 0x504154204286))).map Grid.toRows)
private def box36653_12_gram223_run24 : Option (Grid 11) := box36653_12_gram223_run24Rows.map Grid.ofRows
private theorem box36653_12_gram223_run24_eq : (box36653_12_gram223_run16.bind (run row36653Orientation.signs 3 0x504154204286)) = box36653_12_gram223_run24 := by decide +kernel

private theorem box36653_12_gram223_run : box36653_12_gram221_right.bind (run row36653Orientation.signs 27 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a0525310321064a8a685a285318082508150) = box36653_12_gram223_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a0525310321064a8a685a285318082508150 box36653_12_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a052 box36653_12_gram223_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420428640866084605264a1405154a6a1656532 box36653_12_gram223_run16_eq (box36653_12_gram223_run24_eq)))

def box36653_12_gram223 : Tree 11 := .close 27 0x50415420428640866084605264a1405154a6a16565326132a680a18053a8a085a3656184a0525310321064a8a685a285318082508150
private theorem box36653_12_gram223_checked : box36653_12_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram223_run (by decide +kernel)

def box36653_12_gram221 : Tree 11 := .split 3 0x652061206083 5 8 (-125243122861796) box36653_12_gram222 box36653_12_gram223
private theorem box36653_12_gram221_checked : box36653_12_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram220_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram221_run box36653_12_gram221_left_eq box36653_12_gram221_right_eq box36653_12_gram222_checked box36653_12_gram223_checked

private theorem box36653_12_gram224_run : box36653_12_gram220_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram220_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram220_right

private def box36653_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram220_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram224_left : Option (Grid 11) := box36653_12_gram224_leftRows.map Grid.ofRows
private theorem box36653_12_gram224_left_eq : splitChild? row36653Orientation.signs box36653_12_gram220_right 0 0 5 8 (-125243122861796) false = box36653_12_gram224_left := by decide +kernel

private def box36653_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram220_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram224_right : Option (Grid 11) := box36653_12_gram224_rightRows.map Grid.ofRows
private theorem box36653_12_gram224_right_eq : splitChild? row36653Orientation.signs box36653_12_gram220_right 0 0 5 8 (-125243122861796) true = box36653_12_gram224_right := by decide +kernel

private def box36653_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram224_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_12_gram225_run0 : Option (Grid 11) := box36653_12_gram225_run0Rows.map Grid.ofRows
private theorem box36653_12_gram225_run0_eq : (box36653_12_gram224_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_12_gram225_run0 := by decide +kernel

private theorem box36653_12_gram225_run : box36653_12_gram224_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_12_gram225_run0 :=
  box36653_12_gram225_run0_eq

private def box36653_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram225_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram225_left : Option (Grid 11) := box36653_12_gram225_leftRows.map Grid.ofRows
private theorem box36653_12_gram225_left_eq : splitChild? row36653Orientation.signs box36653_12_gram225_run0 0 0 0 5 (162524551325042) false = box36653_12_gram225_left := by decide +kernel

private def box36653_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram225_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram225_right : Option (Grid 11) := box36653_12_gram225_rightRows.map Grid.ofRows
private theorem box36653_12_gram225_right_eq : splitChild? row36653Orientation.signs box36653_12_gram225_run0 0 0 0 5 (162524551325042) true = box36653_12_gram225_right := by decide +kernel

private def box36653_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram225_left.bind (run row36653Orientation.signs 8 0x632161803160325053a8a36561846052613261205310321064a8a685658260523180825081502150))).map Grid.toRows)
private def box36653_12_gram226_run0 : Option (Grid 11) := box36653_12_gram226_run0Rows.map Grid.ofRows
private theorem box36653_12_gram226_run0_eq : (box36653_12_gram225_left.bind (run row36653Orientation.signs 8 0x632161803160325053a8a36561846052613261205310321064a8a685658260523180825081502150)) = box36653_12_gram226_run0 := by decide +kernel

private def box36653_12_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram226_run0.bind (run row36653Orientation.signs 8 0x632161803160325053a8a365618460526132612053103210))).map Grid.toRows)
private def box36653_12_gram226_run8 : Option (Grid 11) := box36653_12_gram226_run8Rows.map Grid.ofRows
private theorem box36653_12_gram226_run8_eq : (box36653_12_gram226_run0.bind (run row36653Orientation.signs 8 0x632161803160325053a8a365618460526132612053103210)) = box36653_12_gram226_run8 := by decide +kernel

private def box36653_12_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram226_run8.bind (run row36653Orientation.signs 4 0x6321618031603250))).map Grid.toRows)
private def box36653_12_gram226_run16 : Option (Grid 11) := box36653_12_gram226_run16Rows.map Grid.ofRows
private theorem box36653_12_gram226_run16_eq : (box36653_12_gram226_run8.bind (run row36653Orientation.signs 4 0x6321618031603250)) = box36653_12_gram226_run16 := by decide +kernel

private theorem box36653_12_gram226_run : box36653_12_gram225_left.bind (run row36653Orientation.signs 20 0x632161803160325053a8a36561846052613261205310321064a8a685658260523180825081502150) = box36653_12_gram226_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x632161803160325053a8a36561846052613261205310321064a8a685658260523180825081502150 box36653_12_gram226_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x632161803160325053a8a365618460526132612053103210 box36653_12_gram226_run8_eq (box36653_12_gram226_run16_eq))

def box36653_12_gram226 : Tree 11 := .close 20 0x632161803160325053a8a36561846052613261205310321064a8a685658260523180825081502150
private theorem box36653_12_gram226_checked : box36653_12_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram225_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram226_run (by decide +kernel)

private def box36653_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram225_right.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386a685a285658260523180825081502150))).map Grid.toRows)
private def box36653_12_gram227_run0 : Option (Grid 11) := box36653_12_gram227_run0Rows.map Grid.ofRows
private theorem box36653_12_gram227_run0_eq : (box36653_12_gram225_right.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386a685a285658260523180825081502150)) = box36653_12_gram227_run0 := by decide +kernel

private def box36653_12_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram227_run0.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386))).map Grid.toRows)
private def box36653_12_gram227_run8 : Option (Grid 11) := box36653_12_gram227_run8Rows.map Grid.ofRows
private theorem box36653_12_gram227_run8_eq : (box36653_12_gram227_run0.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386)) = box36653_12_gram227_run8 := by decide +kernel

private def box36653_12_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram227_run8.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184))).map Grid.toRows)
private def box36653_12_gram227_run16 : Option (Grid 11) := box36653_12_gram227_run16Rows.map Grid.ofRows
private theorem box36653_12_gram227_run16_eq : (box36653_12_gram227_run8.bind (run row36653Orientation.signs 8 0x632060a4a0833261a680a3603160a085a0656184)) = box36653_12_gram227_run16 := by decide +kernel

private def box36653_12_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram227_run16.bind (run row36653Orientation.signs 2 0x632060a4))).map Grid.toRows)
private def box36653_12_gram227_run24 : Option (Grid 11) := box36653_12_gram227_run24Rows.map Grid.ofRows
private theorem box36653_12_gram227_run24_eq : (box36653_12_gram227_run16.bind (run row36653Orientation.signs 2 0x632060a4)) = box36653_12_gram227_run24 := by decide +kernel

private theorem box36653_12_gram227_run : box36653_12_gram225_right.bind (run row36653Orientation.signs 26 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386a685a285658260523180825081502150) = box36653_12_gram227_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386a685a285658260523180825081502150 box36653_12_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386 box36653_12_gram227_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x632060a4a0833261a680a3603160a085a0656184 box36653_12_gram227_run16_eq (box36653_12_gram227_run24_eq)))

def box36653_12_gram227 : Tree 11 := .close 26 0x632060a4a0833261a680a3603160a085a0656184a083a052605261326120321064a8a386a685a285658260523180825081502150
private theorem box36653_12_gram227_checked : box36653_12_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram225_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram227_run (by decide +kernel)

def box36653_12_gram225 : Tree 11 := .split 1 0x65a8 0 5 (162524551325042) box36653_12_gram226 box36653_12_gram227
private theorem box36653_12_gram225_checked : box36653_12_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram225_run box36653_12_gram225_left_eq box36653_12_gram225_right_eq box36653_12_gram226_checked box36653_12_gram227_checked

private def box36653_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram224_right.bind (run row36653Orientation.signs 8 0x64a0a083a365a680a085a083a0525310a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_12_gram228_run0 : Option (Grid 11) := box36653_12_gram228_run0Rows.map Grid.ofRows
private theorem box36653_12_gram228_run0_eq : (box36653_12_gram224_right.bind (run row36653Orientation.signs 8 0x64a0a083a365a680a085a083a0525310a386a685a2856582318082508150)) = box36653_12_gram228_run0 := by decide +kernel

private def box36653_12_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram228_run0.bind (run row36653Orientation.signs 7 0x64a0a083a365a680a085a083a052))).map Grid.toRows)
private def box36653_12_gram228_run8 : Option (Grid 11) := box36653_12_gram228_run8Rows.map Grid.ofRows
private theorem box36653_12_gram228_run8_eq : (box36653_12_gram228_run0.bind (run row36653Orientation.signs 7 0x64a0a083a365a680a085a083a052)) = box36653_12_gram228_run8 := by decide +kernel

private theorem box36653_12_gram228_run : box36653_12_gram224_right.bind (run row36653Orientation.signs 15 0x64a0a083a365a680a085a083a0525310a386a685a2856582318082508150) = box36653_12_gram228_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x64a0a083a365a680a085a083a0525310a386a685a2856582318082508150 box36653_12_gram228_run0_eq (box36653_12_gram228_run8_eq)

private def box36653_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram228_run8 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram228_left : Option (Grid 11) := box36653_12_gram228_leftRows.map Grid.ofRows
private theorem box36653_12_gram228_left_eq : splitChild? row36653Orientation.signs box36653_12_gram228_run8 0 0 0 5 (162524551325042) false = box36653_12_gram228_left := by decide +kernel

private def box36653_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram228_run8 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram228_right : Option (Grid 11) := box36653_12_gram228_rightRows.map Grid.ofRows
private theorem box36653_12_gram228_right_eq : splitChild? row36653Orientation.signs box36653_12_gram228_run8 0 0 0 5 (162524551325042) true = box36653_12_gram228_right := by decide +kernel

private def box36653_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram228_left.bind (run row36653Orientation.signs 8 0x6321325031506120321053a8a36560a461846582408131808250815021505310))).map Grid.toRows)
private def box36653_12_gram229_run0 : Option (Grid 11) := box36653_12_gram229_run0Rows.map Grid.ofRows
private theorem box36653_12_gram229_run0_eq : (box36653_12_gram228_left.bind (run row36653Orientation.signs 8 0x6321325031506120321053a8a36560a461846582408131808250815021505310)) = box36653_12_gram229_run0 := by decide +kernel

private def box36653_12_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram229_run0.bind (run row36653Orientation.signs 8 0x6321325031506120321053a8a36560a4))).map Grid.toRows)
private def box36653_12_gram229_run8 : Option (Grid 11) := box36653_12_gram229_run8Rows.map Grid.ofRows
private theorem box36653_12_gram229_run8_eq : (box36653_12_gram229_run0.bind (run row36653Orientation.signs 8 0x6321325031506120321053a8a36560a4)) = box36653_12_gram229_run8 := by decide +kernel

private theorem box36653_12_gram229_run : box36653_12_gram228_left.bind (run row36653Orientation.signs 16 0x6321325031506120321053a8a36560a461846582408131808250815021505310) = box36653_12_gram229_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6321325031506120321053a8a36560a461846582408131808250815021505310 box36653_12_gram229_run0_eq (box36653_12_gram229_run8_eq)

def box36653_12_gram229 : Tree 11 := .close 16 0x6321325031506120321053a8a36560a461846582408131808250815021505310
private theorem box36653_12_gram229_checked : box36653_12_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram229_run (by decide +kernel)

private def box36653_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram228_right.bind (run row36653Orientation.signs 8 0x3261325031506120321053a8a36560a4618465824081538031808250815021505310))).map Grid.toRows)
private def box36653_12_gram230_run0 : Option (Grid 11) := box36653_12_gram230_run0Rows.map Grid.ofRows
private theorem box36653_12_gram230_run0_eq : (box36653_12_gram228_right.bind (run row36653Orientation.signs 8 0x3261325031506120321053a8a36560a4618465824081538031808250815021505310)) = box36653_12_gram230_run0 := by decide +kernel

private def box36653_12_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram230_run0.bind (run row36653Orientation.signs 8 0x3261325031506120321053a8a36560a46184))).map Grid.toRows)
private def box36653_12_gram230_run8 : Option (Grid 11) := box36653_12_gram230_run8Rows.map Grid.ofRows
private theorem box36653_12_gram230_run8_eq : (box36653_12_gram230_run0.bind (run row36653Orientation.signs 8 0x3261325031506120321053a8a36560a46184)) = box36653_12_gram230_run8 := by decide +kernel

private def box36653_12_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram230_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_12_gram230_run16 : Option (Grid 11) := box36653_12_gram230_run16Rows.map Grid.ofRows
private theorem box36653_12_gram230_run16_eq : (box36653_12_gram230_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_12_gram230_run16 := by decide +kernel

private theorem box36653_12_gram230_run : box36653_12_gram228_right.bind (run row36653Orientation.signs 17 0x3261325031506120321053a8a36560a4618465824081538031808250815021505310) = box36653_12_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x3261325031506120321053a8a36560a4618465824081538031808250815021505310 box36653_12_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x3261325031506120321053a8a36560a46184 box36653_12_gram230_run8_eq (box36653_12_gram230_run16_eq))

def box36653_12_gram230 : Tree 11 := .close 17 0x3261325031506120321053a8a36560a4618465824081538031808250815021505310
private theorem box36653_12_gram230_checked : box36653_12_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram230_run (by decide +kernel)

def box36653_12_gram228 : Tree 11 := .split 15 0x64a0a083a365a680a085a083a0525310a386a685a2856582318082508150 0 5 (162524551325042) box36653_12_gram229 box36653_12_gram230
private theorem box36653_12_gram228_checked : box36653_12_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram228_run box36653_12_gram228_left_eq box36653_12_gram228_right_eq box36653_12_gram229_checked box36653_12_gram230_checked

def box36653_12_gram224 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram225 box36653_12_gram228
private theorem box36653_12_gram224_checked : box36653_12_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram220_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram224_run box36653_12_gram224_left_eq box36653_12_gram224_right_eq box36653_12_gram225_checked box36653_12_gram228_checked

def box36653_12_gram220 : Tree 11 := .split 1 0x2150 0 8 (25825980293135) box36653_12_gram221 box36653_12_gram224
private theorem box36653_12_gram220_checked : box36653_12_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram219_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram220_run box36653_12_gram220_left_eq box36653_12_gram220_right_eq box36653_12_gram221_checked box36653_12_gram224_checked

private def box36653_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram219_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram231_run0 : Option (Grid 11) := box36653_12_gram231_run0Rows.map Grid.ofRows
private theorem box36653_12_gram231_run0_eq : (box36653_12_gram219_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram231_run0 := by decide +kernel

private theorem box36653_12_gram231_run : box36653_12_gram219_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram231_run0 :=
  box36653_12_gram231_run0_eq

private def box36653_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram231_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram231_left : Option (Grid 11) := box36653_12_gram231_leftRows.map Grid.ofRows
private theorem box36653_12_gram231_left_eq : splitChild? row36653Orientation.signs box36653_12_gram231_run0 0 0 0 8 (25825980293135) false = box36653_12_gram231_left := by decide +kernel

private def box36653_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram231_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram231_right : Option (Grid 11) := box36653_12_gram231_rightRows.map Grid.ofRows
private theorem box36653_12_gram231_right_eq : splitChild? row36653Orientation.signs box36653_12_gram231_run0 0 0 0 8 (25825980293135) true = box36653_12_gram231_right := by decide +kernel

private def box36653_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram231_left.bind (run row36653Orientation.signs 8 0x60526520605265208265605265206083))).map Grid.toRows)
private def box36653_12_gram232_run0 : Option (Grid 11) := box36653_12_gram232_run0Rows.map Grid.ofRows
private theorem box36653_12_gram232_run0_eq : (box36653_12_gram231_left.bind (run row36653Orientation.signs 8 0x60526520605265208265605265206083)) = box36653_12_gram232_run0 := by decide +kernel

private theorem box36653_12_gram232_run : box36653_12_gram231_left.bind (run row36653Orientation.signs 8 0x60526520605265208265605265206083) = box36653_12_gram232_run0 :=
  box36653_12_gram232_run0_eq

private def box36653_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram232_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram232_left : Option (Grid 11) := box36653_12_gram232_leftRows.map Grid.ofRows
private theorem box36653_12_gram232_left_eq : splitChild? row36653Orientation.signs box36653_12_gram232_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram232_left := by decide +kernel

private def box36653_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram232_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram232_right : Option (Grid 11) := box36653_12_gram232_rightRows.map Grid.ofRows
private theorem box36653_12_gram232_right_eq : splitChild? row36653Orientation.signs box36653_12_gram232_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram232_right := by decide +kernel

private def box36653_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram232_left.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a685605265a864a8a685a2858250))).map Grid.toRows)
private def box36653_12_gram233_run0 : Option (Grid 11) := box36653_12_gram233_run0Rows.map Grid.ofRows
private theorem box36653_12_gram233_run0_eq : (box36653_12_gram232_left.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a685605265a864a8a685a2858250)) = box36653_12_gram233_run0 := by decide +kernel

private def box36653_12_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram233_run0.bind (run row36653Orientation.signs 7 0x5042425140515041541042a64286))).map Grid.toRows)
private def box36653_12_gram233_run8 : Option (Grid 11) := box36653_12_gram233_run8Rows.map Grid.ofRows
private theorem box36653_12_gram233_run8_eq : (box36653_12_gram233_run0.bind (run row36653Orientation.signs 7 0x5042425140515041541042a64286)) = box36653_12_gram233_run8 := by decide +kernel

private theorem box36653_12_gram233_run : box36653_12_gram232_left.bind (run row36653Orientation.signs 15 0x5042425140515041541042a642864086a685605265a864a8a685a2858250) = box36653_12_gram233_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5042425140515041541042a642864086a685605265a864a8a685a2858250 box36653_12_gram233_run0_eq (box36653_12_gram233_run8_eq)

def box36653_12_gram233 : Tree 11 := .close 15 0x5042425140515041541042a642864086a685605265a864a8a685a2858250
private theorem box36653_12_gram233_checked : box36653_12_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram232_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram233_run (by decide +kernel)

private def box36653_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram232_right.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0a680a180a085a062a685a28582508150))).map Grid.toRows)
private def box36653_12_gram234_run0 : Option (Grid 11) := box36653_12_gram234_run0Rows.map Grid.ofRows
private theorem box36653_12_gram234_run0_eq : (box36653_12_gram232_right.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0a680a180a085a062a685a28582508150)) = box36653_12_gram234_run0 := by decide +kernel

private def box36653_12_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram234_run0.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0))).map Grid.toRows)
private def box36653_12_gram234_run8 : Option (Grid 11) := box36653_12_gram234_run8Rows.map Grid.ofRows
private theorem box36653_12_gram234_run8_eq : (box36653_12_gram234_run0.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0)) = box36653_12_gram234_run8 := by decide +kernel

private def box36653_12_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram234_run8.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a142405164805410421042864051))).map Grid.toRows)
private def box36653_12_gram234_run16 : Option (Grid 11) := box36653_12_gram234_run16Rows.map Grid.ofRows
private theorem box36653_12_gram234_run16_eq : (box36653_12_gram234_run8.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a14264804210428681a5a142405164805410421042864051)) = box36653_12_gram234_run16 := by decide +kernel

private def box36653_12_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram234_run16.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a142648042104286))).map Grid.toRows)
private def box36653_12_gram234_run24 : Option (Grid 11) := box36653_12_gram234_run24Rows.map Grid.ofRows
private theorem box36653_12_gram234_run24_eq : (box36653_12_gram234_run16.bind (run row36653Orientation.signs 8 0xa162a261a1656184816281a561a56184a142648042104286)) = box36653_12_gram234_run24 := by decide +kernel

private def box36653_12_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram234_run24.bind (run row36653Orientation.signs 4 0xa162a261a1656184))).map Grid.toRows)
private def box36653_12_gram234_run32 : Option (Grid 11) := box36653_12_gram234_run32Rows.map Grid.ofRows
private theorem box36653_12_gram234_run32_eq : (box36653_12_gram234_run24.bind (run row36653Orientation.signs 4 0xa162a261a1656184)) = box36653_12_gram234_run32 := by decide +kernel

private theorem box36653_12_gram234_run : box36653_12_gram232_right.bind (run row36653Orientation.signs 36 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0a680a180a085a062a685a28582508150) = box36653_12_gram234_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0a680a180a085a062a685a28582508150 box36653_12_gram234_run0_eq (run_from_eq row36653Orientation.signs 8 20 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0 box36653_12_gram234_run8_eq (run_from_eq row36653Orientation.signs 8 12 0xa162a261a1656184816281a561a56184a14264804210428681a5a142405164805410421042864051 box36653_12_gram234_run16_eq (run_from_eq row36653Orientation.signs 8 4 0xa162a261a1656184816281a561a56184a142648042104286 box36653_12_gram234_run24_eq (box36653_12_gram234_run32_eq))))

def box36653_12_gram234 : Tree 11 := .close 36 0xa162a261a1656184816281a561a56184a14264804210428681a5a14240516480541042104286405164805410408664a040515410408664a0a680a180a085a062a685a28582508150
private theorem box36653_12_gram234_checked : box36653_12_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram232_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram234_run (by decide +kernel)

def box36653_12_gram232 : Tree 11 := .split 8 0x60526520605265208265605265206083 5 8 (-125243122861796) box36653_12_gram233 box36653_12_gram234
private theorem box36653_12_gram232_checked : box36653_12_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram232_run box36653_12_gram232_left_eq box36653_12_gram232_right_eq box36653_12_gram233_checked box36653_12_gram234_checked

private theorem box36653_12_gram235_run : box36653_12_gram231_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram231_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram231_right

private def box36653_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram231_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram235_left : Option (Grid 11) := box36653_12_gram235_leftRows.map Grid.ofRows
private theorem box36653_12_gram235_left_eq : splitChild? row36653Orientation.signs box36653_12_gram231_right 0 0 5 8 (-125243122861796) false = box36653_12_gram235_left := by decide +kernel

private def box36653_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram231_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram235_right : Option (Grid 11) := box36653_12_gram235_rightRows.map Grid.ofRows
private theorem box36653_12_gram235_right_eq : splitChild? row36653Orientation.signs box36653_12_gram231_right 0 0 5 8 (-125243122861796) true = box36653_12_gram235_right := by decide +kernel

private def box36653_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram235_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_12_gram236_run0 : Option (Grid 11) := box36653_12_gram236_run0Rows.map Grid.ofRows
private theorem box36653_12_gram236_run0_eq : (box36653_12_gram235_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_12_gram236_run0 := by decide +kernel

private theorem box36653_12_gram236_run : box36653_12_gram235_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_12_gram236_run0 :=
  box36653_12_gram236_run0_eq

private def box36653_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram236_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram236_left : Option (Grid 11) := box36653_12_gram236_leftRows.map Grid.ofRows
private theorem box36653_12_gram236_left_eq : splitChild? row36653Orientation.signs box36653_12_gram236_run0 0 0 0 5 (187378836967208) false = box36653_12_gram236_left := by decide +kernel

private def box36653_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram236_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram236_right : Option (Grid 11) := box36653_12_gram236_rightRows.map Grid.ofRows
private theorem box36653_12_gram236_right_eq : splitChild? row36653Orientation.signs box36653_12_gram236_run0 0 0 0 5 (187378836967208) true = box36653_12_gram236_right := by decide +kernel

private def box36653_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram236_left.bind (run row36653Orientation.signs 8 0x61846052405154806520612064a8a6856052405154806520605281502150))).map Grid.toRows)
private def box36653_12_gram237_run0 : Option (Grid 11) := box36653_12_gram237_run0Rows.map Grid.ofRows
private theorem box36653_12_gram237_run0_eq : (box36653_12_gram236_left.bind (run row36653Orientation.signs 8 0x61846052405154806520612064a8a6856052405154806520605281502150)) = box36653_12_gram237_run0 := by decide +kernel

private def box36653_12_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram237_run0.bind (run row36653Orientation.signs 7 0x61846052405154806520612064a8))).map Grid.toRows)
private def box36653_12_gram237_run8 : Option (Grid 11) := box36653_12_gram237_run8Rows.map Grid.ofRows
private theorem box36653_12_gram237_run8_eq : (box36653_12_gram237_run0.bind (run row36653Orientation.signs 7 0x61846052405154806520612064a8)) = box36653_12_gram237_run8 := by decide +kernel

private theorem box36653_12_gram237_run : box36653_12_gram236_left.bind (run row36653Orientation.signs 15 0x61846052405154806520612064a8a6856052405154806520605281502150) = box36653_12_gram237_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x61846052405154806520612064a8a6856052405154806520605281502150 box36653_12_gram237_run0_eq (box36653_12_gram237_run8_eq)

private def box36653_12_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram237_run8 0 0 0 8 (38253123114217) false).map Grid.toRows)
private def box36653_12_gram237_left : Option (Grid 11) := box36653_12_gram237_leftRows.map Grid.ofRows
private theorem box36653_12_gram237_left_eq : splitChild? row36653Orientation.signs box36653_12_gram237_run8 0 0 0 8 (38253123114217) false = box36653_12_gram237_left := by decide +kernel

private def box36653_12_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram237_run8 0 0 0 8 (38253123114217) true).map Grid.toRows)
private def box36653_12_gram237_right : Option (Grid 11) := box36653_12_gram237_rightRows.map Grid.ofRows
private theorem box36653_12_gram237_right_eq : splitChild? row36653Orientation.signs box36653_12_gram237_run8 0 0 0 8 (38253123114217) true = box36653_12_gram237_right := by decide +kernel

private def box36653_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram237_left.bind (run row36653Orientation.signs 8 0x80328261326161846180318082508150))).map Grid.toRows)
private def box36653_12_gram238_run0 : Option (Grid 11) := box36653_12_gram238_run0Rows.map Grid.ofRows
private theorem box36653_12_gram238_run0_eq : (box36653_12_gram237_left.bind (run row36653Orientation.signs 8 0x80328261326161846180318082508150)) = box36653_12_gram238_run0 := by decide +kernel

private theorem box36653_12_gram238_run : box36653_12_gram237_left.bind (run row36653Orientation.signs 8 0x80328261326161846180318082508150) = box36653_12_gram238_run0 :=
  box36653_12_gram238_run0_eq

def box36653_12_gram238 : Tree 11 := .close 8 0x80328261326161846180318082508150
private theorem box36653_12_gram238_checked : box36653_12_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram237_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram238_run (by decide +kernel)

private def box36653_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram237_right.bind (run row36653Orientation.signs 8 0x218661848263816232616184643143806180318082508150))).map Grid.toRows)
private def box36653_12_gram239_run0 : Option (Grid 11) := box36653_12_gram239_run0Rows.map Grid.ofRows
private theorem box36653_12_gram239_run0_eq : (box36653_12_gram237_right.bind (run row36653Orientation.signs 8 0x218661848263816232616184643143806180318082508150)) = box36653_12_gram239_run0 := by decide +kernel

private def box36653_12_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram239_run0.bind (run row36653Orientation.signs 4 0x2186618482638162))).map Grid.toRows)
private def box36653_12_gram239_run8 : Option (Grid 11) := box36653_12_gram239_run8Rows.map Grid.ofRows
private theorem box36653_12_gram239_run8_eq : (box36653_12_gram239_run0.bind (run row36653Orientation.signs 4 0x2186618482638162)) = box36653_12_gram239_run8 := by decide +kernel

private theorem box36653_12_gram239_run : box36653_12_gram237_right.bind (run row36653Orientation.signs 12 0x218661848263816232616184643143806180318082508150) = box36653_12_gram239_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x218661848263816232616184643143806180318082508150 box36653_12_gram239_run0_eq (box36653_12_gram239_run8_eq)

def box36653_12_gram239 : Tree 11 := .close 12 0x218661848263816232616184643143806180318082508150
private theorem box36653_12_gram239_checked : box36653_12_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram237_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram239_run (by decide +kernel)

def box36653_12_gram237 : Tree 11 := .split 15 0x61846052405154806520612064a8a6856052405154806520605281502150 0 8 (38253123114217) box36653_12_gram238 box36653_12_gram239
private theorem box36653_12_gram237_checked : box36653_12_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram236_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram237_run box36653_12_gram237_left_eq box36653_12_gram237_right_eq box36653_12_gram238_checked box36653_12_gram239_checked

private def box36653_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram236_right.bind (run row36653Orientation.signs 8 0x4051548060526520605240515480652060524051548065208210605281502150))).map Grid.toRows)
private def box36653_12_gram240_run0 : Option (Grid 11) := box36653_12_gram240_run0Rows.map Grid.ofRows
private theorem box36653_12_gram240_run0_eq : (box36653_12_gram236_right.bind (run row36653Orientation.signs 8 0x4051548060526520605240515480652060524051548065208210605281502150)) = box36653_12_gram240_run0 := by decide +kernel

private def box36653_12_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram240_run0.bind (run row36653Orientation.signs 8 0x40515480605265206052405154806520))).map Grid.toRows)
private def box36653_12_gram240_run8 : Option (Grid 11) := box36653_12_gram240_run8Rows.map Grid.ofRows
private theorem box36653_12_gram240_run8_eq : (box36653_12_gram240_run0.bind (run row36653Orientation.signs 8 0x40515480605265206052405154806520)) = box36653_12_gram240_run8 := by decide +kernel

private theorem box36653_12_gram240_run : box36653_12_gram236_right.bind (run row36653Orientation.signs 16 0x4051548060526520605240515480652060524051548065208210605281502150) = box36653_12_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4051548060526520605240515480652060524051548065208210605281502150 box36653_12_gram240_run0_eq (box36653_12_gram240_run8_eq)

private def box36653_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram240_run8 0 0 0 8 (38253123114217) false).map Grid.toRows)
private def box36653_12_gram240_left : Option (Grid 11) := box36653_12_gram240_leftRows.map Grid.ofRows
private theorem box36653_12_gram240_left_eq : splitChild? row36653Orientation.signs box36653_12_gram240_run8 0 0 0 8 (38253123114217) false = box36653_12_gram240_left := by decide +kernel

private def box36653_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram240_run8 0 0 0 8 (38253123114217) true).map Grid.toRows)
private def box36653_12_gram240_right : Option (Grid 11) := box36653_12_gram240_rightRows.map Grid.ofRows
private theorem box36653_12_gram240_right_eq : splitChild? row36653Orientation.signs box36653_12_gram240_run8 0 0 0 8 (38253123114217) true = box36653_12_gram240_right := by decide +kernel

private def box36653_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram240_left.bind (run row36653Orientation.signs 8 0x504140866453605243806520531060833180))).map Grid.toRows)
private def box36653_12_gram241_run0 : Option (Grid 11) := box36653_12_gram241_run0Rows.map Grid.ofRows
private theorem box36653_12_gram241_run0_eq : (box36653_12_gram240_left.bind (run row36653Orientation.signs 8 0x504140866453605243806520531060833180)) = box36653_12_gram241_run0 := by decide +kernel

private def box36653_12_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram241_run0.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_12_gram241_run8 : Option (Grid 11) := box36653_12_gram241_run8Rows.map Grid.ofRows
private theorem box36653_12_gram241_run8_eq : (box36653_12_gram241_run0.bind (run row36653Orientation.signs 1 0x5041)) = box36653_12_gram241_run8 := by decide +kernel

private theorem box36653_12_gram241_run : box36653_12_gram240_left.bind (run row36653Orientation.signs 9 0x504140866453605243806520531060833180) = box36653_12_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x504140866453605243806520531060833180 box36653_12_gram241_run0_eq (box36653_12_gram241_run8_eq)

def box36653_12_gram241 : Tree 11 := .close 9 0x504140866453605243806520531060833180
private theorem box36653_12_gram241_checked : box36653_12_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram241_run (by decide +kernel)

private def box36653_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram240_right.bind (run row36653Orientation.signs 8 0x4120421042864086608460524051648065205410408660846453405154804380531040854051548053803180825081506520))).map Grid.toRows)
private def box36653_12_gram242_run0 : Option (Grid 11) := box36653_12_gram242_run0Rows.map Grid.ofRows
private theorem box36653_12_gram242_run0_eq : (box36653_12_gram240_right.bind (run row36653Orientation.signs 8 0x4120421042864086608460524051648065205410408660846453405154804380531040854051548053803180825081506520)) = box36653_12_gram242_run0 := by decide +kernel

private def box36653_12_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram242_run0.bind (run row36653Orientation.signs 8 0x41204210428640866084605240516480652054104086608464534051548043805310))).map Grid.toRows)
private def box36653_12_gram242_run8 : Option (Grid 11) := box36653_12_gram242_run8Rows.map Grid.ofRows
private theorem box36653_12_gram242_run8_eq : (box36653_12_gram242_run0.bind (run row36653Orientation.signs 8 0x41204210428640866084605240516480652054104086608464534051548043805310)) = box36653_12_gram242_run8 := by decide +kernel

private def box36653_12_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram242_run8.bind (run row36653Orientation.signs 8 0x412042104286408660846052405164806520))).map Grid.toRows)
private def box36653_12_gram242_run16 : Option (Grid 11) := box36653_12_gram242_run16Rows.map Grid.ofRows
private theorem box36653_12_gram242_run16_eq : (box36653_12_gram242_run8.bind (run row36653Orientation.signs 8 0x412042104286408660846052405164806520)) = box36653_12_gram242_run16 := by decide +kernel

private def box36653_12_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram242_run16.bind (run row36653Orientation.signs 1 0x4120))).map Grid.toRows)
private def box36653_12_gram242_run24 : Option (Grid 11) := box36653_12_gram242_run24Rows.map Grid.ofRows
private theorem box36653_12_gram242_run24_eq : (box36653_12_gram242_run16.bind (run row36653Orientation.signs 1 0x4120)) = box36653_12_gram242_run24 := by decide +kernel

private theorem box36653_12_gram242_run : box36653_12_gram240_right.bind (run row36653Orientation.signs 25 0x4120421042864086608460524051648065205410408660846453405154804380531040854051548053803180825081506520) = box36653_12_gram242_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4120421042864086608460524051648065205410408660846453405154804380531040854051548053803180825081506520 box36653_12_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x41204210428640866084605240516480652054104086608464534051548043805310 box36653_12_gram242_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x412042104286408660846052405164806520 box36653_12_gram242_run16_eq (box36653_12_gram242_run24_eq)))

def box36653_12_gram242 : Tree 11 := .close 25 0x4120421042864086608460524051648065205410408660846453405154804380531040854051548053803180825081506520
private theorem box36653_12_gram242_checked : box36653_12_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram242_run (by decide +kernel)

def box36653_12_gram240 : Tree 11 := .split 16 0x4051548060526520605240515480652060524051548065208210605281502150 0 8 (38253123114217) box36653_12_gram241 box36653_12_gram242
private theorem box36653_12_gram240_checked : box36653_12_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram240_run box36653_12_gram240_left_eq box36653_12_gram240_right_eq box36653_12_gram241_checked box36653_12_gram242_checked

def box36653_12_gram236 : Tree 11 := .split 1 0x65a8 0 5 (187378836967208) box36653_12_gram237 box36653_12_gram240
private theorem box36653_12_gram236_checked : box36653_12_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram235_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram236_run box36653_12_gram236_left_eq box36653_12_gram236_right_eq box36653_12_gram237_checked box36653_12_gram240_checked

private theorem box36653_12_gram243_run : box36653_12_gram235_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram235_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram235_right

private def box36653_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram235_right 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram243_left : Option (Grid 11) := box36653_12_gram243_leftRows.map Grid.ofRows
private theorem box36653_12_gram243_left_eq : splitChild? row36653Orientation.signs box36653_12_gram235_right 0 0 0 5 (187378836967208) false = box36653_12_gram243_left := by decide +kernel

private def box36653_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram235_right 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram243_right : Option (Grid 11) := box36653_12_gram243_rightRows.map Grid.ofRows
private theorem box36653_12_gram243_right_eq : splitChild? row36653Orientation.signs box36653_12_gram235_right 0 0 0 5 (187378836967208) true = box36653_12_gram243_right := by decide +kernel

private def box36653_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram243_left.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8a386a685a28565823180825081502150))).map Grid.toRows)
private def box36653_12_gram244_run0 : Option (Grid 11) := box36653_12_gram244_run0Rows.map Grid.ofRows
private theorem box36653_12_gram244_run0_eq : (box36653_12_gram243_left.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8a386a685a28565823180825081502150)) = box36653_12_gram244_run0 := by decide +kernel

private def box36653_12_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram244_run0.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8))).map Grid.toRows)
private def box36653_12_gram244_run8 : Option (Grid 11) := box36653_12_gram244_run8Rows.map Grid.ofRows
private theorem box36653_12_gram244_run8_eq : (box36653_12_gram244_run0.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8)) = box36653_12_gram244_run8 := by decide +kernel

private def box36653_12_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram244_run8.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a231626152))).map Grid.toRows)
private def box36653_12_gram244_run16 : Option (Grid 11) := box36653_12_gram244_run16Rows.map Grid.ofRows
private theorem box36653_12_gram244_run16_eq : (box36653_12_gram244_run8.bind (run row36653Orientation.signs 8 0x632132106184816231623210618461a231626152)) = box36653_12_gram244_run16 := by decide +kernel

private def box36653_12_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram244_run16.bind (run row36653Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box36653_12_gram244_run24 : Option (Grid 11) := box36653_12_gram244_run24Rows.map Grid.ofRows
private theorem box36653_12_gram244_run24_eq : (box36653_12_gram244_run16.bind (run row36653Orientation.signs 2 0x63213210)) = box36653_12_gram244_run24 := by decide +kernel

private theorem box36653_12_gram244_run : box36653_12_gram243_left.bind (run row36653Orientation.signs 26 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8a386a685a28565823180825081502150) = box36653_12_gram244_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8a386a685a28565823180825081502150 box36653_12_gram244_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8 box36653_12_gram244_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x632132106184816231623210618461a231626152 box36653_12_gram244_run16_eq (box36653_12_gram244_run24_eq)))

def box36653_12_gram244 : Tree 11 := .close 26 0x632132106184816231623210618461a23162615264a0a180a0856184a083a052321064a8a386a685a28565823180825081502150
private theorem box36653_12_gram244_checked : box36653_12_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram243_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram244_run (by decide +kernel)

private def box36653_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram243_right.bind (run row36653Orientation.signs 7 0x531064a8a6856582318082502150))).map Grid.toRows)
private def box36653_12_gram245_run0 : Option (Grid 11) := box36653_12_gram245_run0Rows.map Grid.ofRows
private theorem box36653_12_gram245_run0_eq : (box36653_12_gram243_right.bind (run row36653Orientation.signs 7 0x531064a8a6856582318082502150)) = box36653_12_gram245_run0 := by decide +kernel

private theorem box36653_12_gram245_run : box36653_12_gram243_right.bind (run row36653Orientation.signs 7 0x531064a8a6856582318082502150) = box36653_12_gram245_run0 :=
  box36653_12_gram245_run0_eq

private def box36653_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram245_run0 0 0 0 8 (38253123114217) false).map Grid.toRows)
private def box36653_12_gram245_left : Option (Grid 11) := box36653_12_gram245_leftRows.map Grid.ofRows
private theorem box36653_12_gram245_left_eq : splitChild? row36653Orientation.signs box36653_12_gram245_run0 0 0 0 8 (38253123114217) false = box36653_12_gram245_left := by decide +kernel

private def box36653_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram245_run0 0 0 0 8 (38253123114217) true).map Grid.toRows)
private def box36653_12_gram245_right : Option (Grid 11) := box36653_12_gram245_rightRows.map Grid.ofRows
private theorem box36653_12_gram245_right_eq : splitChild? row36653Orientation.signs box36653_12_gram245_run0 0 0 0 8 (38253123114217) true = box36653_12_gram245_right := by decide +kernel

private def box36653_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram245_left.bind (run row36653Orientation.signs 8 0x63213210618481623162613261203210618460836052653253803280318082508150))).map Grid.toRows)
private def box36653_12_gram246_run0 : Option (Grid 11) := box36653_12_gram246_run0Rows.map Grid.ofRows
private theorem box36653_12_gram246_run0_eq : (box36653_12_gram245_left.bind (run row36653Orientation.signs 8 0x63213210618481623162613261203210618460836052653253803280318082508150)) = box36653_12_gram246_run0 := by decide +kernel

private def box36653_12_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram246_run0.bind (run row36653Orientation.signs 8 0x632132106184816231626132612032106184))).map Grid.toRows)
private def box36653_12_gram246_run8 : Option (Grid 11) := box36653_12_gram246_run8Rows.map Grid.ofRows
private theorem box36653_12_gram246_run8_eq : (box36653_12_gram246_run0.bind (run row36653Orientation.signs 8 0x632132106184816231626132612032106184)) = box36653_12_gram246_run8 := by decide +kernel

private def box36653_12_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram246_run8.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_12_gram246_run16 : Option (Grid 11) := box36653_12_gram246_run16Rows.map Grid.ofRows
private theorem box36653_12_gram246_run16_eq : (box36653_12_gram246_run8.bind (run row36653Orientation.signs 1 0x6321)) = box36653_12_gram246_run16 := by decide +kernel

private theorem box36653_12_gram246_run : box36653_12_gram245_left.bind (run row36653Orientation.signs 17 0x63213210618481623162613261203210618460836052653253803280318082508150) = box36653_12_gram246_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x63213210618481623162613261203210618460836052653253803280318082508150 box36653_12_gram246_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x632132106184816231626132612032106184 box36653_12_gram246_run8_eq (box36653_12_gram246_run16_eq))

def box36653_12_gram246 : Tree 11 := .close 17 0x63213210618481623162613261203210618460836052653253803280318082508150
private theorem box36653_12_gram246_checked : box36653_12_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram246_run (by decide +kernel)

private def box36653_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram245_right.bind (run row36653Orientation.signs 8 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120321064a8a68561846582318082508150))).map Grid.toRows)
private def box36653_12_gram247_run0 : Option (Grid 11) := box36653_12_gram247_run0Rows.map Grid.ofRows
private theorem box36653_12_gram247_run0_eq : (box36653_12_gram245_right.bind (run row36653Orientation.signs 8 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120321064a8a68561846582318082508150)) = box36653_12_gram247_run0 := by decide +kernel

private def box36653_12_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram247_run0.bind (run row36653Orientation.signs 8 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120))).map Grid.toRows)
private def box36653_12_gram247_run8 : Option (Grid 11) := box36653_12_gram247_run8Rows.map Grid.ofRows
private theorem box36653_12_gram247_run8_eq : (box36653_12_gram247_run0.bind (run row36653Orientation.signs 8 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120)) = box36653_12_gram247_run8 := by decide +kernel

private def box36653_12_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram247_run8.bind (run row36653Orientation.signs 8 0x8032826132613180612061848162603232613180612031206184))).map Grid.toRows)
private def box36653_12_gram247_run16 : Option (Grid 11) := box36653_12_gram247_run16Rows.map Grid.ofRows
private theorem box36653_12_gram247_run16_eq : (box36653_12_gram247_run8.bind (run row36653Orientation.signs 8 0x8032826132613180612061848162603232613180612031206184)) = box36653_12_gram247_run16 := by decide +kernel

private def box36653_12_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram247_run16.bind (run row36653Orientation.signs 5 0x80328261326131806120))).map Grid.toRows)
private def box36653_12_gram247_run24 : Option (Grid 11) := box36653_12_gram247_run24Rows.map Grid.ofRows
private theorem box36653_12_gram247_run24_eq : (box36653_12_gram247_run16.bind (run row36653Orientation.signs 5 0x80328261326131806120)) = box36653_12_gram247_run24 := by decide +kernel

private theorem box36653_12_gram247_run : box36653_12_gram245_right.bind (run row36653Orientation.signs 29 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120321064a8a68561846582318082508150) = box36653_12_gram247_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120321064a8a68561846582318082508150 box36653_12_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120 box36653_12_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8032826132613180612061848162603232613180612031206184 box36653_12_gram247_run16_eq (box36653_12_gram247_run24_eq)))

def box36653_12_gram247 : Tree 11 := .close 29 0x803282613261318061206184816260323261318061203120618481626032326161206184603232616120321064a8a68561846582318082508150
private theorem box36653_12_gram247_checked : box36653_12_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram245_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram247_run (by decide +kernel)

def box36653_12_gram245 : Tree 11 := .split 7 0x531064a8a6856582318082502150 0 8 (38253123114217) box36653_12_gram246 box36653_12_gram247
private theorem box36653_12_gram245_checked : box36653_12_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram243_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram245_run box36653_12_gram245_left_eq box36653_12_gram245_right_eq box36653_12_gram246_checked box36653_12_gram247_checked

def box36653_12_gram243 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram244 box36653_12_gram245
private theorem box36653_12_gram243_checked : box36653_12_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram235_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram243_run box36653_12_gram243_left_eq box36653_12_gram243_right_eq box36653_12_gram244_checked box36653_12_gram245_checked

def box36653_12_gram235 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram236 box36653_12_gram243
private theorem box36653_12_gram235_checked : box36653_12_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram231_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram235_run box36653_12_gram235_left_eq box36653_12_gram235_right_eq box36653_12_gram236_checked box36653_12_gram243_checked

def box36653_12_gram231 : Tree 11 := .split 1 0x2150 0 8 (25825980293135) box36653_12_gram232 box36653_12_gram235
private theorem box36653_12_gram231_checked : box36653_12_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram219_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram231_run box36653_12_gram231_left_eq box36653_12_gram231_right_eq box36653_12_gram232_checked box36653_12_gram235_checked

def box36653_12_gram219 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram220 box36653_12_gram231
private theorem box36653_12_gram219_checked : box36653_12_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram215_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram219_run box36653_12_gram219_left_eq box36653_12_gram219_right_eq box36653_12_gram220_checked box36653_12_gram231_checked

def box36653_12_gram215 : Tree 11 := .split 1 0xa083 5 8 (-150097408503961) box36653_12_gram216 box36653_12_gram219
theorem box36653_12_gram215_checked : box36653_12_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram214_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram215_run box36653_12_gram215_left_eq box36653_12_gram215_right_eq box36653_12_gram216_checked box36653_12_gram219_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
