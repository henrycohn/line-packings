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
private theorem box36653_12_gram427_run : box36653_12_gram426_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram426_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram426_left

private def box36653_12_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram426_left 0 0 0 5 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram427_left : Option (Grid 11) := box36653_12_gram427_leftRows.map Grid.ofRows
private theorem box36653_12_gram427_left_eq : splitChild? row36653Orientation.signs box36653_12_gram426_left 0 0 0 5 (150097408503960) false = box36653_12_gram427_left := by decide +kernel

private def box36653_12_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram426_left 0 0 0 5 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram427_right : Option (Grid 11) := box36653_12_gram427_rightRows.map Grid.ofRows
private theorem box36653_12_gram427_right_eq : splitChild? row36653Orientation.signs box36653_12_gram426_left 0 0 0 5 (150097408503960) true = box36653_12_gram427_right := by decide +kernel

private def box36653_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram427_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram428_run0 : Option (Grid 11) := box36653_12_gram428_run0Rows.map Grid.ofRows
private theorem box36653_12_gram428_run0_eq : (box36653_12_gram427_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram428_run0 := by decide +kernel

private theorem box36653_12_gram428_run : box36653_12_gram427_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram428_run0 :=
  box36653_12_gram428_run0_eq

private def box36653_12_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram428_run0 0 0 0 8 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram428_left : Option (Grid 11) := box36653_12_gram428_leftRows.map Grid.ofRows
private theorem box36653_12_gram428_left_eq : splitChild? row36653Orientation.signs box36653_12_gram428_run0 0 0 0 8 (150097408503960) false = box36653_12_gram428_left := by decide +kernel

private def box36653_12_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram428_run0 0 0 0 8 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram428_right : Option (Grid 11) := box36653_12_gram428_rightRows.map Grid.ofRows
private theorem box36653_12_gram428_right_eq : splitChild? row36653Orientation.signs box36653_12_gram428_run0 0 0 0 8 (150097408503960) true = box36653_12_gram428_right := by decide +kernel

private def box36653_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram428_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram429_run0 : Option (Grid 11) := box36653_12_gram429_run0Rows.map Grid.ofRows
private theorem box36653_12_gram429_run0_eq : (box36653_12_gram428_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram429_run0 := by decide +kernel

private theorem box36653_12_gram429_run : box36653_12_gram428_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram429_run0 :=
  box36653_12_gram429_run0_eq

private def box36653_12_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram429_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram429_left : Option (Grid 11) := box36653_12_gram429_leftRows.map Grid.ofRows
private theorem box36653_12_gram429_left_eq : splitChild? row36653Orientation.signs box36653_12_gram429_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram429_left := by decide +kernel

private def box36653_12_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram429_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram429_right : Option (Grid 11) := box36653_12_gram429_rightRows.map Grid.ofRows
private theorem box36653_12_gram429_right_eq : splitChild? row36653Orientation.signs box36653_12_gram429_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram429_right := by decide +kernel

private def box36653_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram429_left.bind (run row36653Orientation.signs 8 0xa052a285a154821054a882a581a54085))).map Grid.toRows)
private def box36653_12_gram430_run0 : Option (Grid 11) := box36653_12_gram430_run0Rows.map Grid.ofRows
private theorem box36653_12_gram430_run0_eq : (box36653_12_gram429_left.bind (run row36653Orientation.signs 8 0xa052a285a154821054a882a581a54085)) = box36653_12_gram430_run0 := by decide +kernel

private theorem box36653_12_gram430_run : box36653_12_gram429_left.bind (run row36653Orientation.signs 8 0xa052a285a154821054a882a581a54085) = box36653_12_gram430_run0 :=
  box36653_12_gram430_run0_eq

private def box36653_12_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram430_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram430_left : Option (Grid 11) := box36653_12_gram430_leftRows.map Grid.ofRows
private theorem box36653_12_gram430_left_eq : splitChild? row36653Orientation.signs box36653_12_gram430_run0 0 0 0 5 (125243122861795) false = box36653_12_gram430_left := by decide +kernel

private def box36653_12_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram430_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram430_right : Option (Grid 11) := box36653_12_gram430_rightRows.map Grid.ofRows
private theorem box36653_12_gram430_right_eq : splitChild? row36653Orientation.signs box36653_12_gram430_run0 0 0 0 5 (125243122861795) true = box36653_12_gram430_right := by decide +kernel

private def box36653_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram430_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram431_run0 : Option (Grid 11) := box36653_12_gram431_run0Rows.map Grid.ofRows
private theorem box36653_12_gram431_run0_eq : (box36653_12_gram430_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram431_run0 := by decide +kernel

private theorem box36653_12_gram431_run : box36653_12_gram430_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram431_run0 :=
  box36653_12_gram431_run0_eq

private def box36653_12_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram431_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram431_left : Option (Grid 11) := box36653_12_gram431_leftRows.map Grid.ofRows
private theorem box36653_12_gram431_left_eq : splitChild? row36653Orientation.signs box36653_12_gram431_run0 0 0 0 8 (125243122861795) false = box36653_12_gram431_left := by decide +kernel

private def box36653_12_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram431_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram431_right : Option (Grid 11) := box36653_12_gram431_rightRows.map Grid.ofRows
private theorem box36653_12_gram431_right_eq : splitChild? row36653Orientation.signs box36653_12_gram431_run0 0 0 0 8 (125243122861795) true = box36653_12_gram431_right := by decide +kernel

private def box36653_12_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram431_left.bind (run row36653Orientation.signs 8 0xa285a054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_12_gram432_run0 : Option (Grid 11) := box36653_12_gram432_run0Rows.map Grid.ofRows
private theorem box36653_12_gram432_run0_eq : (box36653_12_gram431_left.bind (run row36653Orientation.signs 8 0xa285a054a0528210a285a083318081508210)) = box36653_12_gram432_run0 := by decide +kernel

private def box36653_12_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram432_run0.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_12_gram432_run8 : Option (Grid 11) := box36653_12_gram432_run8Rows.map Grid.ofRows
private theorem box36653_12_gram432_run8_eq : (box36653_12_gram432_run0.bind (run row36653Orientation.signs 1 0xa285)) = box36653_12_gram432_run8 := by decide +kernel

private theorem box36653_12_gram432_run : box36653_12_gram431_left.bind (run row36653Orientation.signs 9 0xa285a054a0528210a285a083318081508210) = box36653_12_gram432_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa285a054a0528210a285a083318081508210 box36653_12_gram432_run0_eq (box36653_12_gram432_run8_eq)

private def box36653_12_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram432_run8 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram432_left : Option (Grid 11) := box36653_12_gram432_leftRows.map Grid.ofRows
private theorem box36653_12_gram432_left_eq : splitChild? row36653Orientation.signs box36653_12_gram432_run8 0 0 5 8 (-174951694146126) false = box36653_12_gram432_left := by decide +kernel

private def box36653_12_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram432_run8 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram432_right : Option (Grid 11) := box36653_12_gram432_rightRows.map Grid.ofRows
private theorem box36653_12_gram432_right_eq : splitChild? row36653Orientation.signs box36653_12_gram432_run8 0 0 5 8 (-174951694146126) true = box36653_12_gram432_right := by decide +kernel

private def box36653_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram432_left.bind (run row36653Orientation.signs 8 0x10a550a4a154a183a08354a0a380a36054a84085a054a0836052a32165805480a18031808150))).map Grid.toRows)
private def box36653_12_gram433_run0 : Option (Grid 11) := box36653_12_gram433_run0Rows.map Grid.ofRows
private theorem box36653_12_gram433_run0_eq : (box36653_12_gram432_left.bind (run row36653Orientation.signs 8 0x10a550a4a154a183a08354a0a380a36054a84085a054a0836052a32165805480a18031808150)) = box36653_12_gram433_run0 := by decide +kernel

private def box36653_12_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram433_run0.bind (run row36653Orientation.signs 8 0x10a550a4a154a183a08354a0a380a36054a84085a054))).map Grid.toRows)
private def box36653_12_gram433_run8 : Option (Grid 11) := box36653_12_gram433_run8Rows.map Grid.ofRows
private theorem box36653_12_gram433_run8_eq : (box36653_12_gram433_run0.bind (run row36653Orientation.signs 8 0x10a550a4a154a183a08354a0a380a36054a84085a054)) = box36653_12_gram433_run8 := by decide +kernel

private def box36653_12_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram433_run8.bind (run row36653Orientation.signs 3 0x10a550a4a154))).map Grid.toRows)
private def box36653_12_gram433_run16 : Option (Grid 11) := box36653_12_gram433_run16Rows.map Grid.ofRows
private theorem box36653_12_gram433_run16_eq : (box36653_12_gram433_run8.bind (run row36653Orientation.signs 3 0x10a550a4a154)) = box36653_12_gram433_run16 := by decide +kernel

private theorem box36653_12_gram433_run : box36653_12_gram432_left.bind (run row36653Orientation.signs 19 0x10a550a4a154a183a08354a0a380a36054a84085a054a0836052a32165805480a18031808150) = box36653_12_gram433_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x10a550a4a154a183a08354a0a380a36054a84085a054a0836052a32165805480a18031808150 box36653_12_gram433_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x10a550a4a154a183a08354a0a380a36054a84085a054 box36653_12_gram433_run8_eq (box36653_12_gram433_run16_eq))

def box36653_12_gram433 : Tree 11 := .close 19 0x10a550a4a154a183a08354a0a380a36054a84085a054a0836052a32165805480a18031808150
private theorem box36653_12_gram433_checked : box36653_12_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram433_run (by decide +kernel)

private def box36653_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram432_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a0836052a32165a8a285))).map Grid.toRows)
private def box36653_12_gram434_run0 : Option (Grid 11) := box36653_12_gram434_run0Rows.map Grid.ofRows
private theorem box36653_12_gram434_run0_eq : (box36653_12_gram432_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a0836052a32165a8a285)) = box36653_12_gram434_run0 := by decide +kernel

private def box36653_12_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram434_run0.bind (run row36653Orientation.signs 3 0xa054a08354a0))).map Grid.toRows)
private def box36653_12_gram434_run8 : Option (Grid 11) := box36653_12_gram434_run8Rows.map Grid.ofRows
private theorem box36653_12_gram434_run8_eq : (box36653_12_gram434_run0.bind (run row36653Orientation.signs 3 0xa054a08354a0)) = box36653_12_gram434_run8 := by decide +kernel

private theorem box36653_12_gram434_run : box36653_12_gram432_right.bind (run row36653Orientation.signs 11 0xa054a08354a0a360541040a5a0836052a32165a8a285) = box36653_12_gram434_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa054a08354a0a360541040a5a0836052a32165a8a285 box36653_12_gram434_run0_eq (box36653_12_gram434_run8_eq)

def box36653_12_gram434 : Tree 11 := .close 11 0xa054a08354a0a360541040a5a0836052a32165a8a285
private theorem box36653_12_gram434_checked : box36653_12_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram434_run (by decide +kernel)

def box36653_12_gram432 : Tree 11 := .split 9 0xa285a054a0528210a285a083318081508210 5 8 (-174951694146126) box36653_12_gram433 box36653_12_gram434
private theorem box36653_12_gram432_checked : box36653_12_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram432_run box36653_12_gram432_left_eq box36653_12_gram432_right_eq box36653_12_gram433_checked box36653_12_gram434_checked

private def box36653_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram431_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210))).map Grid.toRows)
private def box36653_12_gram435_run0 : Option (Grid 11) := box36653_12_gram435_run0Rows.map Grid.ofRows
private theorem box36653_12_gram435_run0_eq : (box36653_12_gram431_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210)) = box36653_12_gram435_run0 := by decide +kernel

private def box36653_12_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram435_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a3424380))).map Grid.toRows)
private def box36653_12_gram435_run8 : Option (Grid 11) := box36653_12_gram435_run8Rows.map Grid.ofRows
private theorem box36653_12_gram435_run8_eq : (box36653_12_gram435_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a3424380)) = box36653_12_gram435_run8 := by decide +kernel

private def box36653_12_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram435_run8.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_12_gram435_run16 : Option (Grid 11) := box36653_12_gram435_run16Rows.map Grid.ofRows
private theorem box36653_12_gram435_run16_eq : (box36653_12_gram435_run8.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_12_gram435_run16 := by decide +kernel

private theorem box36653_12_gram435_run : box36653_12_gram431_right.bind (run row36653Orientation.signs 19 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210) = box36653_12_gram435_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210 box36653_12_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a360a384a054a083a052a3424380 box36653_12_gram435_run8_eq (box36653_12_gram435_run16_eq))

def box36653_12_gram435 : Tree 11 := .close 19 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210
private theorem box36653_12_gram435_checked : box36653_12_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram431_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram435_run (by decide +kernel)

def box36653_12_gram431 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram432 box36653_12_gram435
private theorem box36653_12_gram431_checked : box36653_12_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram430_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram431_run box36653_12_gram431_left_eq box36653_12_gram431_right_eq box36653_12_gram432_checked box36653_12_gram435_checked

private def box36653_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram430_right.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a05464506520541082104210408560524051658081502150))).map Grid.toRows)
private def box36653_12_gram436_run0 : Option (Grid 11) := box36653_12_gram436_run0Rows.map Grid.ofRows
private theorem box36653_12_gram436_run0_eq : (box36653_12_gram430_right.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a05464506520541082104210408560524051658081502150)) = box36653_12_gram436_run0 := by decide +kernel

private def box36653_12_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram436_run0.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a054645065205410))).map Grid.toRows)
private def box36653_12_gram436_run8 : Option (Grid 11) := box36653_12_gram436_run8Rows.map Grid.ofRows
private theorem box36653_12_gram436_run8_eq : (box36653_12_gram436_run0.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a054645065205410)) = box36653_12_gram436_run8 := by decide +kernel

private def box36653_12_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram436_run8.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083))).map Grid.toRows)
private def box36653_12_gram436_run16 : Option (Grid 11) := box36653_12_gram436_run16Rows.map Grid.ofRows
private theorem box36653_12_gram436_run16_eq : (box36653_12_gram436_run8.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083)) = box36653_12_gram436_run16 := by decide +kernel

private def box36653_12_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram436_run16.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0))).map Grid.toRows)
private def box36653_12_gram436_run24 : Option (Grid 11) := box36653_12_gram436_run24Rows.map Grid.ofRows
private theorem box36653_12_gram436_run24_eq : (box36653_12_gram436_run16.bind (run row36653Orientation.signs 8 0xa23032a882a6a68585a4a2548254a05465a054a042a0)) = box36653_12_gram436_run24 := by decide +kernel

private def box36653_12_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram436_run24.bind (run row36653Orientation.signs 3 0xa23032a882a6))).map Grid.toRows)
private def box36653_12_gram436_run32 : Option (Grid 11) := box36653_12_gram436_run32Rows.map Grid.ofRows
private theorem box36653_12_gram436_run32_eq : (box36653_12_gram436_run24.bind (run row36653Orientation.signs 3 0xa23032a882a6)) = box36653_12_gram436_run32 := by decide +kernel

private theorem box36653_12_gram436_run : box36653_12_gram430_right.bind (run row36653Orientation.signs 35 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a05464506520541082104210408560524051658081502150) = box36653_12_gram436_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a05464506520541082104210408560524051658081502150 box36653_12_gram436_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a054645065205410 box36653_12_gram436_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083 box36653_12_gram436_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa23032a882a6a68585a4a2548254a05465a054a042a0 box36653_12_gram436_run24_eq (box36653_12_gram436_run32_eq))))

def box36653_12_gram436 : Tree 11 := .close 35 0xa23032a882a6a68585a4a2548254a05465a054a042a0a360a450a250a640541040a5a254a083a3604286a6858254a05464506520541082104210408560524051658081502150
private theorem box36653_12_gram436_checked : box36653_12_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram430_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram436_run (by decide +kernel)

def box36653_12_gram430 : Tree 11 := .split 8 0xa052a285a154821054a882a581a54085 0 5 (125243122861795) box36653_12_gram431 box36653_12_gram436
private theorem box36653_12_gram430_checked : box36653_12_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram429_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram430_run box36653_12_gram430_left_eq box36653_12_gram430_right_eq box36653_12_gram431_checked box36653_12_gram436_checked

private theorem box36653_12_gram437_run : box36653_12_gram429_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram429_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram429_right

private def box36653_12_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram429_right 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram437_left : Option (Grid 11) := box36653_12_gram437_leftRows.map Grid.ofRows
private theorem box36653_12_gram437_left_eq : splitChild? row36653Orientation.signs box36653_12_gram429_right 0 0 0 5 (125243122861795) false = box36653_12_gram437_left := by decide +kernel

private def box36653_12_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram429_right 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram437_right : Option (Grid 11) := box36653_12_gram437_rightRows.map Grid.ofRows
private theorem box36653_12_gram437_right_eq : splitChild? row36653Orientation.signs box36653_12_gram429_right 0 0 0 5 (125243122861795) true = box36653_12_gram437_right := by decide +kernel

private def box36653_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram437_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram438_run0 : Option (Grid 11) := box36653_12_gram438_run0Rows.map Grid.ofRows
private theorem box36653_12_gram438_run0_eq : (box36653_12_gram437_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram438_run0 := by decide +kernel

private theorem box36653_12_gram438_run : box36653_12_gram437_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram438_run0 :=
  box36653_12_gram438_run0_eq

private def box36653_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram438_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram438_left : Option (Grid 11) := box36653_12_gram438_leftRows.map Grid.ofRows
private theorem box36653_12_gram438_left_eq : splitChild? row36653Orientation.signs box36653_12_gram438_run0 0 0 0 8 (125243122861795) false = box36653_12_gram438_left := by decide +kernel

private def box36653_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram438_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram438_right : Option (Grid 11) := box36653_12_gram438_rightRows.map Grid.ofRows
private theorem box36653_12_gram438_right_eq : splitChild? row36653Orientation.signs box36653_12_gram438_run0 0 0 0 8 (125243122861795) true = box36653_12_gram438_right := by decide +kernel

private def box36653_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram438_left.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_12_gram439_run0 : Option (Grid 11) := box36653_12_gram439_run0Rows.map Grid.ofRows
private theorem box36653_12_gram439_run0_eq : (box36653_12_gram438_left.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_12_gram439_run0 := by decide +kernel

private theorem box36653_12_gram439_run : box36653_12_gram438_left.bind (run row36653Orientation.signs 2 0x82108150) = box36653_12_gram439_run0 :=
  box36653_12_gram439_run0_eq

private def box36653_12_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram439_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram439_left : Option (Grid 11) := box36653_12_gram439_leftRows.map Grid.ofRows
private theorem box36653_12_gram439_left_eq : splitChild? row36653Orientation.signs box36653_12_gram439_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram439_left := by decide +kernel

private def box36653_12_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram439_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram439_right : Option (Grid 11) := box36653_12_gram439_rightRows.map Grid.ofRows
private theorem box36653_12_gram439_right_eq : splitChild? row36653Orientation.signs box36653_12_gram439_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram439_right := by decide +kernel

private def box36653_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram439_left.bind (run row36653Orientation.signs 4 0xa285a05282108150))).map Grid.toRows)
private def box36653_12_gram440_run0 : Option (Grid 11) := box36653_12_gram440_run0Rows.map Grid.ofRows
private theorem box36653_12_gram440_run0_eq : (box36653_12_gram439_left.bind (run row36653Orientation.signs 4 0xa285a05282108150)) = box36653_12_gram440_run0 := by decide +kernel

private theorem box36653_12_gram440_run : box36653_12_gram439_left.bind (run row36653Orientation.signs 4 0xa285a05282108150) = box36653_12_gram440_run0 :=
  box36653_12_gram440_run0_eq

private def box36653_12_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram440_run0 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram440_left : Option (Grid 11) := box36653_12_gram440_leftRows.map Grid.ofRows
private theorem box36653_12_gram440_left_eq : splitChild? row36653Orientation.signs box36653_12_gram440_run0 0 0 0 5 (112815980040712) false = box36653_12_gram440_left := by decide +kernel

private def box36653_12_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram440_run0 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram440_right : Option (Grid 11) := box36653_12_gram440_rightRows.map Grid.ofRows
private theorem box36653_12_gram440_right_eq : splitChild? row36653Orientation.signs box36653_12_gram440_run0 0 0 0 5 (112815980040712) true = box36653_12_gram440_right := by decide +kernel

private def box36653_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram440_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150))).map Grid.toRows)
private def box36653_12_gram441_run0 : Option (Grid 11) := box36653_12_gram441_run0Rows.map Grid.ofRows
private theorem box36653_12_gram441_run0_eq : (box36653_12_gram440_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150)) = box36653_12_gram441_run0 := by decide +kernel

private theorem box36653_12_gram441_run : box36653_12_gram440_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150) = box36653_12_gram441_run0 :=
  box36653_12_gram441_run0_eq

def box36653_12_gram441 : Tree 11 := .close 8 0xa083a321a120a085a052318081502150
private theorem box36653_12_gram441_checked : box36653_12_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram440_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram441_run (by decide +kernel)

private def box36653_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram440_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210a285a0834051a3213180825081502150))).map Grid.toRows)
private def box36653_12_gram442_run0 : Option (Grid 11) := box36653_12_gram442_run0Rows.map Grid.ofRows
private theorem box36653_12_gram442_run0_eq : (box36653_12_gram440_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210a285a0834051a3213180825081502150)) = box36653_12_gram442_run0 := by decide +kernel

private def box36653_12_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram442_run0.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210))).map Grid.toRows)
private def box36653_12_gram442_run8 : Option (Grid 11) := box36653_12_gram442_run8Rows.map Grid.ofRows
private theorem box36653_12_gram442_run8_eq : (box36653_12_gram442_run0.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210)) = box36653_12_gram442_run8 := by decide +kernel

private def box36653_12_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram442_run8.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285))).map Grid.toRows)
private def box36653_12_gram442_run16 : Option (Grid 11) := box36653_12_gram442_run16Rows.map Grid.ofRows
private theorem box36653_12_gram442_run16_eq : (box36653_12_gram442_run8.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285)) = box36653_12_gram442_run16 := by decide +kernel

private def box36653_12_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram442_run16.bind (run row36653Orientation.signs 4 0x83a0a380a34080a5))).map Grid.toRows)
private def box36653_12_gram442_run24 : Option (Grid 11) := box36653_12_gram442_run24Rows.map Grid.ofRows
private theorem box36653_12_gram442_run24_eq : (box36653_12_gram442_run16.bind (run row36653Orientation.signs 4 0x83a0a380a34080a5)) = box36653_12_gram442_run24 := by decide +kernel

private theorem box36653_12_gram442_run : box36653_12_gram440_right.bind (run row36653Orientation.signs 28 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210a285a0834051a3213180825081502150) = box36653_12_gram442_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210a285a0834051a3213180825081502150 box36653_12_gram442_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210 box36653_12_gram442_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285 box36653_12_gram442_run16_eq (box36653_12_gram442_run24_eq)))

def box36653_12_gram442 : Tree 11 := .close 28 0x83a0a380a34080a5a085a08340a2a051a321a1204286a285a083a052a3214380a120821042103210a285a0834051a3213180825081502150
private theorem box36653_12_gram442_checked : box36653_12_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram440_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram442_run (by decide +kernel)

def box36653_12_gram440 : Tree 11 := .split 4 0xa285a05282108150 0 5 (112815980040712) box36653_12_gram441 box36653_12_gram442
private theorem box36653_12_gram440_checked : box36653_12_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram439_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram440_run box36653_12_gram440_left_eq box36653_12_gram440_right_eq box36653_12_gram441_checked box36653_12_gram442_checked

private def box36653_12_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram439_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_12_gram443_run0 : Option (Grid 11) := box36653_12_gram443_run0Rows.map Grid.ofRows
private theorem box36653_12_gram443_run0_eq : (box36653_12_gram439_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_12_gram443_run0 := by decide +kernel

private theorem box36653_12_gram443_run : box36653_12_gram439_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_12_gram443_run0 :=
  box36653_12_gram443_run0_eq

private def box36653_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram443_run0 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram443_left : Option (Grid 11) := box36653_12_gram443_leftRows.map Grid.ofRows
private theorem box36653_12_gram443_left_eq : splitChild? row36653Orientation.signs box36653_12_gram443_run0 0 0 0 5 (112815980040712) false = box36653_12_gram443_left := by decide +kernel

private def box36653_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram443_run0 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram443_right : Option (Grid 11) := box36653_12_gram443_rightRows.map Grid.ofRows
private theorem box36653_12_gram443_right_eq : splitChild? row36653Orientation.signs box36653_12_gram443_run0 0 0 0 5 (112815980040712) true = box36653_12_gram443_right := by decide +kernel

private def box36653_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram443_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150))).map Grid.toRows)
private def box36653_12_gram444_run0 : Option (Grid 11) := box36653_12_gram444_run0Rows.map Grid.ofRows
private theorem box36653_12_gram444_run0_eq : (box36653_12_gram443_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150)) = box36653_12_gram444_run0 := by decide +kernel

private theorem box36653_12_gram444_run : box36653_12_gram443_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150) = box36653_12_gram444_run0 :=
  box36653_12_gram444_run0_eq

def box36653_12_gram444 : Tree 11 := .close 8 0xa083a321a180a085a052318081502150
private theorem box36653_12_gram444_checked : box36653_12_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram443_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram444_run (by decide +kernel)

private def box36653_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram443_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a321a120a285a083a32182103210a185318081502150))).map Grid.toRows)
private def box36653_12_gram445_run0 : Option (Grid 11) := box36653_12_gram445_run0Rows.map Grid.ofRows
private theorem box36653_12_gram445_run0_eq : (box36653_12_gram443_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a321a120a285a083a32182103210a185318081502150)) = box36653_12_gram445_run0 := by decide +kernel

private def box36653_12_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram445_run0.bind (run row36653Orientation.signs 7 0x80a5a085a083a051a321a120a285))).map Grid.toRows)
private def box36653_12_gram445_run8 : Option (Grid 11) := box36653_12_gram445_run8Rows.map Grid.ofRows
private theorem box36653_12_gram445_run8_eq : (box36653_12_gram445_run0.bind (run row36653Orientation.signs 7 0x80a5a085a083a051a321a120a285)) = box36653_12_gram445_run8 := by decide +kernel

private theorem box36653_12_gram445_run : box36653_12_gram443_right.bind (run row36653Orientation.signs 15 0x80a5a085a083a051a321a120a285a083a32182103210a185318081502150) = box36653_12_gram445_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a085a083a051a321a120a285a083a32182103210a185318081502150 box36653_12_gram445_run0_eq (box36653_12_gram445_run8_eq)

def box36653_12_gram445 : Tree 11 := .close 15 0x80a5a085a083a051a321a120a285a083a32182103210a185318081502150
private theorem box36653_12_gram445_checked : box36653_12_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram443_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram445_run (by decide +kernel)

def box36653_12_gram443 : Tree 11 := .split 2 0xa052a285 0 5 (112815980040712) box36653_12_gram444 box36653_12_gram445
private theorem box36653_12_gram443_checked : box36653_12_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram439_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram443_run box36653_12_gram443_left_eq box36653_12_gram443_right_eq box36653_12_gram444_checked box36653_12_gram445_checked

def box36653_12_gram439 : Tree 11 := .split 2 0x82108150 5 8 (-125243122861796) box36653_12_gram440 box36653_12_gram443
private theorem box36653_12_gram439_checked : box36653_12_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram438_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram439_run box36653_12_gram439_left_eq box36653_12_gram439_right_eq box36653_12_gram440_checked box36653_12_gram443_checked

private theorem box36653_12_gram446_run : box36653_12_gram438_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram438_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram438_right

private def box36653_12_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram438_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram446_left : Option (Grid 11) := box36653_12_gram446_leftRows.map Grid.ofRows
private theorem box36653_12_gram446_left_eq : splitChild? row36653Orientation.signs box36653_12_gram438_right 0 0 5 8 (-125243122861796) false = box36653_12_gram446_left := by decide +kernel

private def box36653_12_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram438_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram446_right : Option (Grid 11) := box36653_12_gram446_rightRows.map Grid.ofRows
private theorem box36653_12_gram446_right_eq : splitChild? row36653Orientation.signs box36653_12_gram438_right 0 0 5 8 (-125243122861796) true = box36653_12_gram446_right := by decide +kernel

private def box36653_12_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram446_left.bind (run row36653Orientation.signs 8 0x3260a052605264a8a685a2856582438053108210408531808150))).map Grid.toRows)
private def box36653_12_gram447_run0 : Option (Grid 11) := box36653_12_gram447_run0Rows.map Grid.ofRows
private theorem box36653_12_gram447_run0_eq : (box36653_12_gram446_left.bind (run row36653Orientation.signs 8 0x3260a052605264a8a685a2856582438053108210408531808150)) = box36653_12_gram447_run0 := by decide +kernel

private def box36653_12_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram447_run0.bind (run row36653Orientation.signs 5 0x3260a052605264a8a685))).map Grid.toRows)
private def box36653_12_gram447_run8 : Option (Grid 11) := box36653_12_gram447_run8Rows.map Grid.ofRows
private theorem box36653_12_gram447_run8_eq : (box36653_12_gram447_run0.bind (run row36653Orientation.signs 5 0x3260a052605264a8a685)) = box36653_12_gram447_run8 := by decide +kernel

private theorem box36653_12_gram447_run : box36653_12_gram446_left.bind (run row36653Orientation.signs 13 0x3260a052605264a8a685a2856582438053108210408531808150) = box36653_12_gram447_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3260a052605264a8a685a2856582438053108210408531808150 box36653_12_gram447_run0_eq (box36653_12_gram447_run8_eq)

private def box36653_12_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram447_run8 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram447_left : Option (Grid 11) := box36653_12_gram447_leftRows.map Grid.ofRows
private theorem box36653_12_gram447_left_eq : splitChild? row36653Orientation.signs box36653_12_gram447_run8 0 0 0 5 (112815980040712) false = box36653_12_gram447_left := by decide +kernel

private def box36653_12_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram447_run8 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram447_right : Option (Grid 11) := box36653_12_gram447_rightRows.map Grid.ofRows
private theorem box36653_12_gram447_right_eq : splitChild? row36653Orientation.signs box36653_12_gram447_run8 0 0 0 5 (112815980040712) true = box36653_12_gram447_right := by decide +kernel

private def box36653_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram447_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a083a34242104286a2855380536082502150))).map Grid.toRows)
private def box36653_12_gram448_run0 : Option (Grid 11) := box36653_12_gram448_run0Rows.map Grid.ofRows
private theorem box36653_12_gram448_run0_eq : (box36653_12_gram447_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a083a34242104286a2855380536082502150)) = box36653_12_gram448_run0 := by decide +kernel

private def box36653_12_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram448_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a083))).map Grid.toRows)
private def box36653_12_gram448_run8 : Option (Grid 11) := box36653_12_gram448_run8Rows.map Grid.ofRows
private theorem box36653_12_gram448_run8_eq : (box36653_12_gram448_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a083)) = box36653_12_gram448_run8 := by decide +kernel

private def box36653_12_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram448_run8.bind (run row36653Orientation.signs 3 0x30a880a5a085))).map Grid.toRows)
private def box36653_12_gram448_run16 : Option (Grid 11) := box36653_12_gram448_run16Rows.map Grid.ofRows
private theorem box36653_12_gram448_run16_eq : (box36653_12_gram448_run8.bind (run row36653Orientation.signs 3 0x30a880a5a085)) = box36653_12_gram448_run16 := by decide +kernel

private theorem box36653_12_gram448_run : box36653_12_gram447_left.bind (run row36653Orientation.signs 19 0x30a880a5a085a054a083a35154313150a12053a8a083a34242104286a2855380536082502150) = box36653_12_gram448_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x30a880a5a085a054a083a35154313150a12053a8a083a34242104286a2855380536082502150 box36653_12_gram448_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x30a880a5a085a054a083a35154313150a12053a8a083 box36653_12_gram448_run8_eq (box36653_12_gram448_run16_eq))

def box36653_12_gram448 : Tree 11 := .close 19 0x30a880a5a085a054a083a35154313150a12053a8a083a34242104286a2855380536082502150
private theorem box36653_12_gram448_checked : box36653_12_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram447_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram448_run (by decide +kernel)

private def box36653_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram447_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321318081502150))).map Grid.toRows)
private def box36653_12_gram449_run0 : Option (Grid 11) := box36653_12_gram449_run0Rows.map Grid.ofRows
private theorem box36653_12_gram449_run0_eq : (box36653_12_gram447_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321318081502150)) = box36653_12_gram449_run0 := by decide +kernel

private def box36653_12_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram449_run0.bind (run row36653Orientation.signs 3 0x3250532053a8))).map Grid.toRows)
private def box36653_12_gram449_run8 : Option (Grid 11) := box36653_12_gram449_run8Rows.map Grid.ofRows
private theorem box36653_12_gram449_run8_eq : (box36653_12_gram449_run0.bind (run row36653Orientation.signs 3 0x3250532053a8)) = box36653_12_gram449_run8 := by decide +kernel

private theorem box36653_12_gram449_run : box36653_12_gram447_right.bind (run row36653Orientation.signs 11 0x3250532053a832a8a360a0836052a321318081502150) = box36653_12_gram449_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x3250532053a832a8a360a0836052a321318081502150 box36653_12_gram449_run0_eq (box36653_12_gram449_run8_eq)

def box36653_12_gram449 : Tree 11 := .close 11 0x3250532053a832a8a360a0836052a321318081502150
private theorem box36653_12_gram449_checked : box36653_12_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram447_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram449_run (by decide +kernel)

def box36653_12_gram447 : Tree 11 := .split 13 0x3260a052605264a8a685a2856582438053108210408531808150 0 5 (112815980040712) box36653_12_gram448 box36653_12_gram449
private theorem box36653_12_gram447_checked : box36653_12_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram446_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram447_run box36653_12_gram447_left_eq box36653_12_gram447_right_eq box36653_12_gram448_checked box36653_12_gram449_checked

private def box36653_12_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram446_right.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18531808150))).map Grid.toRows)
private def box36653_12_gram450_run0 : Option (Grid 11) := box36653_12_gram450_run0Rows.map Grid.ofRows
private theorem box36653_12_gram450_run0_eq : (box36653_12_gram446_right.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18531808150)) = box36653_12_gram450_run0 := by decide +kernel

private theorem box36653_12_gram450_run : box36653_12_gram446_right.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18531808150) = box36653_12_gram450_run0 :=
  box36653_12_gram450_run0_eq

private def box36653_12_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram450_run0 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram450_left : Option (Grid 11) := box36653_12_gram450_leftRows.map Grid.ofRows
private theorem box36653_12_gram450_left_eq : splitChild? row36653Orientation.signs box36653_12_gram450_run0 0 0 0 5 (112815980040712) false = box36653_12_gram450_left := by decide +kernel

private def box36653_12_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram450_run0 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram450_right : Option (Grid 11) := box36653_12_gram450_rightRows.map Grid.ofRows
private theorem box36653_12_gram450_right_eq : splitChild? row36653Orientation.signs box36653_12_gram450_run0 0 0 0 5 (112815980040712) true = box36653_12_gram450_right := by decide +kernel

private def box36653_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram450_left.bind (run row36653Orientation.signs 8 0x53a8a365a6826582a3218210321053a8a18553803180815021505310))).map Grid.toRows)
private def box36653_12_gram451_run0 : Option (Grid 11) := box36653_12_gram451_run0Rows.map Grid.ofRows
private theorem box36653_12_gram451_run0_eq : (box36653_12_gram450_left.bind (run row36653Orientation.signs 8 0x53a8a365a6826582a3218210321053a8a18553803180815021505310)) = box36653_12_gram451_run0 := by decide +kernel

private def box36653_12_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram451_run0.bind (run row36653Orientation.signs 6 0x53a8a365a6826582a3218210))).map Grid.toRows)
private def box36653_12_gram451_run8 : Option (Grid 11) := box36653_12_gram451_run8Rows.map Grid.ofRows
private theorem box36653_12_gram451_run8_eq : (box36653_12_gram451_run0.bind (run row36653Orientation.signs 6 0x53a8a365a6826582a3218210)) = box36653_12_gram451_run8 := by decide +kernel

private theorem box36653_12_gram451_run : box36653_12_gram450_left.bind (run row36653Orientation.signs 14 0x53a8a365a6826582a3218210321053a8a18553803180815021505310) = box36653_12_gram451_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a365a6826582a3218210321053a8a18553803180815021505310 box36653_12_gram451_run0_eq (box36653_12_gram451_run8_eq)

def box36653_12_gram451 : Tree 11 := .close 14 0x53a8a365a6826582a3218210321053a8a18553803180815021505310
private theorem box36653_12_gram451_checked : box36653_12_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram450_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram451_run (by decide +kernel)

private def box36653_12_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram450_right.bind (run row36653Orientation.signs 8 0x8350853053a8a32153805320a1203210a285a185a083a3213180825081502150))).map Grid.toRows)
private def box36653_12_gram452_run0 : Option (Grid 11) := box36653_12_gram452_run0Rows.map Grid.ofRows
private theorem box36653_12_gram452_run0_eq : (box36653_12_gram450_right.bind (run row36653Orientation.signs 8 0x8350853053a8a32153805320a1203210a285a185a083a3213180825081502150)) = box36653_12_gram452_run0 := by decide +kernel

private def box36653_12_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram452_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a32153805320a1203210))).map Grid.toRows)
private def box36653_12_gram452_run8 : Option (Grid 11) := box36653_12_gram452_run8Rows.map Grid.ofRows
private theorem box36653_12_gram452_run8_eq : (box36653_12_gram452_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a32153805320a1203210)) = box36653_12_gram452_run8 := by decide +kernel

private theorem box36653_12_gram452_run : box36653_12_gram450_right.bind (run row36653Orientation.signs 16 0x8350853053a8a32153805320a1203210a285a185a083a3213180825081502150) = box36653_12_gram452_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8350853053a8a32153805320a1203210a285a185a083a3213180825081502150 box36653_12_gram452_run0_eq (box36653_12_gram452_run8_eq)

def box36653_12_gram452 : Tree 11 := .close 16 0x8350853053a8a32153805320a1203210a285a185a083a3213180825081502150
private theorem box36653_12_gram452_checked : box36653_12_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram450_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram452_run (by decide +kernel)

def box36653_12_gram450 : Tree 11 := .split 7 0xa285a0528210a285a18531808150 0 5 (112815980040712) box36653_12_gram451 box36653_12_gram452
private theorem box36653_12_gram450_checked : box36653_12_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram446_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram450_run box36653_12_gram450_left_eq box36653_12_gram450_right_eq box36653_12_gram451_checked box36653_12_gram452_checked

def box36653_12_gram446 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram447 box36653_12_gram450
private theorem box36653_12_gram446_checked : box36653_12_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram438_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram446_run box36653_12_gram446_left_eq box36653_12_gram446_right_eq box36653_12_gram447_checked box36653_12_gram450_checked

def box36653_12_gram438 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram439 box36653_12_gram446
private theorem box36653_12_gram438_checked : box36653_12_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram437_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram438_run box36653_12_gram438_left_eq box36653_12_gram438_right_eq box36653_12_gram439_checked box36653_12_gram446_checked

private def box36653_12_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram437_right.bind (run row36653Orientation.signs 3 0x425140512150))).map Grid.toRows)
private def box36653_12_gram453_run0 : Option (Grid 11) := box36653_12_gram453_run0Rows.map Grid.ofRows
private theorem box36653_12_gram453_run0_eq : (box36653_12_gram437_right.bind (run row36653Orientation.signs 3 0x425140512150)) = box36653_12_gram453_run0 := by decide +kernel

private theorem box36653_12_gram453_run : box36653_12_gram437_right.bind (run row36653Orientation.signs 3 0x425140512150) = box36653_12_gram453_run0 :=
  box36653_12_gram453_run0_eq

private def box36653_12_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram453_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram453_left : Option (Grid 11) := box36653_12_gram453_leftRows.map Grid.ofRows
private theorem box36653_12_gram453_left_eq : splitChild? row36653Orientation.signs box36653_12_gram453_run0 0 0 0 8 (125243122861795) false = box36653_12_gram453_left := by decide +kernel

private def box36653_12_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram453_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram453_right : Option (Grid 11) := box36653_12_gram453_rightRows.map Grid.ofRows
private theorem box36653_12_gram453_right_eq : splitChild? row36653Orientation.signs box36653_12_gram453_run0 0 0 0 8 (125243122861795) true = box36653_12_gram453_right := by decide +kernel

private theorem box36653_12_gram454_run : box36653_12_gram453_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram453_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram453_left

private def box36653_12_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram453_left 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram454_left : Option (Grid 11) := box36653_12_gram454_leftRows.map Grid.ofRows
private theorem box36653_12_gram454_left_eq : splitChild? row36653Orientation.signs box36653_12_gram453_left 0 0 5 8 (-125243122861796) false = box36653_12_gram454_left := by decide +kernel

private def box36653_12_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram453_left 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram454_right : Option (Grid 11) := box36653_12_gram454_rightRows.map Grid.ofRows
private theorem box36653_12_gram454_right_eq : splitChild? row36653Orientation.signs box36653_12_gram453_left 0 0 5 8 (-125243122861796) true = box36653_12_gram454_right := by decide +kernel

private def box36653_12_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram454_left.bind (run row36653Orientation.signs 8 0xa083a052a285a38443808210408560526580))).map Grid.toRows)
private def box36653_12_gram455_run0 : Option (Grid 11) := box36653_12_gram455_run0Rows.map Grid.ofRows
private theorem box36653_12_gram455_run0_eq : (box36653_12_gram454_left.bind (run row36653Orientation.signs 8 0xa083a052a285a38443808210408560526580)) = box36653_12_gram455_run0 := by decide +kernel

private def box36653_12_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram455_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram455_run8 : Option (Grid 11) := box36653_12_gram455_run8Rows.map Grid.ofRows
private theorem box36653_12_gram455_run8_eq : (box36653_12_gram455_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram455_run8 := by decide +kernel

private theorem box36653_12_gram455_run : box36653_12_gram454_left.bind (run row36653Orientation.signs 9 0xa083a052a285a38443808210408560526580) = box36653_12_gram455_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a052a285a38443808210408560526580 box36653_12_gram455_run0_eq (box36653_12_gram455_run8_eq)

private def box36653_12_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram455_run8 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram455_left : Option (Grid 11) := box36653_12_gram455_leftRows.map Grid.ofRows
private theorem box36653_12_gram455_left_eq : splitChild? row36653Orientation.signs box36653_12_gram455_run8 0 0 0 5 (137670265682877) false = box36653_12_gram455_left := by decide +kernel

private def box36653_12_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram455_run8 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram455_right : Option (Grid 11) := box36653_12_gram455_rightRows.map Grid.ofRows
private theorem box36653_12_gram455_right_eq : splitChild? row36653Orientation.signs box36653_12_gram455_run8 0 0 0 5 (137670265682877) true = box36653_12_gram455_right := by decide +kernel

private def box36653_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram455_left.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3424286a285a08364a08250a3408210a685a054a052548081502150))).map Grid.toRows)
private def box36653_12_gram456_run0 : Option (Grid 11) := box36653_12_gram456_run0Rows.map Grid.ofRows
private theorem box36653_12_gram456_run0_eq : (box36653_12_gram455_left.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3424286a285a08364a08250a3408210a685a054a052548081502150)) = box36653_12_gram456_run0 := by decide +kernel

private def box36653_12_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram456_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3424286a285a08364a08250))).map Grid.toRows)
private def box36653_12_gram456_run8 : Option (Grid 11) := box36653_12_gram456_run8Rows.map Grid.ofRows
private theorem box36653_12_gram456_run8_eq : (box36653_12_gram456_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3424286a285a08364a08250)) = box36653_12_gram456_run8 := by decide +kernel

private def box36653_12_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram456_run8.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_12_gram456_run16 : Option (Grid 11) := box36653_12_gram456_run16Rows.map Grid.ofRows
private theorem box36653_12_gram456_run16_eq : (box36653_12_gram456_run8.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_12_gram456_run16 := by decide +kernel

private theorem box36653_12_gram456_run : box36653_12_gram455_left.bind (run row36653Orientation.signs 19 0xa450541040a5a08340a2a3424286a285a08364a08250a3408210a685a054a052548081502150) = box36653_12_gram456_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa450541040a5a08340a2a3424286a285a08364a08250a3408210a685a054a052548081502150 box36653_12_gram456_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a08340a2a3424286a285a08364a08250 box36653_12_gram456_run8_eq (box36653_12_gram456_run16_eq))

def box36653_12_gram456 : Tree 11 := .close 19 0xa450541040a5a08340a2a3424286a285a08364a08250a3408210a685a054a052548081502150
private theorem box36653_12_gram456_checked : box36653_12_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram455_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram456_run (by decide +kernel)

private def box36653_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram455_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a360a6854085a0546052405165805480))).map Grid.toRows)
private def box36653_12_gram457_run0 : Option (Grid 11) := box36653_12_gram457_run0Rows.map Grid.ofRows
private theorem box36653_12_gram457_run0_eq : (box36653_12_gram455_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a360a6854085a0546052405165805480)) = box36653_12_gram457_run0 := by decide +kernel

private def box36653_12_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram457_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a0835480))).map Grid.toRows)
private def box36653_12_gram457_run8 : Option (Grid 11) := box36653_12_gram457_run8Rows.map Grid.ofRows
private theorem box36653_12_gram457_run8_eq : (box36653_12_gram457_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a0835480)) = box36653_12_gram457_run8 := by decide +kernel

private theorem box36653_12_gram457_run : box36653_12_gram455_right.bind (run row36653Orientation.signs 13 0xa450541040a5a0835480a360a6854085a0546052405165805480) = box36653_12_gram457_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa450541040a5a0835480a360a6854085a0546052405165805480 box36653_12_gram457_run0_eq (box36653_12_gram457_run8_eq)

def box36653_12_gram457 : Tree 11 := .close 13 0xa450541040a5a0835480a360a6854085a0546052405165805480
private theorem box36653_12_gram457_checked : box36653_12_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram455_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram457_run (by decide +kernel)

def box36653_12_gram455 : Tree 11 := .split 9 0xa083a052a285a38443808210408560526580 0 5 (137670265682877) box36653_12_gram456 box36653_12_gram457
private theorem box36653_12_gram455_checked : box36653_12_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram454_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram455_run box36653_12_gram455_left_eq box36653_12_gram455_right_eq box36653_12_gram456_checked box36653_12_gram457_checked

private theorem box36653_12_gram458_run : box36653_12_gram454_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram454_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram454_right

private def box36653_12_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram454_right 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram458_left : Option (Grid 11) := box36653_12_gram458_leftRows.map Grid.ofRows
private theorem box36653_12_gram458_left_eq : splitChild? row36653Orientation.signs box36653_12_gram454_right 0 0 0 5 (137670265682877) false = box36653_12_gram458_left := by decide +kernel

private def box36653_12_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram454_right 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram458_right : Option (Grid 11) := box36653_12_gram458_rightRows.map Grid.ofRows
private theorem box36653_12_gram458_right_eq : splitChild? row36653Orientation.signs box36653_12_gram454_right 0 0 0 5 (137670265682877) true = box36653_12_gram458_right := by decide +kernel

private def box36653_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram458_left.bind (run row36653Orientation.signs 8 0x53a8a321a285a052532082103210a285a185318081502150))).map Grid.toRows)
private def box36653_12_gram459_run0 : Option (Grid 11) := box36653_12_gram459_run0Rows.map Grid.ofRows
private theorem box36653_12_gram459_run0_eq : (box36653_12_gram458_left.bind (run row36653Orientation.signs 8 0x53a8a321a285a052532082103210a285a185318081502150)) = box36653_12_gram459_run0 := by decide +kernel

private def box36653_12_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram459_run0.bind (run row36653Orientation.signs 4 0x53a8a321a285a052))).map Grid.toRows)
private def box36653_12_gram459_run8 : Option (Grid 11) := box36653_12_gram459_run8Rows.map Grid.ofRows
private theorem box36653_12_gram459_run8_eq : (box36653_12_gram459_run0.bind (run row36653Orientation.signs 4 0x53a8a321a285a052)) = box36653_12_gram459_run8 := by decide +kernel

private theorem box36653_12_gram459_run : box36653_12_gram458_left.bind (run row36653Orientation.signs 12 0x53a8a321a285a052532082103210a285a185318081502150) = box36653_12_gram459_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a321a285a052532082103210a285a185318081502150 box36653_12_gram459_run0_eq (box36653_12_gram459_run8_eq)

private def box36653_12_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram459_run8 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram459_left : Option (Grid 11) := box36653_12_gram459_leftRows.map Grid.ofRows
private theorem box36653_12_gram459_left_eq : splitChild? row36653Orientation.signs box36653_12_gram459_run8 0 0 0 8 (112815980040712) false = box36653_12_gram459_left := by decide +kernel

private def box36653_12_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram459_run8 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram459_right : Option (Grid 11) := box36653_12_gram459_rightRows.map Grid.ofRows
private theorem box36653_12_gram459_right_eq : splitChild? row36653Orientation.signs box36653_12_gram459_run8 0 0 0 8 (112815980040712) true = box36653_12_gram459_right := by decide +kernel

private def box36653_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram459_left.bind (run row36653Orientation.signs 7 0x8350853053a8a321538031808150))).map Grid.toRows)
private def box36653_12_gram460_run0 : Option (Grid 11) := box36653_12_gram460_run0Rows.map Grid.ofRows
private theorem box36653_12_gram460_run0_eq : (box36653_12_gram459_left.bind (run row36653Orientation.signs 7 0x8350853053a8a321538031808150)) = box36653_12_gram460_run0 := by decide +kernel

private theorem box36653_12_gram460_run : box36653_12_gram459_left.bind (run row36653Orientation.signs 7 0x8350853053a8a321538031808150) = box36653_12_gram460_run0 :=
  box36653_12_gram460_run0_eq

def box36653_12_gram460 : Tree 11 := .close 7 0x8350853053a8a321538031808150
private theorem box36653_12_gram460_checked : box36653_12_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram459_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram460_run (by decide +kernel)

private def box36653_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram459_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a0835431a321438031808150))).map Grid.toRows)
private def box36653_12_gram461_run0 : Option (Grid 11) := box36653_12_gram461_run0Rows.map Grid.ofRows
private theorem box36653_12_gram461_run0_eq : (box36653_12_gram459_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a0835431a321438031808150)) = box36653_12_gram461_run0 := by decide +kernel

private def box36653_12_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram461_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_12_gram461_run8 : Option (Grid 11) := box36653_12_gram461_run8Rows.map Grid.ofRows
private theorem box36653_12_gram461_run8_eq : (box36653_12_gram461_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_12_gram461_run8 := by decide +kernel

private theorem box36653_12_gram461_run : box36653_12_gram459_right.bind (run row36653Orientation.signs 9 0x80a5a085a054a0835431a321438031808150) = box36653_12_gram461_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a054a0835431a321438031808150 box36653_12_gram461_run0_eq (box36653_12_gram461_run8_eq)

def box36653_12_gram461 : Tree 11 := .close 9 0x80a5a085a054a0835431a321438031808150
private theorem box36653_12_gram461_checked : box36653_12_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram459_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram461_run (by decide +kernel)

def box36653_12_gram459 : Tree 11 := .split 12 0x53a8a321a285a052532082103210a285a185318081502150 0 8 (112815980040712) box36653_12_gram460 box36653_12_gram461
private theorem box36653_12_gram459_checked : box36653_12_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram458_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram459_run box36653_12_gram459_left_eq box36653_12_gram459_right_eq box36653_12_gram460_checked box36653_12_gram461_checked

private def box36653_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram458_right.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a28561846483603242314380532031208210321040513180825081502150))).map Grid.toRows)
private def box36653_12_gram462_run0 : Option (Grid 11) := box36653_12_gram462_run0Rows.map Grid.ofRows
private theorem box36653_12_gram462_run0_eq : (box36653_12_gram458_right.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a28561846483603242314380532031208210321040513180825081502150)) = box36653_12_gram462_run0 := by decide +kernel

private def box36653_12_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram462_run0.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a285618464836032423143805320))).map Grid.toRows)
private def box36653_12_gram462_run8 : Option (Grid 11) := box36653_12_gram462_run8Rows.map Grid.ofRows
private theorem box36653_12_gram462_run8_eq : (box36653_12_gram462_run0.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a285618464836032423143805320)) = box36653_12_gram462_run8 := by decide +kernel

private def box36653_12_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram462_run8.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a34264316120))).map Grid.toRows)
private def box36653_12_gram462_run16 : Option (Grid 11) := box36653_12_gram462_run16Rows.map Grid.ofRows
private theorem box36653_12_gram462_run16_eq : (box36653_12_gram462_run8.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a34264316120)) = box36653_12_gram462_run16 := by decide +kernel

private def box36653_12_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram462_run16.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342))).map Grid.toRows)
private def box36653_12_gram462_run24 : Option (Grid 11) := box36653_12_gram462_run24Rows.map Grid.ofRows
private theorem box36653_12_gram462_run24_eq : (box36653_12_gram462_run16.bind (run row36653Orientation.signs 8 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342)) = box36653_12_gram462_run24 := by decide +kernel

private def box36653_12_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram462_run24.bind (run row36653Orientation.signs 6 0xa085a0838053a351a0515380))).map Grid.toRows)
private def box36653_12_gram462_run32 : Option (Grid 11) := box36653_12_gram462_run32Rows.map Grid.ofRows
private theorem box36653_12_gram462_run32_eq : (box36653_12_gram462_run24.bind (run row36653Orientation.signs 6 0xa085a0838053a351a0515380)) = box36653_12_gram462_run32 := by decide +kernel

private theorem box36653_12_gram462_run : box36653_12_gram458_right.bind (run row36653Orientation.signs 38 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a28561846483603242314380532031208210321040513180825081502150) = box36653_12_gram462_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a28561846483603242314380532031208210321040513180825081502150 box36653_12_gram462_run0_eq (run_from_eq row36653Orientation.signs 8 22 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a285618464836032423143805320 box36653_12_gram462_run8_eq (run_from_eq row36653Orientation.signs 8 14 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a34264316120 box36653_12_gram462_run16_eq (run_from_eq row36653Orientation.signs 8 6 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342 box36653_12_gram462_run24_eq (box36653_12_gram462_run32_eq))))

def box36653_12_gram462 : Tree 11 := .close 38 0xa085a0838053a351a0515380536031506520a12053a8a0836052a342653153a842866184a052a342643161204286a28561846483603242314380532031208210321040513180825081502150
private theorem box36653_12_gram462_checked : box36653_12_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram458_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram462_run (by decide +kernel)

def box36653_12_gram458 : Tree 11 := .split 0 0x0 0 5 (137670265682877) box36653_12_gram459 box36653_12_gram462
private theorem box36653_12_gram458_checked : box36653_12_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram454_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram458_run box36653_12_gram458_left_eq box36653_12_gram458_right_eq box36653_12_gram459_checked box36653_12_gram462_checked

def box36653_12_gram454 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram455 box36653_12_gram458
private theorem box36653_12_gram454_checked : box36653_12_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram453_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram454_run box36653_12_gram454_left_eq box36653_12_gram454_right_eq box36653_12_gram455_checked box36653_12_gram458_checked

private def box36653_12_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram453_right.bind (run row36653Orientation.signs 8 0xa052605265a8a285a384a643438053108210408531808150))).map Grid.toRows)
private def box36653_12_gram463_run0 : Option (Grid 11) := box36653_12_gram463_run0Rows.map Grid.ofRows
private theorem box36653_12_gram463_run0_eq : (box36653_12_gram453_right.bind (run row36653Orientation.signs 8 0xa052605265a8a285a384a643438053108210408531808150)) = box36653_12_gram463_run0 := by decide +kernel

private def box36653_12_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram463_run0.bind (run row36653Orientation.signs 4 0xa052605265a8a285))).map Grid.toRows)
private def box36653_12_gram463_run8 : Option (Grid 11) := box36653_12_gram463_run8Rows.map Grid.ofRows
private theorem box36653_12_gram463_run8_eq : (box36653_12_gram463_run0.bind (run row36653Orientation.signs 4 0xa052605265a8a285)) = box36653_12_gram463_run8 := by decide +kernel

private theorem box36653_12_gram463_run : box36653_12_gram453_right.bind (run row36653Orientation.signs 12 0xa052605265a8a285a384a643438053108210408531808150) = box36653_12_gram463_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa052605265a8a285a384a643438053108210408531808150 box36653_12_gram463_run0_eq (box36653_12_gram463_run8_eq)

private def box36653_12_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram463_run8 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram463_left : Option (Grid 11) := box36653_12_gram463_leftRows.map Grid.ofRows
private theorem box36653_12_gram463_left_eq : splitChild? row36653Orientation.signs box36653_12_gram463_run8 0 0 5 8 (-125243122861796) false = box36653_12_gram463_left := by decide +kernel

private def box36653_12_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram463_run8 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram463_right : Option (Grid 11) := box36653_12_gram463_rightRows.map Grid.ofRows
private theorem box36653_12_gram463_right_eq : splitChild? row36653Orientation.signs box36653_12_gram463_run8 0 0 5 8 (-125243122861796) true = box36653_12_gram463_right := by decide +kernel

private def box36653_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram463_left.bind (run row36653Orientation.signs 8 0x6453653254a0a45063504350541053a840a5a054a083a3605360326065205410a6854085a054605265805480))).map Grid.toRows)
private def box36653_12_gram464_run0 : Option (Grid 11) := box36653_12_gram464_run0Rows.map Grid.ofRows
private theorem box36653_12_gram464_run0_eq : (box36653_12_gram463_left.bind (run row36653Orientation.signs 8 0x6453653254a0a45063504350541053a840a5a054a083a3605360326065205410a6854085a054605265805480)) = box36653_12_gram464_run0 := by decide +kernel

private def box36653_12_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram464_run0.bind (run row36653Orientation.signs 8 0x6453653254a0a45063504350541053a840a5a054a083a36053603260))).map Grid.toRows)
private def box36653_12_gram464_run8 : Option (Grid 11) := box36653_12_gram464_run8Rows.map Grid.ofRows
private theorem box36653_12_gram464_run8_eq : (box36653_12_gram464_run0.bind (run row36653Orientation.signs 8 0x6453653254a0a45063504350541053a840a5a054a083a36053603260)) = box36653_12_gram464_run8 := by decide +kernel

private def box36653_12_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram464_run8.bind (run row36653Orientation.signs 6 0x6453653254a0a45063504350))).map Grid.toRows)
private def box36653_12_gram464_run16 : Option (Grid 11) := box36653_12_gram464_run16Rows.map Grid.ofRows
private theorem box36653_12_gram464_run16_eq : (box36653_12_gram464_run8.bind (run row36653Orientation.signs 6 0x6453653254a0a45063504350)) = box36653_12_gram464_run16 := by decide +kernel

private theorem box36653_12_gram464_run : box36653_12_gram463_left.bind (run row36653Orientation.signs 22 0x6453653254a0a45063504350541053a840a5a054a083a3605360326065205410a6854085a054605265805480) = box36653_12_gram464_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6453653254a0a45063504350541053a840a5a054a083a3605360326065205410a6854085a054605265805480 box36653_12_gram464_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x6453653254a0a45063504350541053a840a5a054a083a36053603260 box36653_12_gram464_run8_eq (box36653_12_gram464_run16_eq))

def box36653_12_gram464 : Tree 11 := .close 22 0x6453653254a0a45063504350541053a840a5a054a083a3605360326065205410a6854085a054605265805480
private theorem box36653_12_gram464_checked : box36653_12_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram463_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram464_run (by decide +kernel)

private def box36653_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram463_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram465_run0 : Option (Grid 11) := box36653_12_gram465_run0Rows.map Grid.ofRows
private theorem box36653_12_gram465_run0_eq : (box36653_12_gram463_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram465_run0 := by decide +kernel

private theorem box36653_12_gram465_run : box36653_12_gram463_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram465_run0 :=
  box36653_12_gram465_run0_eq

private def box36653_12_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram465_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram465_left : Option (Grid 11) := box36653_12_gram465_leftRows.map Grid.ofRows
private theorem box36653_12_gram465_left_eq : splitChild? row36653Orientation.signs box36653_12_gram465_run0 0 0 0 5 (137670265682877) false = box36653_12_gram465_left := by decide +kernel

private def box36653_12_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram465_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram465_right : Option (Grid 11) := box36653_12_gram465_rightRows.map Grid.ofRows
private theorem box36653_12_gram465_right_eq : splitChild? row36653Orientation.signs box36653_12_gram465_run0 0 0 0 5 (137670265682877) true = box36653_12_gram465_right := by decide +kernel

private def box36653_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram465_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150))).map Grid.toRows)
private def box36653_12_gram466_run0 : Option (Grid 11) := box36653_12_gram466_run0Rows.map Grid.ofRows
private theorem box36653_12_gram466_run0_eq : (box36653_12_gram465_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150)) = box36653_12_gram466_run0 := by decide +kernel

private def box36653_12_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram466_run0.bind (run row36653Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36653_12_gram466_run8 : Option (Grid 11) := box36653_12_gram466_run8Rows.map Grid.ofRows
private theorem box36653_12_gram466_run8_eq : (box36653_12_gram466_run0.bind (run row36653Orientation.signs 1 0x5321)) = box36653_12_gram466_run8 := by decide +kernel

private theorem box36653_12_gram466_run : box36653_12_gram465_left.bind (run row36653Orientation.signs 9 0x53213250315053a8a3545431318053608150) = box36653_12_gram466_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53213250315053a8a3545431318053608150 box36653_12_gram466_run0_eq (box36653_12_gram466_run8_eq)

def box36653_12_gram466 : Tree 11 := .close 9 0x53213250315053a8a3545431318053608150
private theorem box36653_12_gram466_checked : box36653_12_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram465_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram466_run (by decide +kernel)

private def box36653_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram465_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380318053606052405181506520))).map Grid.toRows)
private def box36653_12_gram467_run0 : Option (Grid 11) := box36653_12_gram467_run0Rows.map Grid.ofRows
private theorem box36653_12_gram467_run0_eq : (box36653_12_gram465_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380318053606052405181506520)) = box36653_12_gram467_run0 := by decide +kernel

private def box36653_12_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram467_run0.bind (run row36653Orientation.signs 5 0x53213250315053a8a354))).map Grid.toRows)
private def box36653_12_gram467_run8 : Option (Grid 11) := box36653_12_gram467_run8Rows.map Grid.ofRows
private theorem box36653_12_gram467_run8_eq : (box36653_12_gram467_run0.bind (run row36653Orientation.signs 5 0x53213250315053a8a354)) = box36653_12_gram467_run8 := by decide +kernel

private theorem box36653_12_gram467_run : box36653_12_gram465_right.bind (run row36653Orientation.signs 13 0x53213250315053a8a35454314380318053606052405181506520) = box36653_12_gram467_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53213250315053a8a35454314380318053606052405181506520 box36653_12_gram467_run0_eq (box36653_12_gram467_run8_eq)

def box36653_12_gram467 : Tree 11 := .close 13 0x53213250315053a8a35454314380318053606052405181506520
private theorem box36653_12_gram467_checked : box36653_12_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram465_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram467_run (by decide +kernel)

def box36653_12_gram465 : Tree 11 := .split 1 0x53a8 0 5 (137670265682877) box36653_12_gram466 box36653_12_gram467
private theorem box36653_12_gram465_checked : box36653_12_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram463_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram465_run box36653_12_gram465_left_eq box36653_12_gram465_right_eq box36653_12_gram466_checked box36653_12_gram467_checked

def box36653_12_gram463 : Tree 11 := .split 12 0xa052605265a8a285a384a643438053108210408531808150 5 8 (-125243122861796) box36653_12_gram464 box36653_12_gram465
private theorem box36653_12_gram463_checked : box36653_12_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram453_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram463_run box36653_12_gram463_left_eq box36653_12_gram463_right_eq box36653_12_gram464_checked box36653_12_gram465_checked

def box36653_12_gram453 : Tree 11 := .split 3 0x425140512150 0 8 (125243122861795) box36653_12_gram454 box36653_12_gram463
private theorem box36653_12_gram453_checked : box36653_12_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram437_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram453_run box36653_12_gram453_left_eq box36653_12_gram453_right_eq box36653_12_gram454_checked box36653_12_gram463_checked

def box36653_12_gram437 : Tree 11 := .split 0 0x0 0 5 (125243122861795) box36653_12_gram438 box36653_12_gram453
private theorem box36653_12_gram437_checked : box36653_12_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram429_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram437_run box36653_12_gram437_left_eq box36653_12_gram437_right_eq box36653_12_gram438_checked box36653_12_gram453_checked

def box36653_12_gram429 : Tree 11 := .split 1 0xa083 5 8 (-150097408503961) box36653_12_gram430 box36653_12_gram437
private theorem box36653_12_gram429_checked : box36653_12_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram428_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram429_run box36653_12_gram429_left_eq box36653_12_gram429_right_eq box36653_12_gram430_checked box36653_12_gram437_checked

private def box36653_12_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram428_right.bind (run row36653Orientation.signs 3 0x815281308210))).map Grid.toRows)
private def box36653_12_gram468_run0 : Option (Grid 11) := box36653_12_gram468_run0Rows.map Grid.ofRows
private theorem box36653_12_gram468_run0_eq : (box36653_12_gram428_right.bind (run row36653Orientation.signs 3 0x815281308210)) = box36653_12_gram468_run0 := by decide +kernel

private theorem box36653_12_gram468_run : box36653_12_gram428_right.bind (run row36653Orientation.signs 3 0x815281308210) = box36653_12_gram468_run0 :=
  box36653_12_gram468_run0_eq

private def box36653_12_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram468_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram468_left : Option (Grid 11) := box36653_12_gram468_leftRows.map Grid.ofRows
private theorem box36653_12_gram468_left_eq : splitChild? row36653Orientation.signs box36653_12_gram468_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram468_left := by decide +kernel

private def box36653_12_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram468_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram468_right : Option (Grid 11) := box36653_12_gram468_rightRows.map Grid.ofRows
private theorem box36653_12_gram468_right_eq : splitChild? row36653Orientation.signs box36653_12_gram468_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram468_right := by decide +kernel

private def box36653_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram468_left.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a36450628152615260524380536032606450215065205410821082a5a685408553625062815260526580))).map Grid.toRows)
private def box36653_12_gram469_run0 : Option (Grid 11) := box36653_12_gram469_run0Rows.map Grid.ofRows
private theorem box36653_12_gram469_run0_eq : (box36653_12_gram468_left.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a36450628152615260524380536032606450215065205410821082a5a685408553625062815260526580)) = box36653_12_gram469_run0 := by decide +kernel

private def box36653_12_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run0.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a364506281526152605243805360326064502150652054108210))).map Grid.toRows)
private def box36653_12_gram469_run8 : Option (Grid 11) := box36653_12_gram469_run8Rows.map Grid.ofRows
private theorem box36653_12_gram469_run8_eq : (box36653_12_gram469_run0.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a364506281526152605243805360326064502150652054108210)) = box36653_12_gram469_run8 := by decide +kernel

private def box36653_12_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run8.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a3645062815261526052))).map Grid.toRows)
private def box36653_12_gram469_run16 : Option (Grid 11) := box36653_12_gram469_run16Rows.map Grid.ofRows
private theorem box36653_12_gram469_run16_eq : (box36653_12_gram469_run8.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a3645062815261526052)) = box36653_12_gram469_run16 := by decide +kernel

private def box36653_12_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run16.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210))).map Grid.toRows)
private def box36653_12_gram469_run24 : Option (Grid 11) := box36653_12_gram469_run24Rows.map Grid.ofRows
private theorem box36653_12_gram469_run24_eq : (box36653_12_gram469_run16.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210)) = box36653_12_gram469_run24 := by decide +kernel

private def box36653_12_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run24.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a3548153805350626052543131603250652053206410))).map Grid.toRows)
private def box36653_12_gram469_run32 : Option (Grid 11) := box36653_12_gram469_run32Rows.map Grid.ofRows
private theorem box36653_12_gram469_run32_eq : (box36653_12_gram469_run24.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a3548153805350626052543131603250652053206410)) = box36653_12_gram469_run32 := by decide +kernel

private def box36653_12_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run32.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a35481538053))).map Grid.toRows)
private def box36653_12_gram469_run40 : Option (Grid 11) := box36653_12_gram469_run40Rows.map Grid.ofRows
private theorem box36653_12_gram469_run40_eq : (box36653_12_gram469_run32.bind (run row36653Orientation.signs 8 0x431031a553a4a154a183408381538043543143803160532043a553a46184a35481538053)) = box36653_12_gram469_run40 := by decide +kernel

private def box36653_12_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run40.bind (run row36653Orientation.signs 8 0x431031a553a4a154a18340838153804354314380))).map Grid.toRows)
private def box36653_12_gram469_run48 : Option (Grid 11) := box36653_12_gram469_run48Rows.map Grid.ofRows
private theorem box36653_12_gram469_run48_eq : (box36653_12_gram469_run40.bind (run row36653Orientation.signs 8 0x431031a553a4a154a18340838153804354314380)) = box36653_12_gram469_run48 := by decide +kernel

private def box36653_12_gram469_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram469_run48.bind (run row36653Orientation.signs 2 0x431031a5))).map Grid.toRows)
private def box36653_12_gram469_run56 : Option (Grid 11) := box36653_12_gram469_run56Rows.map Grid.ofRows
private theorem box36653_12_gram469_run56_eq : (box36653_12_gram469_run48.bind (run row36653Orientation.signs 2 0x431031a5)) = box36653_12_gram469_run56 := by decide +kernel

private theorem box36653_12_gram469_run : box36653_12_gram468_left.bind (run row36653Orientation.signs 58 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a36450628152615260524380536032606450215065205410821082a5a685408553625062815260526580) = box36653_12_gram469_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a36450628152615260524380536032606450215065205410821082a5a685408553625062815260526580 box36653_12_gram469_run0_eq (run_from_eq row36653Orientation.signs 8 42 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a364506281526152605243805360326064502150652054108210 box36653_12_gram469_run8_eq (run_from_eq row36653Orientation.signs 8 34 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a3645062815261526052 box36653_12_gram469_run16_eq (run_from_eq row36653Orientation.signs 8 26 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210 box36653_12_gram469_run24_eq (run_from_eq row36653Orientation.signs 8 18 0x431031a553a4a154a183408381538043543143803160532043a553a46184a3548153805350626052543131603250652053206410 box36653_12_gram469_run32_eq (run_from_eq row36653Orientation.signs 8 10 0x431031a553a4a154a183408381538043543143803160532043a553a46184a35481538053 box36653_12_gram469_run40_eq (run_from_eq row36653Orientation.signs 8 2 0x431031a553a4a154a18340838153804354314380 box36653_12_gram469_run48_eq (box36653_12_gram469_run56_eq)))))))

def box36653_12_gram469 : Tree 11 := .close 58 0x431031a553a4a154a183408381538043543143803160532043a553a46184a354815380535062605254313160325065205320641032a8438553a46184a354a25454108210421053a84286a36450628152615260524380536032606450215065205410821082a5a685408553625062815260526580
private theorem box36653_12_gram469_checked : box36653_12_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram468_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram469_run (by decide +kernel)

private theorem box36653_12_gram470_run : box36653_12_gram468_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram468_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram468_right

private def box36653_12_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram468_right 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram470_left : Option (Grid 11) := box36653_12_gram470_leftRows.map Grid.ofRows
private theorem box36653_12_gram470_left_eq : splitChild? row36653Orientation.signs box36653_12_gram468_right 0 0 0 8 (174951694146125) false = box36653_12_gram470_left := by decide +kernel

private def box36653_12_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram468_right 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram470_right : Option (Grid 11) := box36653_12_gram470_rightRows.map Grid.ofRows
private theorem box36653_12_gram470_right_eq : splitChild? row36653Orientation.signs box36653_12_gram468_right 0 0 0 8 (174951694146125) true = box36653_12_gram470_right := by decide +kernel

private def box36653_12_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram470_left.bind (run row36653Orientation.signs 8 0x438053a8a384648340834380531040833180))).map Grid.toRows)
private def box36653_12_gram471_run0 : Option (Grid 11) := box36653_12_gram471_run0Rows.map Grid.ofRows
private theorem box36653_12_gram471_run0_eq : (box36653_12_gram470_left.bind (run row36653Orientation.signs 8 0x438053a8a384648340834380531040833180)) = box36653_12_gram471_run0 := by decide +kernel

private def box36653_12_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram471_run0.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_12_gram471_run8 : Option (Grid 11) := box36653_12_gram471_run8Rows.map Grid.ofRows
private theorem box36653_12_gram471_run8_eq : (box36653_12_gram471_run0.bind (run row36653Orientation.signs 1 0x4380)) = box36653_12_gram471_run8 := by decide +kernel

private theorem box36653_12_gram471_run : box36653_12_gram470_left.bind (run row36653Orientation.signs 9 0x438053a8a384648340834380531040833180) = box36653_12_gram471_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x438053a8a384648340834380531040833180 box36653_12_gram471_run0_eq (box36653_12_gram471_run8_eq)

private def box36653_12_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram471_run8 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram471_left : Option (Grid 11) := box36653_12_gram471_leftRows.map Grid.ofRows
private theorem box36653_12_gram471_left_eq : splitChild? row36653Orientation.signs box36653_12_gram471_run8 0 0 0 5 (125243122861795) false = box36653_12_gram471_left := by decide +kernel

private def box36653_12_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram471_run8 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram471_right : Option (Grid 11) := box36653_12_gram471_rightRows.map Grid.ofRows
private theorem box36653_12_gram471_right_eq : splitChild? row36653Orientation.signs box36653_12_gram471_run8 0 0 0 5 (125243122861795) true = box36653_12_gram471_right := by decide +kernel

private def box36653_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram471_left.bind (run row36653Orientation.signs 8 0x53a8a342326060524286a28565828210421081502150))).map Grid.toRows)
private def box36653_12_gram472_run0 : Option (Grid 11) := box36653_12_gram472_run0Rows.map Grid.ofRows
private theorem box36653_12_gram472_run0_eq : (box36653_12_gram471_left.bind (run row36653Orientation.signs 8 0x53a8a342326060524286a28565828210421081502150)) = box36653_12_gram472_run0 := by decide +kernel

private def box36653_12_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram472_run0.bind (run row36653Orientation.signs 3 0x53a8a3423260))).map Grid.toRows)
private def box36653_12_gram472_run8 : Option (Grid 11) := box36653_12_gram472_run8Rows.map Grid.ofRows
private theorem box36653_12_gram472_run8_eq : (box36653_12_gram472_run0.bind (run row36653Orientation.signs 3 0x53a8a3423260)) = box36653_12_gram472_run8 := by decide +kernel

private theorem box36653_12_gram472_run : box36653_12_gram471_left.bind (run row36653Orientation.signs 11 0x53a8a342326060524286a28565828210421081502150) = box36653_12_gram472_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a342326060524286a28565828210421081502150 box36653_12_gram472_run0_eq (box36653_12_gram472_run8_eq)

private def box36653_12_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram472_run8 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram472_left : Option (Grid 11) := box36653_12_gram472_leftRows.map Grid.ofRows
private theorem box36653_12_gram472_left_eq : splitChild? row36653Orientation.signs box36653_12_gram472_run8 0 0 5 8 (-125243122861796) false = box36653_12_gram472_left := by decide +kernel

private def box36653_12_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram472_run8 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram472_right : Option (Grid 11) := box36653_12_gram472_rightRows.map Grid.ofRows
private theorem box36653_12_gram472_right_eq : splitChild? row36653Orientation.signs box36653_12_gram472_run8 0 0 5 8 (-125243122861796) true = box36653_12_gram472_right := by decide +kernel

private def box36653_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram472_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a35454315480318053608150))).map Grid.toRows)
private def box36653_12_gram473_run0 : Option (Grid 11) := box36653_12_gram473_run0Rows.map Grid.ofRows
private theorem box36653_12_gram473_run0_eq : (box36653_12_gram472_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a35454315480318053608150)) = box36653_12_gram473_run0 := by decide +kernel

private def box36653_12_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram473_run0.bind (run row36653Orientation.signs 2 0x532053a8))).map Grid.toRows)
private def box36653_12_gram473_run8 : Option (Grid 11) := box36653_12_gram473_run8Rows.map Grid.ofRows
private theorem box36653_12_gram473_run8_eq : (box36653_12_gram473_run0.bind (run row36653Orientation.signs 2 0x532053a8)) = box36653_12_gram473_run8 := by decide +kernel

private theorem box36653_12_gram473_run : box36653_12_gram472_left.bind (run row36653Orientation.signs 10 0x532053a832a8a285a35454315480318053608150) = box36653_12_gram473_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x532053a832a8a285a35454315480318053608150 box36653_12_gram473_run0_eq (box36653_12_gram473_run8_eq)

def box36653_12_gram473 : Tree 11 := .close 10 0x532053a832a8a285a35454315480318053608150
private theorem box36653_12_gram473_checked : box36653_12_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram472_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram473_run (by decide +kernel)

private def box36653_12_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram472_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a28532855360))).map Grid.toRows)
private def box36653_12_gram474_run0 : Option (Grid 11) := box36653_12_gram474_run0Rows.map Grid.ofRows
private theorem box36653_12_gram474_run0_eq : (box36653_12_gram472_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a28532855360)) = box36653_12_gram474_run0 := by decide +kernel

private def box36653_12_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram474_run0.bind (run row36653Orientation.signs 2 0x532053a8))).map Grid.toRows)
private def box36653_12_gram474_run8 : Option (Grid 11) := box36653_12_gram474_run8Rows.map Grid.ofRows
private theorem box36653_12_gram474_run8_eq : (box36653_12_gram474_run0.bind (run row36653Orientation.signs 2 0x532053a8)) = box36653_12_gram474_run8 := by decide +kernel

private theorem box36653_12_gram474_run : box36653_12_gram472_right.bind (run row36653Orientation.signs 10 0x532053a832a8a3545431312053a8a28532855360) = box36653_12_gram474_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x532053a832a8a3545431312053a8a28532855360 box36653_12_gram474_run0_eq (box36653_12_gram474_run8_eq)

def box36653_12_gram474 : Tree 11 := .close 10 0x532053a832a8a3545431312053a8a28532855360
private theorem box36653_12_gram474_checked : box36653_12_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram472_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram474_run (by decide +kernel)

def box36653_12_gram472 : Tree 11 := .split 11 0x53a8a342326060524286a28565828210421081502150 5 8 (-125243122861796) box36653_12_gram473 box36653_12_gram474
private theorem box36653_12_gram472_checked : box36653_12_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram471_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram472_run box36653_12_gram472_left_eq box36653_12_gram472_right_eq box36653_12_gram473_checked box36653_12_gram474_checked

private def box36653_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram471_right.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8a354614343805360316064306520612054104085618460524051658081502150))).map Grid.toRows)
private def box36653_12_gram475_run0 : Option (Grid 11) := box36653_12_gram475_run0Rows.map Grid.ofRows
private theorem box36653_12_gram475_run0_eq : (box36653_12_gram471_right.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8a354614343805360316064306520612054104085618460524051658081502150)) = box36653_12_gram475_run0 := by decide +kernel

private def box36653_12_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram475_run0.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8a3546143438053603160643065206120))).map Grid.toRows)
private def box36653_12_gram475_run8 : Option (Grid 11) := box36653_12_gram475_run8Rows.map Grid.ofRows
private theorem box36653_12_gram475_run8_eq : (box36653_12_gram475_run0.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8a3546143438053603160643065206120)) = box36653_12_gram475_run8 := by decide +kernel

private def box36653_12_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram475_run8.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8))).map Grid.toRows)
private def box36653_12_gram475_run16 : Option (Grid 11) := box36653_12_gram475_run16Rows.map Grid.ofRows
private theorem box36653_12_gram475_run16_eq : (box36653_12_gram475_run8.bind (run row36653Orientation.signs 8 0x5041546065204086605265316431316053a8)) = box36653_12_gram475_run16 := by decide +kernel

private def box36653_12_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram475_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_12_gram475_run24 : Option (Grid 11) := box36653_12_gram475_run24Rows.map Grid.ofRows
private theorem box36653_12_gram475_run24_eq : (box36653_12_gram475_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_12_gram475_run24 := by decide +kernel

private theorem box36653_12_gram475_run : box36653_12_gram471_right.bind (run row36653Orientation.signs 25 0x5041546065204086605265316431316053a8a354614343805360316064306520612054104085618460524051658081502150) = box36653_12_gram475_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5041546065204086605265316431316053a8a354614343805360316064306520612054104085618460524051658081502150 box36653_12_gram475_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x5041546065204086605265316431316053a8a3546143438053603160643065206120 box36653_12_gram475_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x5041546065204086605265316431316053a8 box36653_12_gram475_run16_eq (box36653_12_gram475_run24_eq)))

def box36653_12_gram475 : Tree 11 := .close 25 0x5041546065204086605265316431316053a8a354614343805360316064306520612054104085618460524051658081502150
private theorem box36653_12_gram475_checked : box36653_12_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram471_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram475_run (by decide +kernel)

def box36653_12_gram471 : Tree 11 := .split 9 0x438053a8a384648340834380531040833180 0 5 (125243122861795) box36653_12_gram472 box36653_12_gram475
private theorem box36653_12_gram471_checked : box36653_12_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram470_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram471_run box36653_12_gram471_left_eq box36653_12_gram471_right_eq box36653_12_gram472_checked box36653_12_gram475_checked

private def box36653_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram470_right.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286a2854085815261526052658081308210))).map Grid.toRows)
private def box36653_12_gram476_run0 : Option (Grid 11) := box36653_12_gram476_run0Rows.map Grid.ofRows
private theorem box36653_12_gram476_run0_eq : (box36653_12_gram470_right.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286a2854085815261526052658081308210)) = box36653_12_gram476_run0 := by decide +kernel

private def box36653_12_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram476_run0.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286))).map Grid.toRows)
private def box36653_12_gram476_run8 : Option (Grid 11) := box36653_12_gram476_run8Rows.map Grid.ofRows
private theorem box36653_12_gram476_run8_eq : (box36653_12_gram476_run0.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286)) = box36653_12_gram476_run8 := by decide +kernel

private def box36653_12_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram476_run8.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a3426431))).map Grid.toRows)
private def box36653_12_gram476_run16 : Option (Grid 11) := box36653_12_gram476_run16Rows.map Grid.ofRows
private theorem box36653_12_gram476_run16_eq : (box36653_12_gram476_run8.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a3426431)) = box36653_12_gram476_run16 := by decide +kernel

private def box36653_12_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram476_run16.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320))).map Grid.toRows)
private def box36653_12_gram476_run24 : Option (Grid 11) := box36653_12_gram476_run24Rows.map Grid.ofRows
private theorem box36653_12_gram476_run24_eq : (box36653_12_gram476_run16.bind (run row36653Orientation.signs 8 0x205350625032653153a832a8a2856184a3548153316082305320)) = box36653_12_gram476_run24 := by decide +kernel

private def box36653_12_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram476_run24.bind (run row36653Orientation.signs 5 0x205350625032653153a8))).map Grid.toRows)
private def box36653_12_gram476_run32 : Option (Grid 11) := box36653_12_gram476_run32Rows.map Grid.ofRows
private theorem box36653_12_gram476_run32_eq : (box36653_12_gram476_run24.bind (run row36653Orientation.signs 5 0x205350625032653153a8)) = box36653_12_gram476_run32 := by decide +kernel

private theorem box36653_12_gram476_run : box36653_12_gram470_right.bind (run row36653Orientation.signs 37 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286a2854085815261526052658081308210) = box36653_12_gram476_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286a2854085815261526052658081308210 box36653_12_gram476_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286 box36653_12_gram476_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a3426431 box36653_12_gram476_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x205350625032653153a832a8a2856184a3548153316082305320 box36653_12_gram476_run24_eq (box36653_12_gram476_run32_eq))))

def box36653_12_gram476 : Tree 11 := .close 37 0x205350625032653153a832a8a2856184a3548153316082305320641053a832a8a28561848152a342643143803180326061205410821042104286a2854085815261526052658081308210
private theorem box36653_12_gram476_checked : box36653_12_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram470_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram476_run (by decide +kernel)

def box36653_12_gram470 : Tree 11 := .split 0 0x0 0 8 (174951694146125) box36653_12_gram471 box36653_12_gram476
private theorem box36653_12_gram470_checked : box36653_12_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram468_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram470_run box36653_12_gram470_left_eq box36653_12_gram470_right_eq box36653_12_gram471_checked box36653_12_gram476_checked

def box36653_12_gram468 : Tree 11 := .split 3 0x815281308210 5 8 (-150097408503961) box36653_12_gram469 box36653_12_gram470
private theorem box36653_12_gram468_checked : box36653_12_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram428_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram468_run box36653_12_gram468_left_eq box36653_12_gram468_right_eq box36653_12_gram469_checked box36653_12_gram470_checked

def box36653_12_gram428 : Tree 11 := .split 1 0x2150 0 8 (150097408503960) box36653_12_gram429 box36653_12_gram468
private theorem box36653_12_gram428_checked : box36653_12_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram427_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram428_run box36653_12_gram428_left_eq box36653_12_gram428_right_eq box36653_12_gram429_checked box36653_12_gram468_checked

private def box36653_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram427_right.bind (run row36653Orientation.signs 4 0x4085605240516580))).map Grid.toRows)
private def box36653_12_gram477_run0 : Option (Grid 11) := box36653_12_gram477_run0Rows.map Grid.ofRows
private theorem box36653_12_gram477_run0_eq : (box36653_12_gram427_right.bind (run row36653Orientation.signs 4 0x4085605240516580)) = box36653_12_gram477_run0 := by decide +kernel

private theorem box36653_12_gram477_run : box36653_12_gram427_right.bind (run row36653Orientation.signs 4 0x4085605240516580) = box36653_12_gram477_run0 :=
  box36653_12_gram477_run0_eq

private def box36653_12_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram477_run0 0 0 0 8 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram477_left : Option (Grid 11) := box36653_12_gram477_leftRows.map Grid.ofRows
private theorem box36653_12_gram477_left_eq : splitChild? row36653Orientation.signs box36653_12_gram477_run0 0 0 0 8 (150097408503960) false = box36653_12_gram477_left := by decide +kernel

private def box36653_12_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram477_run0 0 0 0 8 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram477_right : Option (Grid 11) := box36653_12_gram477_rightRows.map Grid.ofRows
private theorem box36653_12_gram477_right_eq : splitChild? row36653Orientation.signs box36653_12_gram477_run0 0 0 0 8 (150097408503960) true = box36653_12_gram477_right := by decide +kernel

private theorem box36653_12_gram478_run : box36653_12_gram477_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram477_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram477_left

private def box36653_12_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram477_left 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram478_left : Option (Grid 11) := box36653_12_gram478_leftRows.map Grid.ofRows
private theorem box36653_12_gram478_left_eq : splitChild? row36653Orientation.signs box36653_12_gram477_left 0 0 5 8 (-150097408503961) false = box36653_12_gram478_left := by decide +kernel

private def box36653_12_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram477_left 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram478_right : Option (Grid 11) := box36653_12_gram478_rightRows.map Grid.ofRows
private theorem box36653_12_gram478_right_eq : splitChild? row36653Orientation.signs box36653_12_gram477_left 0 0 5 8 (-150097408503961) true = box36653_12_gram478_right := by decide +kernel

private def box36653_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram478_left.bind (run row36653Orientation.signs 8 0x60848054645360524051438053606520532054104085506260526580))).map Grid.toRows)
private def box36653_12_gram479_run0 : Option (Grid 11) := box36653_12_gram479_run0Rows.map Grid.ofRows
private theorem box36653_12_gram479_run0_eq : (box36653_12_gram478_left.bind (run row36653Orientation.signs 8 0x60848054645360524051438053606520532054104085506260526580)) = box36653_12_gram479_run0 := by decide +kernel

private def box36653_12_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram479_run0.bind (run row36653Orientation.signs 6 0x608480546453605240514380))).map Grid.toRows)
private def box36653_12_gram479_run8 : Option (Grid 11) := box36653_12_gram479_run8Rows.map Grid.ofRows
private theorem box36653_12_gram479_run8_eq : (box36653_12_gram479_run0.bind (run row36653Orientation.signs 6 0x608480546453605240514380)) = box36653_12_gram479_run8 := by decide +kernel

private theorem box36653_12_gram479_run : box36653_12_gram478_left.bind (run row36653Orientation.signs 14 0x60848054645360524051438053606520532054104085506260526580) = box36653_12_gram479_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60848054645360524051438053606520532054104085506260526580 box36653_12_gram479_run0_eq (box36653_12_gram479_run8_eq)

def box36653_12_gram479 : Tree 11 := .close 14 0x60848054645360524051438053606520532054104085506260526580
private theorem box36653_12_gram479_checked : box36653_12_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram478_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram479_run (by decide +kernel)

private theorem box36653_12_gram480_run : box36653_12_gram478_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram478_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram478_right

private def box36653_12_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram478_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram480_left : Option (Grid 11) := box36653_12_gram480_leftRows.map Grid.ofRows
private theorem box36653_12_gram480_left_eq : splitChild? row36653Orientation.signs box36653_12_gram478_right 0 0 0 5 (174951694146125) false = box36653_12_gram480_left := by decide +kernel

private def box36653_12_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram478_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram480_right : Option (Grid 11) := box36653_12_gram480_rightRows.map Grid.ofRows
private theorem box36653_12_gram480_right_eq : splitChild? row36653Orientation.signs box36653_12_gram478_right 0 0 0 5 (174951694146125) true = box36653_12_gram480_right := by decide +kernel

private theorem box36653_12_gram481_run : box36653_12_gram480_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram480_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram480_left

private def box36653_12_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram480_left 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram481_left : Option (Grid 11) := box36653_12_gram481_leftRows.map Grid.ofRows
private theorem box36653_12_gram481_left_eq : splitChild? row36653Orientation.signs box36653_12_gram480_left 0 0 0 8 (125243122861795) false = box36653_12_gram481_left := by decide +kernel

private def box36653_12_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram480_left 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram481_right : Option (Grid 11) := box36653_12_gram481_rightRows.map Grid.ofRows
private theorem box36653_12_gram481_right_eq : splitChild? row36653Orientation.signs box36653_12_gram480_left 0 0 0 8 (125243122861795) true = box36653_12_gram481_right := by decide +kernel

private def box36653_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram481_left.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a643605240515480438065a8a643405154804380))).map Grid.toRows)
private def box36653_12_gram482_run0 : Option (Grid 11) := box36653_12_gram482_run0Rows.map Grid.ofRows
private theorem box36653_12_gram482_run0_eq : (box36653_12_gram481_left.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a643605240515480438065a8a643405154804380)) = box36653_12_gram482_run0 := by decide +kernel

private def box36653_12_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram482_run0.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a6436052))).map Grid.toRows)
private def box36653_12_gram482_run8 : Option (Grid 11) := box36653_12_gram482_run8Rows.map Grid.ofRows
private theorem box36653_12_gram482_run8_eq : (box36653_12_gram482_run0.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a6436052)) = box36653_12_gram482_run8 := by decide +kernel

private def box36653_12_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram482_run8.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a384))).map Grid.toRows)
private def box36653_12_gram482_run16 : Option (Grid 11) := box36653_12_gram482_run16Rows.map Grid.ofRows
private theorem box36653_12_gram482_run16_eq : (box36653_12_gram482_run8.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a384)) = box36653_12_gram482_run16 := by decide +kernel

private def box36653_12_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram482_run16.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a38440636052))).map Grid.toRows)
private def box36653_12_gram482_run24 : Option (Grid 11) := box36653_12_gram482_run24Rows.map Grid.ofRows
private theorem box36653_12_gram482_run24_eq : (box36653_12_gram482_run16.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430652065a84063a6434380a38440636052)) = box36653_12_gram482_run24 := by decide +kernel

private def box36653_12_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram482_run24.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430))).map Grid.toRows)
private def box36653_12_gram482_run32 : Option (Grid 11) := box36653_12_gram482_run32Rows.map Grid.ofRows
private theorem box36653_12_gram482_run32_eq : (box36653_12_gram482_run24.bind (run row36653Orientation.signs 8 0x60846052405164806540541040864063605243806430)) = box36653_12_gram482_run32 := by decide +kernel

private def box36653_12_gram482_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram482_run32.bind (run row36653Orientation.signs 3 0x608460524051))).map Grid.toRows)
private def box36653_12_gram482_run40 : Option (Grid 11) := box36653_12_gram482_run40Rows.map Grid.ofRows
private theorem box36653_12_gram482_run40_eq : (box36653_12_gram482_run32.bind (run row36653Orientation.signs 3 0x608460524051)) = box36653_12_gram482_run40 := by decide +kernel

private theorem box36653_12_gram482_run : box36653_12_gram481_left.bind (run row36653Orientation.signs 43 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a643605240515480438065a8a643405154804380) = box36653_12_gram482_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a643605240515480438065a8a643405154804380 box36653_12_gram482_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a6436052 box36653_12_gram482_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a384 box36653_12_gram482_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x60846052405164806540541040864063605243806430652065a84063a6434380a38440636052 box36653_12_gram482_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x60846052405164806540541040864063605243806430 box36653_12_gram482_run32_eq (box36653_12_gram482_run40_eq)))))

def box36653_12_gram482 : Tree 11 := .close 43 0x60846052405164806540541040864063605243806430652065a84063a6434380a384406360526430652065a8a643605243806520a3844063605240515480652065a8a643605240515480438065a8a643405154804380
private theorem box36653_12_gram482_checked : box36653_12_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram481_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram482_run (by decide +kernel)

private def box36653_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram481_right.bind (run row36653Orientation.signs 8 0x40866052652065a8a64343806430408560524051658054804380))).map Grid.toRows)
private def box36653_12_gram483_run0 : Option (Grid 11) := box36653_12_gram483_run0Rows.map Grid.ofRows
private theorem box36653_12_gram483_run0_eq : (box36653_12_gram481_right.bind (run row36653Orientation.signs 8 0x40866052652065a8a64343806430408560524051658054804380)) = box36653_12_gram483_run0 := by decide +kernel

private def box36653_12_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram483_run0.bind (run row36653Orientation.signs 5 0x40866052652065a8a643))).map Grid.toRows)
private def box36653_12_gram483_run8 : Option (Grid 11) := box36653_12_gram483_run8Rows.map Grid.ofRows
private theorem box36653_12_gram483_run8_eq : (box36653_12_gram483_run0.bind (run row36653Orientation.signs 5 0x40866052652065a8a643)) = box36653_12_gram483_run8 := by decide +kernel

private theorem box36653_12_gram483_run : box36653_12_gram481_right.bind (run row36653Orientation.signs 13 0x40866052652065a8a64343806430408560524051658054804380) = box36653_12_gram483_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40866052652065a8a64343806430408560524051658054804380 box36653_12_gram483_run0_eq (box36653_12_gram483_run8_eq)

def box36653_12_gram483 : Tree 11 := .close 13 0x40866052652065a8a64343806430408560524051658054804380
private theorem box36653_12_gram483_checked : box36653_12_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram481_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram483_run (by decide +kernel)

def box36653_12_gram481 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram482 box36653_12_gram483
private theorem box36653_12_gram481_checked : box36653_12_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram480_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram481_run box36653_12_gram481_left_eq box36653_12_gram481_right_eq box36653_12_gram482_checked box36653_12_gram483_checked

private def box36653_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram480_right.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a6436052405143806520541060524051652054104085a08460524051658054806520))).map Grid.toRows)
private def box36653_12_gram484_run0 : Option (Grid 11) := box36653_12_gram484_run0Rows.map Grid.ofRows
private theorem box36653_12_gram484_run0_eq : (box36653_12_gram480_right.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a6436052405143806520541060524051652054104085a08460524051658054806520)) = box36653_12_gram484_run0 := by decide +kernel

private def box36653_12_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run0.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a64360524051438065205410605240516520))).map Grid.toRows)
private def box36653_12_gram484_run8 : Option (Grid 11) := box36653_12_gram484_run8Rows.map Grid.ofRows
private theorem box36653_12_gram484_run8_eq : (box36653_12_gram484_run0.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a64360524051438065205410605240516520)) = box36653_12_gram484_run8 := by decide +kernel

private def box36653_12_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run8.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a643))).map Grid.toRows)
private def box36653_12_gram484_run16 : Option (Grid 11) := box36653_12_gram484_run16Rows.map Grid.ofRows
private theorem box36653_12_gram484_run16_eq : (box36653_12_gram484_run8.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a643)) = box36653_12_gram484_run16 := by decide +kernel

private def box36653_12_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run16.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a083))).map Grid.toRows)
private def box36653_12_gram484_run24 : Option (Grid 11) := box36653_12_gram484_run24Rows.map Grid.ofRows
private theorem box36653_12_gram484_run24_eq : (box36653_12_gram484_run16.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a083)) = box36653_12_gram484_run24 := by decide +kernel

private def box36653_12_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run24.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052))).map Grid.toRows)
private def box36653_12_gram484_run32 : Option (Grid 11) := box36653_12_gram484_run32Rows.map Grid.ofRows
private theorem box36653_12_gram484_run32_eq : (box36653_12_gram484_run24.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052)) = box36653_12_gram484_run32 := by decide +kernel

private def box36653_12_gram484_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run32.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0))).map Grid.toRows)
private def box36653_12_gram484_run40 : Option (Grid 11) := box36653_12_gram484_run40Rows.map Grid.ofRows
private theorem box36653_12_gram484_run40_eq : (box36653_12_gram484_run32.bind (run row36653Orientation.signs 8 0x654064306520541043a64086a68560a4a054a08350626052405164a0)) = box36653_12_gram484_run40 := by decide +kernel

private def box36653_12_gram484_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram484_run40.bind (run row36653Orientation.signs 6 0x654064306520541043a64086))).map Grid.toRows)
private def box36653_12_gram484_run48 : Option (Grid 11) := box36653_12_gram484_run48Rows.map Grid.ofRows
private theorem box36653_12_gram484_run48_eq : (box36653_12_gram484_run40.bind (run row36653Orientation.signs 6 0x654064306520541043a64086)) = box36653_12_gram484_run48 := by decide +kernel

private theorem box36653_12_gram484_run : box36653_12_gram480_right.bind (run row36653Orientation.signs 54 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a6436052405143806520541060524051652054104085a08460524051658054806520) = box36653_12_gram484_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a6436052405143806520541060524051652054104085a08460524051658054806520 box36653_12_gram484_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a64360524051438065205410605240516520 box36653_12_gram484_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a643 box36653_12_gram484_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a083 box36653_12_gram484_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052 box36653_12_gram484_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x654064306520541043a64086a68560a4a054a08350626052405164a0 box36653_12_gram484_run40_eq (box36653_12_gram484_run48_eq))))))

def box36653_12_gram484 : Tree 11 := .close 54 0x654064306520541043a64086a68560a4a054a08350626052405164a0a360541065a840a6a685a054a0836052a360a6406520541040a6a685a054a08360524051a36065205410a685a054a6436052405143806520541060524051652054104085a08460524051658054806520
private theorem box36653_12_gram484_checked : box36653_12_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram480_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram484_run (by decide +kernel)

def box36653_12_gram480 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram481 box36653_12_gram484
private theorem box36653_12_gram480_checked : box36653_12_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram478_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram480_run box36653_12_gram480_left_eq box36653_12_gram480_right_eq box36653_12_gram481_checked box36653_12_gram484_checked

def box36653_12_gram478 : Tree 11 := .split 0 0x0 5 8 (-150097408503961) box36653_12_gram479 box36653_12_gram480
private theorem box36653_12_gram478_checked : box36653_12_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram477_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram478_run box36653_12_gram478_left_eq box36653_12_gram478_right_eq box36653_12_gram479_checked box36653_12_gram480_checked

private def box36653_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram477_right.bind (run row36653Orientation.signs 8 0x61206143615260524380318081502150814064306520408550628052605265808230))).map Grid.toRows)
private def box36653_12_gram485_run0 : Option (Grid 11) := box36653_12_gram485_run0Rows.map Grid.ofRows
private theorem box36653_12_gram485_run0_eq : (box36653_12_gram477_right.bind (run row36653Orientation.signs 8 0x61206143615260524380318081502150814064306520408550628052605265808230)) = box36653_12_gram485_run0 := by decide +kernel

private def box36653_12_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram485_run0.bind (run row36653Orientation.signs 8 0x612061436152605243803180815021508140))).map Grid.toRows)
private def box36653_12_gram485_run8 : Option (Grid 11) := box36653_12_gram485_run8Rows.map Grid.ofRows
private theorem box36653_12_gram485_run8_eq : (box36653_12_gram485_run0.bind (run row36653Orientation.signs 8 0x612061436152605243803180815021508140)) = box36653_12_gram485_run8 := by decide +kernel

private def box36653_12_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram485_run8.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_12_gram485_run16 : Option (Grid 11) := box36653_12_gram485_run16Rows.map Grid.ofRows
private theorem box36653_12_gram485_run16_eq : (box36653_12_gram485_run8.bind (run row36653Orientation.signs 1 0x6120)) = box36653_12_gram485_run16 := by decide +kernel

private theorem box36653_12_gram485_run : box36653_12_gram477_right.bind (run row36653Orientation.signs 17 0x61206143615260524380318081502150814064306520408550628052605265808230) = box36653_12_gram485_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61206143615260524380318081502150814064306520408550628052605265808230 box36653_12_gram485_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x612061436152605243803180815021508140 box36653_12_gram485_run8_eq (box36653_12_gram485_run16_eq))

def box36653_12_gram485 : Tree 11 := .close 17 0x61206143615260524380318081502150814064306520408550628052605265808230
private theorem box36653_12_gram485_checked : box36653_12_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram477_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram485_run (by decide +kernel)

def box36653_12_gram477 : Tree 11 := .split 4 0x4085605240516580 0 8 (150097408503960) box36653_12_gram478 box36653_12_gram485
private theorem box36653_12_gram477_checked : box36653_12_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram427_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram477_run box36653_12_gram477_left_eq box36653_12_gram477_right_eq box36653_12_gram478_checked box36653_12_gram485_checked

def box36653_12_gram427 : Tree 11 := .split 0 0x0 0 5 (150097408503960) box36653_12_gram428 box36653_12_gram477
theorem box36653_12_gram427_checked : box36653_12_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram426_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram427_run box36653_12_gram427_left_eq box36653_12_gram427_right_eq box36653_12_gram428_checked box36653_12_gram477_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
