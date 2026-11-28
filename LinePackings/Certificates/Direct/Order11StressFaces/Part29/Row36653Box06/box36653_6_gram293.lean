module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_6_gram293_run : box36653_6_gram292_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram292_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram292_left

private def box36653_6_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram292_left 0 0 0 5 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram293_left : Option (Grid 11) := box36653_6_gram293_leftRows.map Grid.ofRows
private theorem box36653_6_gram293_left_eq : splitChild? row36653Orientation.signs box36653_6_gram292_left 0 0 0 5 (146347924167765) false = box36653_6_gram293_left := by decide +kernel

private def box36653_6_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram292_left 0 0 0 5 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram293_right : Option (Grid 11) := box36653_6_gram293_rightRows.map Grid.ofRows
private theorem box36653_6_gram293_right_eq : splitChild? row36653Orientation.signs box36653_6_gram292_left 0 0 0 5 (146347924167765) true = box36653_6_gram293_right := by decide +kernel

private def box36653_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram293_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram294_run0 : Option (Grid 11) := box36653_6_gram294_run0Rows.map Grid.ofRows
private theorem box36653_6_gram294_run0_eq : (box36653_6_gram293_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram294_run0 := by decide +kernel

private theorem box36653_6_gram294_run : box36653_6_gram293_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram294_run0 :=
  box36653_6_gram294_run0_eq

private def box36653_6_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram294_run0 0 0 0 8 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram294_left : Option (Grid 11) := box36653_6_gram294_leftRows.map Grid.ofRows
private theorem box36653_6_gram294_left_eq : splitChild? row36653Orientation.signs box36653_6_gram294_run0 0 0 0 8 (146347924167765) false = box36653_6_gram294_left := by decide +kernel

private def box36653_6_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram294_run0 0 0 0 8 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram294_right : Option (Grid 11) := box36653_6_gram294_rightRows.map Grid.ofRows
private theorem box36653_6_gram294_right_eq : splitChild? row36653Orientation.signs box36653_6_gram294_run0 0 0 0 8 (146347924167765) true = box36653_6_gram294_right := by decide +kernel

private theorem box36653_6_gram295_run : box36653_6_gram294_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram294_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram294_left

private def box36653_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram294_left 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram295_left : Option (Grid 11) := box36653_6_gram295_leftRows.map Grid.ofRows
private theorem box36653_6_gram295_left_eq : splitChild? row36653Orientation.signs box36653_6_gram294_left 0 0 5 8 (-146347924167766) false = box36653_6_gram295_left := by decide +kernel

private def box36653_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram294_left 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram295_right : Option (Grid 11) := box36653_6_gram295_rightRows.map Grid.ofRows
private theorem box36653_6_gram295_right_eq : splitChild? row36653Orientation.signs box36653_6_gram294_left 0 0 5 8 (-146347924167766) true = box36653_6_gram295_right := by decide +kernel

private def box36653_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram295_left.bind (run row36653Orientation.signs 6 0x3260a685605265a854a882a5))).map Grid.toRows)
private def box36653_6_gram296_run0 : Option (Grid 11) := box36653_6_gram296_run0Rows.map Grid.ofRows
private theorem box36653_6_gram296_run0_eq : (box36653_6_gram295_left.bind (run row36653Orientation.signs 6 0x3260a685605265a854a882a5)) = box36653_6_gram296_run0 := by decide +kernel

private theorem box36653_6_gram296_run : box36653_6_gram295_left.bind (run row36653Orientation.signs 6 0x3260a685605265a854a882a5) = box36653_6_gram296_run0 :=
  box36653_6_gram296_run0_eq

private def box36653_6_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram296_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram296_left : Option (Grid 11) := box36653_6_gram296_leftRows.map Grid.ofRows
private theorem box36653_6_gram296_left_eq : splitChild? row36653Orientation.signs box36653_6_gram296_run0 0 0 0 5 (120908491555488) false = box36653_6_gram296_left := by decide +kernel

private def box36653_6_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram296_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram296_right : Option (Grid 11) := box36653_6_gram296_rightRows.map Grid.ofRows
private theorem box36653_6_gram296_right_eq : splitChild? row36653Orientation.signs box36653_6_gram296_run0 0 0 0 5 (120908491555488) true = box36653_6_gram296_right := by decide +kernel

private def box36653_6_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram296_left.bind (run row36653Orientation.signs 6 0xa052a2858210421040852150))).map Grid.toRows)
private def box36653_6_gram297_run0 : Option (Grid 11) := box36653_6_gram297_run0Rows.map Grid.ofRows
private theorem box36653_6_gram297_run0_eq : (box36653_6_gram296_left.bind (run row36653Orientation.signs 6 0xa052a2858210421040852150)) = box36653_6_gram297_run0 := by decide +kernel

private theorem box36653_6_gram297_run : box36653_6_gram296_left.bind (run row36653Orientation.signs 6 0xa052a2858210421040852150) = box36653_6_gram297_run0 :=
  box36653_6_gram297_run0_eq

private def box36653_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram297_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram297_left : Option (Grid 11) := box36653_6_gram297_leftRows.map Grid.ofRows
private theorem box36653_6_gram297_left_eq : splitChild? row36653Orientation.signs box36653_6_gram297_run0 0 0 0 8 (120908491555488) false = box36653_6_gram297_left := by decide +kernel

private def box36653_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram297_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram297_right : Option (Grid 11) := box36653_6_gram297_rightRows.map Grid.ofRows
private theorem box36653_6_gram297_right_eq : splitChild? row36653Orientation.signs box36653_6_gram297_run0 0 0 0 8 (120908491555488) true = box36653_6_gram297_right := by decide +kernel

private def box36653_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram297_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150))).map Grid.toRows)
private def box36653_6_gram298_run0 : Option (Grid 11) := box36653_6_gram298_run0Rows.map Grid.ofRows
private theorem box36653_6_gram298_run0_eq : (box36653_6_gram297_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150)) = box36653_6_gram298_run0 := by decide +kernel

private def box36653_6_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram298_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083))).map Grid.toRows)
private def box36653_6_gram298_run8 : Option (Grid 11) := box36653_6_gram298_run8Rows.map Grid.ofRows
private theorem box36653_6_gram298_run8_eq : (box36653_6_gram298_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083)) = box36653_6_gram298_run8 := by decide +kernel

private theorem box36653_6_gram298_run : box36653_6_gram297_left.bind (run row36653Orientation.signs 14 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150) = box36653_6_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150 box36653_6_gram298_run0_eq (box36653_6_gram298_run8_eq)

def box36653_6_gram298 : Tree 11 := .close 14 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150
private theorem box36653_6_gram298_checked : box36653_6_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram298_run (by decide +kernel)

private def box36653_6_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram297_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a28540856184a08360526580318081508210))).map Grid.toRows)
private def box36653_6_gram299_run0 : Option (Grid 11) := box36653_6_gram299_run0Rows.map Grid.ofRows
private theorem box36653_6_gram299_run0_eq : (box36653_6_gram297_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a28540856184a08360526580318081508210)) = box36653_6_gram299_run0 := by decide +kernel

private def box36653_6_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram299_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a285))).map Grid.toRows)
private def box36653_6_gram299_run8 : Option (Grid 11) := box36653_6_gram299_run8Rows.map Grid.ofRows
private theorem box36653_6_gram299_run8_eq : (box36653_6_gram299_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a285)) = box36653_6_gram299_run8 := by decide +kernel

private def box36653_6_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram299_run8.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286))).map Grid.toRows)
private def box36653_6_gram299_run16 : Option (Grid 11) := box36653_6_gram299_run16Rows.map Grid.ofRows
private theorem box36653_6_gram299_run16_eq : (box36653_6_gram299_run8.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286)) = box36653_6_gram299_run16 := by decide +kernel

private def box36653_6_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram299_run16.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_6_gram299_run24 : Option (Grid 11) := box36653_6_gram299_run24Rows.map Grid.ofRows
private theorem box36653_6_gram299_run24_eq : (box36653_6_gram299_run16.bind (run row36653Orientation.signs 1 0xa054)) = box36653_6_gram299_run24 := by decide +kernel

private theorem box36653_6_gram299_run : box36653_6_gram297_right.bind (run row36653Orientation.signs 25 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a28540856184a08360526580318081508210) = box36653_6_gram299_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a28540856184a08360526580318081508210 box36653_6_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a285 box36653_6_gram299_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa054a08354a0a360541040a5a083a3424286 box36653_6_gram299_run16_eq (box36653_6_gram299_run24_eq)))

def box36653_6_gram299 : Tree 11 := .close 25 0xa054a08354a0a360541040a5a083a3424286a285a052643164a0438061208210a28540856184a08360526580318081508210
private theorem box36653_6_gram299_checked : box36653_6_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram299_run (by decide +kernel)

def box36653_6_gram297 : Tree 11 := .split 6 0xa052a2858210421040852150 0 8 (120908491555488) box36653_6_gram298 box36653_6_gram299
private theorem box36653_6_gram297_checked : box36653_6_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram297_run box36653_6_gram297_left_eq box36653_6_gram297_right_eq box36653_6_gram298_checked box36653_6_gram299_checked

private def box36653_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram296_right.bind (run row36653Orientation.signs 8 0xa0526430a285438061208210408561846052405181502150))).map Grid.toRows)
private def box36653_6_gram300_run0 : Option (Grid 11) := box36653_6_gram300_run0Rows.map Grid.ofRows
private theorem box36653_6_gram300_run0_eq : (box36653_6_gram296_right.bind (run row36653Orientation.signs 8 0xa0526430a285438061208210408561846052405181502150)) = box36653_6_gram300_run0 := by decide +kernel

private def box36653_6_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram300_run0.bind (run row36653Orientation.signs 4 0xa0526430a2854380))).map Grid.toRows)
private def box36653_6_gram300_run8 : Option (Grid 11) := box36653_6_gram300_run8Rows.map Grid.ofRows
private theorem box36653_6_gram300_run8_eq : (box36653_6_gram300_run0.bind (run row36653Orientation.signs 4 0xa0526430a2854380)) = box36653_6_gram300_run8 := by decide +kernel

private theorem box36653_6_gram300_run : box36653_6_gram296_right.bind (run row36653Orientation.signs 12 0xa0526430a285438061208210408561846052405181502150) = box36653_6_gram300_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa0526430a285438061208210408561846052405181502150 box36653_6_gram300_run0_eq (box36653_6_gram300_run8_eq)

private def box36653_6_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram300_run8 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram300_left : Option (Grid 11) := box36653_6_gram300_leftRows.map Grid.ofRows
private theorem box36653_6_gram300_left_eq : splitChild? row36653Orientation.signs box36653_6_gram300_run8 0 0 0 8 (120908491555488) false = box36653_6_gram300_left := by decide +kernel

private def box36653_6_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram300_run8 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram300_right : Option (Grid 11) := box36653_6_gram300_rightRows.map Grid.ofRows
private theorem box36653_6_gram300_right_eq : splitChild? row36653Orientation.signs box36653_6_gram300_run8 0 0 0 8 (120908491555488) true = box36653_6_gram300_right := by decide +kernel

private def box36653_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram300_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a054a0835480))).map Grid.toRows)
private def box36653_6_gram301_run0 : Option (Grid 11) := box36653_6_gram301_run0Rows.map Grid.ofRows
private theorem box36653_6_gram301_run0_eq : (box36653_6_gram300_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a054a0835480)) = box36653_6_gram301_run0 := by decide +kernel

private theorem box36653_6_gram301_run : box36653_6_gram300_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a054a0835480) = box36653_6_gram301_run0 :=
  box36653_6_gram301_run0_eq

def box36653_6_gram301 : Tree 11 := .close 8 0xa054a083a36054104086a054a0835480
private theorem box36653_6_gram301_checked : box36653_6_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram301_run (by decide +kernel)

private def box36653_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram300_right.bind (run row36653Orientation.signs 8 0x846064104086614360526431658043803180))).map Grid.toRows)
private def box36653_6_gram302_run0 : Option (Grid 11) := box36653_6_gram302_run0Rows.map Grid.ofRows
private theorem box36653_6_gram302_run0_eq : (box36653_6_gram300_right.bind (run row36653Orientation.signs 8 0x846064104086614360526431658043803180)) = box36653_6_gram302_run0 := by decide +kernel

private def box36653_6_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram302_run0.bind (run row36653Orientation.signs 1 0x8460))).map Grid.toRows)
private def box36653_6_gram302_run8 : Option (Grid 11) := box36653_6_gram302_run8Rows.map Grid.ofRows
private theorem box36653_6_gram302_run8_eq : (box36653_6_gram302_run0.bind (run row36653Orientation.signs 1 0x8460)) = box36653_6_gram302_run8 := by decide +kernel

private theorem box36653_6_gram302_run : box36653_6_gram300_right.bind (run row36653Orientation.signs 9 0x846064104086614360526431658043803180) = box36653_6_gram302_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x846064104086614360526431658043803180 box36653_6_gram302_run0_eq (box36653_6_gram302_run8_eq)

def box36653_6_gram302 : Tree 11 := .close 9 0x846064104086614360526431658043803180
private theorem box36653_6_gram302_checked : box36653_6_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram302_run (by decide +kernel)

def box36653_6_gram300 : Tree 11 := .split 12 0xa0526430a285438061208210408561846052405181502150 0 8 (120908491555488) box36653_6_gram301 box36653_6_gram302
private theorem box36653_6_gram300_checked : box36653_6_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram300_run box36653_6_gram300_left_eq box36653_6_gram300_right_eq box36653_6_gram301_checked box36653_6_gram302_checked

def box36653_6_gram296 : Tree 11 := .split 6 0x3260a685605265a854a882a5 0 5 (120908491555488) box36653_6_gram297 box36653_6_gram300
private theorem box36653_6_gram296_checked : box36653_6_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram295_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram296_run box36653_6_gram296_left_eq box36653_6_gram296_right_eq box36653_6_gram297_checked box36653_6_gram300_checked

private theorem box36653_6_gram303_run : box36653_6_gram295_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram295_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram295_right

private def box36653_6_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram295_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram303_left : Option (Grid 11) := box36653_6_gram303_leftRows.map Grid.ofRows
private theorem box36653_6_gram303_left_eq : splitChild? row36653Orientation.signs box36653_6_gram295_right 0 0 0 5 (120908491555488) false = box36653_6_gram303_left := by decide +kernel

private def box36653_6_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram295_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram303_right : Option (Grid 11) := box36653_6_gram303_rightRows.map Grid.ofRows
private theorem box36653_6_gram303_right_eq : splitChild? row36653Orientation.signs box36653_6_gram295_right 0 0 0 5 (120908491555488) true = box36653_6_gram303_right := by decide +kernel

private def box36653_6_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram303_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram304_run0 : Option (Grid 11) := box36653_6_gram304_run0Rows.map Grid.ofRows
private theorem box36653_6_gram304_run0_eq : (box36653_6_gram303_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram304_run0 := by decide +kernel

private theorem box36653_6_gram304_run : box36653_6_gram303_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram304_run0 :=
  box36653_6_gram304_run0_eq

private def box36653_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram304_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram304_left : Option (Grid 11) := box36653_6_gram304_leftRows.map Grid.ofRows
private theorem box36653_6_gram304_left_eq : splitChild? row36653Orientation.signs box36653_6_gram304_run0 0 0 0 8 (120908491555488) false = box36653_6_gram304_left := by decide +kernel

private def box36653_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram304_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram304_right : Option (Grid 11) := box36653_6_gram304_rightRows.map Grid.ofRows
private theorem box36653_6_gram304_right_eq : splitChild? row36653Orientation.signs box36653_6_gram304_run0 0 0 0 8 (120908491555488) true = box36653_6_gram304_right := by decide +kernel

private def box36653_6_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram304_left.bind (run row36653Orientation.signs 3 0xa08331808150))).map Grid.toRows)
private def box36653_6_gram305_run0 : Option (Grid 11) := box36653_6_gram305_run0Rows.map Grid.ofRows
private theorem box36653_6_gram305_run0_eq : (box36653_6_gram304_left.bind (run row36653Orientation.signs 3 0xa08331808150)) = box36653_6_gram305_run0 := by decide +kernel

private theorem box36653_6_gram305_run : box36653_6_gram304_left.bind (run row36653Orientation.signs 3 0xa08331808150) = box36653_6_gram305_run0 :=
  box36653_6_gram305_run0_eq

private def box36653_6_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram305_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram305_left : Option (Grid 11) := box36653_6_gram305_leftRows.map Grid.ofRows
private theorem box36653_6_gram305_left_eq : splitChild? row36653Orientation.signs box36653_6_gram305_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram305_left := by decide +kernel

private def box36653_6_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram305_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram305_right : Option (Grid 11) := box36653_6_gram305_rightRows.map Grid.ofRows
private theorem box36653_6_gram305_right_eq : splitChild? row36653Orientation.signs box36653_6_gram305_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram305_right := by decide +kernel

private def box36653_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram305_left.bind (run row36653Orientation.signs 8 0xa0523260a120a285a0526052821065a8a2858150))).map Grid.toRows)
private def box36653_6_gram306_run0 : Option (Grid 11) := box36653_6_gram306_run0Rows.map Grid.ofRows
private theorem box36653_6_gram306_run0_eq : (box36653_6_gram305_left.bind (run row36653Orientation.signs 8 0xa0523260a120a285a0526052821065a8a2858150)) = box36653_6_gram306_run0 := by decide +kernel

private def box36653_6_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram306_run0.bind (run row36653Orientation.signs 2 0xa0523260))).map Grid.toRows)
private def box36653_6_gram306_run8 : Option (Grid 11) := box36653_6_gram306_run8Rows.map Grid.ofRows
private theorem box36653_6_gram306_run8_eq : (box36653_6_gram306_run0.bind (run row36653Orientation.signs 2 0xa0523260)) = box36653_6_gram306_run8 := by decide +kernel

private theorem box36653_6_gram306_run : box36653_6_gram305_left.bind (run row36653Orientation.signs 10 0xa0523260a120a285a0526052821065a8a2858150) = box36653_6_gram306_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa0523260a120a285a0526052821065a8a2858150 box36653_6_gram306_run0_eq (box36653_6_gram306_run8_eq)

private def box36653_6_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram306_run8 0 0 0 5 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram306_left : Option (Grid 11) := box36653_6_gram306_leftRows.map Grid.ofRows
private theorem box36653_6_gram306_left_eq : splitChild? row36653Orientation.signs box36653_6_gram306_run8 0 0 0 5 (108188775249349) false = box36653_6_gram306_left := by decide +kernel

private def box36653_6_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram306_run8 0 0 0 5 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram306_right : Option (Grid 11) := box36653_6_gram306_rightRows.map Grid.ofRows
private theorem box36653_6_gram306_right_eq : splitChild? row36653Orientation.signs box36653_6_gram306_run8 0 0 0 5 (108188775249349) true = box36653_6_gram306_right := by decide +kernel

private def box36653_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram306_left.bind (run row36653Orientation.signs 7 0x80a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_6_gram307_run0 : Option (Grid 11) := box36653_6_gram307_run0Rows.map Grid.ofRows
private theorem box36653_6_gram307_run0_eq : (box36653_6_gram306_left.bind (run row36653Orientation.signs 7 0x80a5a085a083a321318081502150)) = box36653_6_gram307_run0 := by decide +kernel

private theorem box36653_6_gram307_run : box36653_6_gram306_left.bind (run row36653Orientation.signs 7 0x80a5a085a083a321318081502150) = box36653_6_gram307_run0 :=
  box36653_6_gram307_run0_eq

def box36653_6_gram307 : Tree 11 := .close 7 0x80a5a085a083a321318081502150
private theorem box36653_6_gram307_checked : box36653_6_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram306_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram307_run (by decide +kernel)

private def box36653_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram306_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_6_gram308_run0 : Option (Grid 11) := box36653_6_gram308_run0Rows.map Grid.ofRows
private theorem box36653_6_gram308_run0_eq : (box36653_6_gram306_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150)) = box36653_6_gram308_run0 := by decide +kernel

private theorem box36653_6_gram308_run : box36653_6_gram306_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150) = box36653_6_gram308_run0 :=
  box36653_6_gram308_run0_eq

def box36653_6_gram308 : Tree 11 := .close 8 0x50a880a5a085a083a321318081502150
private theorem box36653_6_gram308_checked : box36653_6_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram306_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram308_run (by decide +kernel)

def box36653_6_gram306 : Tree 11 := .split 10 0xa0523260a120a285a0526052821065a8a2858150 0 5 (108188775249349) box36653_6_gram307 box36653_6_gram308
private theorem box36653_6_gram306_checked : box36653_6_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram305_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram306_run box36653_6_gram306_left_eq box36653_6_gram306_right_eq box36653_6_gram307_checked box36653_6_gram308_checked

private def box36653_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram305_right.bind (run row36653Orientation.signs 3 0x53a8a2858250))).map Grid.toRows)
private def box36653_6_gram309_run0 : Option (Grid 11) := box36653_6_gram309_run0Rows.map Grid.ofRows
private theorem box36653_6_gram309_run0_eq : (box36653_6_gram305_right.bind (run row36653Orientation.signs 3 0x53a8a2858250)) = box36653_6_gram309_run0 := by decide +kernel

private theorem box36653_6_gram309_run : box36653_6_gram305_right.bind (run row36653Orientation.signs 3 0x53a8a2858250) = box36653_6_gram309_run0 :=
  box36653_6_gram309_run0_eq

private def box36653_6_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram309_run0 0 0 0 5 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram309_left : Option (Grid 11) := box36653_6_gram309_leftRows.map Grid.ofRows
private theorem box36653_6_gram309_left_eq : splitChild? row36653Orientation.signs box36653_6_gram309_run0 0 0 0 5 (108188775249349) false = box36653_6_gram309_left := by decide +kernel

private def box36653_6_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram309_run0 0 0 0 5 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram309_right : Option (Grid 11) := box36653_6_gram309_rightRows.map Grid.ofRows
private theorem box36653_6_gram309_right_eq : splitChild? row36653Orientation.signs box36653_6_gram309_run0 0 0 0 5 (108188775249349) true = box36653_6_gram309_right := by decide +kernel

private def box36653_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram309_left.bind (run row36653Orientation.signs 7 0x30a5a385a0858053a05253805310))).map Grid.toRows)
private def box36653_6_gram310_run0 : Option (Grid 11) := box36653_6_gram310_run0Rows.map Grid.ofRows
private theorem box36653_6_gram310_run0_eq : (box36653_6_gram309_left.bind (run row36653Orientation.signs 7 0x30a5a385a0858053a05253805310)) = box36653_6_gram310_run0 := by decide +kernel

private theorem box36653_6_gram310_run : box36653_6_gram309_left.bind (run row36653Orientation.signs 7 0x30a5a385a0858053a05253805310) = box36653_6_gram310_run0 :=
  box36653_6_gram310_run0_eq

def box36653_6_gram310 : Tree 11 := .close 7 0x30a5a385a0858053a05253805310
private theorem box36653_6_gram310_checked : box36653_6_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram309_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram310_run (by decide +kernel)

private def box36653_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram309_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_6_gram311_run0 : Option (Grid 11) := box36653_6_gram311_run0Rows.map Grid.ofRows
private theorem box36653_6_gram311_run0_eq : (box36653_6_gram309_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150)) = box36653_6_gram311_run0 := by decide +kernel

private def box36653_6_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram311_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_6_gram311_run8 : Option (Grid 11) := box36653_6_gram311_run8Rows.map Grid.ofRows
private theorem box36653_6_gram311_run8_eq : (box36653_6_gram311_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_6_gram311_run8 := by decide +kernel

private theorem box36653_6_gram311_run : box36653_6_gram309_right.bind (run row36653Orientation.signs 10 0x80535380531053a8a386a6856582318082508150) = box36653_6_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a386a6856582318082508150 box36653_6_gram311_run0_eq (box36653_6_gram311_run8_eq)

def box36653_6_gram311 : Tree 11 := .close 10 0x80535380531053a8a386a6856582318082508150
private theorem box36653_6_gram311_checked : box36653_6_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram309_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram311_run (by decide +kernel)

def box36653_6_gram309 : Tree 11 := .split 3 0x53a8a2858250 0 5 (108188775249349) box36653_6_gram310 box36653_6_gram311
private theorem box36653_6_gram309_checked : box36653_6_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram305_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram309_run box36653_6_gram309_left_eq box36653_6_gram309_right_eq box36653_6_gram310_checked box36653_6_gram311_checked

def box36653_6_gram305 : Tree 11 := .split 3 0xa08331808150 5 8 (-120908491555489) box36653_6_gram306 box36653_6_gram309
private theorem box36653_6_gram305_checked : box36653_6_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram304_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram305_run box36653_6_gram305_left_eq box36653_6_gram305_right_eq box36653_6_gram306_checked box36653_6_gram309_checked

private def box36653_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram304_right.bind (run row36653Orientation.signs 5 0x43803260421060834083))).map Grid.toRows)
private def box36653_6_gram312_run0 : Option (Grid 11) := box36653_6_gram312_run0Rows.map Grid.ofRows
private theorem box36653_6_gram312_run0_eq : (box36653_6_gram304_right.bind (run row36653Orientation.signs 5 0x43803260421060834083)) = box36653_6_gram312_run0 := by decide +kernel

private theorem box36653_6_gram312_run : box36653_6_gram304_right.bind (run row36653Orientation.signs 5 0x43803260421060834083) = box36653_6_gram312_run0 :=
  box36653_6_gram312_run0_eq

private def box36653_6_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram312_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram312_left : Option (Grid 11) := box36653_6_gram312_leftRows.map Grid.ofRows
private theorem box36653_6_gram312_left_eq : splitChild? row36653Orientation.signs box36653_6_gram312_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram312_left := by decide +kernel

private def box36653_6_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram312_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram312_right : Option (Grid 11) := box36653_6_gram312_rightRows.map Grid.ofRows
private theorem box36653_6_gram312_right_eq : splitChild? row36653Orientation.signs box36653_6_gram312_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram312_right := by decide +kernel

private def box36653_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram312_left.bind (run row36653Orientation.signs 8 0x53603260a0526052a28565825310821031808150))).map Grid.toRows)
private def box36653_6_gram313_run0 : Option (Grid 11) := box36653_6_gram313_run0Rows.map Grid.ofRows
private theorem box36653_6_gram313_run0_eq : (box36653_6_gram312_left.bind (run row36653Orientation.signs 8 0x53603260a0526052a28565825310821031808150)) = box36653_6_gram313_run0 := by decide +kernel

private def box36653_6_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram313_run0.bind (run row36653Orientation.signs 2 0x53603260))).map Grid.toRows)
private def box36653_6_gram313_run8 : Option (Grid 11) := box36653_6_gram313_run8Rows.map Grid.ofRows
private theorem box36653_6_gram313_run8_eq : (box36653_6_gram313_run0.bind (run row36653Orientation.signs 2 0x53603260)) = box36653_6_gram313_run8 := by decide +kernel

private theorem box36653_6_gram313_run : box36653_6_gram312_left.bind (run row36653Orientation.signs 10 0x53603260a0526052a28565825310821031808150) = box36653_6_gram313_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53603260a0526052a28565825310821031808150 box36653_6_gram313_run0_eq (box36653_6_gram313_run8_eq)

private def box36653_6_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram313_run8 0 0 0 5 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram313_left : Option (Grid 11) := box36653_6_gram313_leftRows.map Grid.ofRows
private theorem box36653_6_gram313_left_eq : splitChild? row36653Orientation.signs box36653_6_gram313_run8 0 0 0 5 (108188775249349) false = box36653_6_gram313_left := by decide +kernel

private def box36653_6_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram313_run8 0 0 0 5 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram313_right : Option (Grid 11) := box36653_6_gram313_rightRows.map Grid.ofRows
private theorem box36653_6_gram313_right_eq : splitChild? row36653Orientation.signs box36653_6_gram313_run8 0 0 0 5 (108188775249349) true = box36653_6_gram313_right := by decide +kernel

private def box36653_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram313_left.bind (run row36653Orientation.signs 8 0xa054a083a35154313150a12053a8a083a32153803180536081502150))).map Grid.toRows)
private def box36653_6_gram314_run0 : Option (Grid 11) := box36653_6_gram314_run0Rows.map Grid.ofRows
private theorem box36653_6_gram314_run0_eq : (box36653_6_gram313_left.bind (run row36653Orientation.signs 8 0xa054a083a35154313150a12053a8a083a32153803180536081502150)) = box36653_6_gram314_run0 := by decide +kernel

private def box36653_6_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram314_run0.bind (run row36653Orientation.signs 6 0xa054a083a35154313150a120))).map Grid.toRows)
private def box36653_6_gram314_run8 : Option (Grid 11) := box36653_6_gram314_run8Rows.map Grid.ofRows
private theorem box36653_6_gram314_run8_eq : (box36653_6_gram314_run0.bind (run row36653Orientation.signs 6 0xa054a083a35154313150a120)) = box36653_6_gram314_run8 := by decide +kernel

private theorem box36653_6_gram314_run : box36653_6_gram313_left.bind (run row36653Orientation.signs 14 0xa054a083a35154313150a12053a8a083a32153803180536081502150) = box36653_6_gram314_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a35154313150a12053a8a083a32153803180536081502150 box36653_6_gram314_run0_eq (box36653_6_gram314_run8_eq)

def box36653_6_gram314 : Tree 11 := .close 14 0xa054a083a35154313150a12053a8a083a32153803180536081502150
private theorem box36653_6_gram314_checked : box36653_6_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram313_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram314_run (by decide +kernel)

private def box36653_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram313_right.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a08354314380a360315053a8a6854085a08360524051a3216580318081502150))).map Grid.toRows)
private def box36653_6_gram315_run0 : Option (Grid 11) := box36653_6_gram315_run0Rows.map Grid.ofRows
private theorem box36653_6_gram315_run0_eq : (box36653_6_gram313_right.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a08354314380a360315053a8a6854085a08360524051a3216580318081502150)) = box36653_6_gram315_run0 := by decide +kernel

private def box36653_6_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram315_run0.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a08354314380a360315053a8a6854085))).map Grid.toRows)
private def box36653_6_gram315_run8 : Option (Grid 11) := box36653_6_gram315_run8Rows.map Grid.ofRows
private theorem box36653_6_gram315_run8_eq : (box36653_6_gram315_run0.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a08354314380a360315053a8a6854085)) = box36653_6_gram315_run8 := by decide +kernel

private def box36653_6_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram315_run8.bind (run row36653Orientation.signs 4 0x80a5a08550a4a054))).map Grid.toRows)
private def box36653_6_gram315_run16 : Option (Grid 11) := box36653_6_gram315_run16Rows.map Grid.ofRows
private theorem box36653_6_gram315_run16_eq : (box36653_6_gram315_run8.bind (run row36653Orientation.signs 4 0x80a5a08550a4a054)) = box36653_6_gram315_run16 := by decide +kernel

private theorem box36653_6_gram315_run : box36653_6_gram313_right.bind (run row36653Orientation.signs 20 0x80a5a08550a4a054a08354314380a360315053a8a6854085a08360524051a3216580318081502150) = box36653_6_gram315_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x80a5a08550a4a054a08354314380a360315053a8a6854085a08360524051a3216580318081502150 box36653_6_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x80a5a08550a4a054a08354314380a360315053a8a6854085 box36653_6_gram315_run8_eq (box36653_6_gram315_run16_eq))

def box36653_6_gram315 : Tree 11 := .close 20 0x80a5a08550a4a054a08354314380a360315053a8a6854085a08360524051a3216580318081502150
private theorem box36653_6_gram315_checked : box36653_6_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram313_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram315_run (by decide +kernel)

def box36653_6_gram313 : Tree 11 := .split 10 0x53603260a0526052a28565825310821031808150 0 5 (108188775249349) box36653_6_gram314 box36653_6_gram315
private theorem box36653_6_gram313_checked : box36653_6_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram312_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram313_run box36653_6_gram313_left_eq box36653_6_gram313_right_eq box36653_6_gram314_checked box36653_6_gram315_checked

private def box36653_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram312_right.bind (run row36653Orientation.signs 8 0x53a8a3424286a2858210a18531808150))).map Grid.toRows)
private def box36653_6_gram316_run0 : Option (Grid 11) := box36653_6_gram316_run0Rows.map Grid.ofRows
private theorem box36653_6_gram316_run0_eq : (box36653_6_gram312_right.bind (run row36653Orientation.signs 8 0x53a8a3424286a2858210a18531808150)) = box36653_6_gram316_run0 := by decide +kernel

private theorem box36653_6_gram316_run : box36653_6_gram312_right.bind (run row36653Orientation.signs 8 0x53a8a3424286a2858210a18531808150) = box36653_6_gram316_run0 :=
  box36653_6_gram316_run0_eq

private def box36653_6_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram316_run0 0 0 0 5 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram316_left : Option (Grid 11) := box36653_6_gram316_leftRows.map Grid.ofRows
private theorem box36653_6_gram316_left_eq : splitChild? row36653Orientation.signs box36653_6_gram316_run0 0 0 0 5 (108188775249349) false = box36653_6_gram316_left := by decide +kernel

private def box36653_6_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram316_run0 0 0 0 5 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram316_right : Option (Grid 11) := box36653_6_gram316_rightRows.map Grid.ofRows
private theorem box36653_6_gram316_right_eq : splitChild? row36653Orientation.signs box36653_6_gram316_run0 0 0 0 5 (108188775249349) true = box36653_6_gram316_right := by decide +kernel

private def box36653_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram316_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a08350838053a05253805310))).map Grid.toRows)
private def box36653_6_gram317_run0 : Option (Grid 11) := box36653_6_gram317_run0Rows.map Grid.ofRows
private theorem box36653_6_gram317_run0_eq : (box36653_6_gram316_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a08350838053a05253805310)) = box36653_6_gram317_run0 := by decide +kernel

private def box36653_6_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram317_run0.bind (run row36653Orientation.signs 1 0x30a5))).map Grid.toRows)
private def box36653_6_gram317_run8 : Option (Grid 11) := box36653_6_gram317_run8Rows.map Grid.ofRows
private theorem box36653_6_gram317_run8_eq : (box36653_6_gram317_run0.bind (run row36653Orientation.signs 1 0x30a5)) = box36653_6_gram317_run8 := by decide +kernel

private theorem box36653_6_gram317_run : box36653_6_gram316_left.bind (run row36653Orientation.signs 9 0x30a5a385a085a08350838053a05253805310) = box36653_6_gram317_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x30a5a385a085a08350838053a05253805310 box36653_6_gram317_run0_eq (box36653_6_gram317_run8_eq)

def box36653_6_gram317 : Tree 11 := .close 9 0x30a5a385a085a08350838053a05253805310
private theorem box36653_6_gram317_checked : box36653_6_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram317_run (by decide +kernel)

private def box36653_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram316_right.bind (run row36653Orientation.signs 8 0x805353805320321053a8a321318081502150))).map Grid.toRows)
private def box36653_6_gram318_run0 : Option (Grid 11) := box36653_6_gram318_run0Rows.map Grid.ofRows
private theorem box36653_6_gram318_run0_eq : (box36653_6_gram316_right.bind (run row36653Orientation.signs 8 0x805353805320321053a8a321318081502150)) = box36653_6_gram318_run0 := by decide +kernel

private def box36653_6_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram318_run0.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_6_gram318_run8 : Option (Grid 11) := box36653_6_gram318_run8Rows.map Grid.ofRows
private theorem box36653_6_gram318_run8_eq : (box36653_6_gram318_run0.bind (run row36653Orientation.signs 1 0x8053)) = box36653_6_gram318_run8 := by decide +kernel

private theorem box36653_6_gram318_run : box36653_6_gram316_right.bind (run row36653Orientation.signs 9 0x805353805320321053a8a321318081502150) = box36653_6_gram318_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x805353805320321053a8a321318081502150 box36653_6_gram318_run0_eq (box36653_6_gram318_run8_eq)

def box36653_6_gram318 : Tree 11 := .close 9 0x805353805320321053a8a321318081502150
private theorem box36653_6_gram318_checked : box36653_6_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram318_run (by decide +kernel)

def box36653_6_gram316 : Tree 11 := .split 8 0x53a8a3424286a2858210a18531808150 0 5 (108188775249349) box36653_6_gram317 box36653_6_gram318
private theorem box36653_6_gram316_checked : box36653_6_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram312_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram316_run box36653_6_gram316_left_eq box36653_6_gram316_right_eq box36653_6_gram317_checked box36653_6_gram318_checked

def box36653_6_gram312 : Tree 11 := .split 5 0x43803260421060834083 5 8 (-120908491555489) box36653_6_gram313 box36653_6_gram316
private theorem box36653_6_gram312_checked : box36653_6_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram304_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram312_run box36653_6_gram312_left_eq box36653_6_gram312_right_eq box36653_6_gram313_checked box36653_6_gram316_checked

def box36653_6_gram304 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram305 box36653_6_gram312
private theorem box36653_6_gram304_checked : box36653_6_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram303_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram304_run box36653_6_gram304_left_eq box36653_6_gram304_right_eq box36653_6_gram305_checked box36653_6_gram312_checked

private def box36653_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram303_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_6_gram319_run0 : Option (Grid 11) := box36653_6_gram319_run0Rows.map Grid.ofRows
private theorem box36653_6_gram319_run0_eq : (box36653_6_gram303_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_6_gram319_run0 := by decide +kernel

private theorem box36653_6_gram319_run : box36653_6_gram303_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_6_gram319_run0 :=
  box36653_6_gram319_run0_eq

private def box36653_6_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram319_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram319_left : Option (Grid 11) := box36653_6_gram319_leftRows.map Grid.ofRows
private theorem box36653_6_gram319_left_eq : splitChild? row36653Orientation.signs box36653_6_gram319_run0 0 0 0 8 (120908491555488) false = box36653_6_gram319_left := by decide +kernel

private def box36653_6_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram319_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram319_right : Option (Grid 11) := box36653_6_gram319_rightRows.map Grid.ofRows
private theorem box36653_6_gram319_right_eq : splitChild? row36653Orientation.signs box36653_6_gram319_run0 0 0 0 8 (120908491555488) true = box36653_6_gram319_right := by decide +kernel

private theorem box36653_6_gram320_run : box36653_6_gram319_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram319_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram319_left

private def box36653_6_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram319_left 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram320_left : Option (Grid 11) := box36653_6_gram320_leftRows.map Grid.ofRows
private theorem box36653_6_gram320_left_eq : splitChild? row36653Orientation.signs box36653_6_gram319_left 0 0 5 8 (-120908491555489) false = box36653_6_gram320_left := by decide +kernel

private def box36653_6_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram319_left 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram320_right : Option (Grid 11) := box36653_6_gram320_rightRows.map Grid.ofRows
private theorem box36653_6_gram320_right_eq : splitChild? row36653Orientation.signs box36653_6_gram319_left 0 0 5 8 (-120908491555489) true = box36653_6_gram320_right := by decide +kernel

private def box36653_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram320_left.bind (run row36653Orientation.signs 8 0x64a0a083a052a685a285a38460524380821065a8408542518150))).map Grid.toRows)
private def box36653_6_gram321_run0 : Option (Grid 11) := box36653_6_gram321_run0Rows.map Grid.ofRows
private theorem box36653_6_gram321_run0_eq : (box36653_6_gram320_left.bind (run row36653Orientation.signs 8 0x64a0a083a052a685a285a38460524380821065a8408542518150)) = box36653_6_gram321_run0 := by decide +kernel

private def box36653_6_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram321_run0.bind (run row36653Orientation.signs 5 0x64a0a083a052a685a285))).map Grid.toRows)
private def box36653_6_gram321_run8 : Option (Grid 11) := box36653_6_gram321_run8Rows.map Grid.ofRows
private theorem box36653_6_gram321_run8_eq : (box36653_6_gram321_run0.bind (run row36653Orientation.signs 5 0x64a0a083a052a685a285)) = box36653_6_gram321_run8 := by decide +kernel

private theorem box36653_6_gram321_run : box36653_6_gram320_left.bind (run row36653Orientation.signs 13 0x64a0a083a052a685a285a38460524380821065a8408542518150) = box36653_6_gram321_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x64a0a083a052a685a285a38460524380821065a8408542518150 box36653_6_gram321_run0_eq (box36653_6_gram321_run8_eq)

private def box36653_6_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram321_run8 0 0 0 5 (133628207861626) false).map Grid.toRows)
private def box36653_6_gram321_left : Option (Grid 11) := box36653_6_gram321_leftRows.map Grid.ofRows
private theorem box36653_6_gram321_left_eq : splitChild? row36653Orientation.signs box36653_6_gram321_run8 0 0 0 5 (133628207861626) false = box36653_6_gram321_left := by decide +kernel

private def box36653_6_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram321_run8 0 0 0 5 (133628207861626) true).map Grid.toRows)
private def box36653_6_gram321_right : Option (Grid 11) := box36653_6_gram321_rightRows.map Grid.ofRows
private theorem box36653_6_gram321_right_eq : splitChild? row36653Orientation.signs box36653_6_gram321_run8 0 0 0 5 (133628207861626) true = box36653_6_gram321_right := by decide +kernel

private def box36653_6_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram321_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150))).map Grid.toRows)
private def box36653_6_gram322_run0 : Option (Grid 11) := box36653_6_gram322_run0Rows.map Grid.ofRows
private theorem box36653_6_gram322_run0_eq : (box36653_6_gram321_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150)) = box36653_6_gram322_run0 := by decide +kernel

private def box36653_6_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram322_run0.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a3424286a285))).map Grid.toRows)
private def box36653_6_gram322_run8 : Option (Grid 11) := box36653_6_gram322_run8Rows.map Grid.ofRows
private theorem box36653_6_gram322_run8_eq : (box36653_6_gram322_run0.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a3424286a285)) = box36653_6_gram322_run8 := by decide +kernel

private theorem box36653_6_gram322_run : box36653_6_gram321_left.bind (run row36653Orientation.signs 15 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150) = box36653_6_gram322_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150 box36653_6_gram322_run0_eq (box36653_6_gram322_run8_eq)

def box36653_6_gram322 : Tree 11 := .close 15 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150
private theorem box36653_6_gram322_checked : box36653_6_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram321_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram322_run (by decide +kernel)

private def box36653_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram321_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25480a36042104286a685a285a05460524051548082506520))).map Grid.toRows)
private def box36653_6_gram323_run0 : Option (Grid 11) := box36653_6_gram323_run0Rows.map Grid.ofRows
private theorem box36653_6_gram323_run0_eq : (box36653_6_gram321_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25480a36042104286a685a285a05460524051548082506520)) = box36653_6_gram323_run0 := by decide +kernel

private def box36653_6_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram323_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25480a36042104286))).map Grid.toRows)
private def box36653_6_gram323_run8 : Option (Grid 11) := box36653_6_gram323_run8Rows.map Grid.ofRows
private theorem box36653_6_gram323_run8_eq : (box36653_6_gram323_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25480a36042104286)) = box36653_6_gram323_run8 := by decide +kernel

private def box36653_6_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram323_run8.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_6_gram323_run16 : Option (Grid 11) := box36653_6_gram323_run16Rows.map Grid.ofRows
private theorem box36653_6_gram323_run16_eq : (box36653_6_gram323_run8.bind (run row36653Orientation.signs 1 0xa450)) = box36653_6_gram323_run16 := by decide +kernel

private theorem box36653_6_gram323_run : box36653_6_gram321_right.bind (run row36653Orientation.signs 17 0xa450541040a5a08340a25480a36042104286a685a285a05460524051548082506520) = box36653_6_gram323_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa450541040a5a08340a25480a36042104286a685a285a05460524051548082506520 box36653_6_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a08340a25480a36042104286 box36653_6_gram323_run8_eq (box36653_6_gram323_run16_eq))

def box36653_6_gram323 : Tree 11 := .close 17 0xa450541040a5a08340a25480a36042104286a685a285a05460524051548082506520
private theorem box36653_6_gram323_checked : box36653_6_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram321_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram323_run (by decide +kernel)

def box36653_6_gram321 : Tree 11 := .split 13 0x64a0a083a052a685a285a38460524380821065a8408542518150 0 5 (133628207861626) box36653_6_gram322 box36653_6_gram323
private theorem box36653_6_gram321_checked : box36653_6_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram320_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram321_run box36653_6_gram321_left_eq box36653_6_gram321_right_eq box36653_6_gram322_checked box36653_6_gram323_checked

private theorem box36653_6_gram324_run : box36653_6_gram320_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram320_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram320_right

private def box36653_6_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram320_right 0 0 0 5 (133628207861626) false).map Grid.toRows)
private def box36653_6_gram324_left : Option (Grid 11) := box36653_6_gram324_leftRows.map Grid.ofRows
private theorem box36653_6_gram324_left_eq : splitChild? row36653Orientation.signs box36653_6_gram320_right 0 0 0 5 (133628207861626) false = box36653_6_gram324_left := by decide +kernel

private def box36653_6_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram320_right 0 0 0 5 (133628207861626) true).map Grid.toRows)
private def box36653_6_gram324_right : Option (Grid 11) := box36653_6_gram324_rightRows.map Grid.ofRows
private theorem box36653_6_gram324_right_eq : splitChild? row36653Orientation.signs box36653_6_gram320_right 0 0 0 5 (133628207861626) true = box36653_6_gram324_right := by decide +kernel

private def box36653_6_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram324_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_6_gram325_run0 : Option (Grid 11) := box36653_6_gram325_run0Rows.map Grid.ofRows
private theorem box36653_6_gram325_run0_eq : (box36653_6_gram324_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_6_gram325_run0 := by decide +kernel

private def box36653_6_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram325_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_6_gram325_run8 : Option (Grid 11) := box36653_6_gram325_run8Rows.map Grid.ofRows
private theorem box36653_6_gram325_run8_eq : (box36653_6_gram325_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_6_gram325_run8 := by decide +kernel

private theorem box36653_6_gram325_run : box36653_6_gram324_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_6_gram325_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_6_gram325_run0_eq (box36653_6_gram325_run8_eq)

def box36653_6_gram325 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_6_gram325_checked : box36653_6_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram324_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram325_run (by decide +kernel)

private def box36653_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram324_right.bind (run row36653Orientation.signs 8 0x853053a8a3424286643132606120a28561846483603253804380532082104210321040513180825081502150))).map Grid.toRows)
private def box36653_6_gram326_run0 : Option (Grid 11) := box36653_6_gram326_run0Rows.map Grid.ofRows
private theorem box36653_6_gram326_run0_eq : (box36653_6_gram324_right.bind (run row36653Orientation.signs 8 0x853053a8a3424286643132606120a28561846483603253804380532082104210321040513180825081502150)) = box36653_6_gram326_run0 := by decide +kernel

private def box36653_6_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram326_run0.bind (run row36653Orientation.signs 8 0x853053a8a3424286643132606120a285618464836032538043805320))).map Grid.toRows)
private def box36653_6_gram326_run8 : Option (Grid 11) := box36653_6_gram326_run8Rows.map Grid.ofRows
private theorem box36653_6_gram326_run8_eq : (box36653_6_gram326_run0.bind (run row36653Orientation.signs 8 0x853053a8a3424286643132606120a285618464836032538043805320)) = box36653_6_gram326_run8 := by decide +kernel

private def box36653_6_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram326_run8.bind (run row36653Orientation.signs 6 0x853053a8a342428664313260))).map Grid.toRows)
private def box36653_6_gram326_run16 : Option (Grid 11) := box36653_6_gram326_run16Rows.map Grid.ofRows
private theorem box36653_6_gram326_run16_eq : (box36653_6_gram326_run8.bind (run row36653Orientation.signs 6 0x853053a8a342428664313260)) = box36653_6_gram326_run16 := by decide +kernel

private theorem box36653_6_gram326_run : box36653_6_gram324_right.bind (run row36653Orientation.signs 22 0x853053a8a3424286643132606120a28561846483603253804380532082104210321040513180825081502150) = box36653_6_gram326_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x853053a8a3424286643132606120a28561846483603253804380532082104210321040513180825081502150 box36653_6_gram326_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x853053a8a3424286643132606120a285618464836032538043805320 box36653_6_gram326_run8_eq (box36653_6_gram326_run16_eq))

def box36653_6_gram326 : Tree 11 := .close 22 0x853053a8a3424286643132606120a28561846483603253804380532082104210321040513180825081502150
private theorem box36653_6_gram326_checked : box36653_6_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram324_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram326_run (by decide +kernel)

def box36653_6_gram324 : Tree 11 := .split 0 0x0 0 5 (133628207861626) box36653_6_gram325 box36653_6_gram326
private theorem box36653_6_gram324_checked : box36653_6_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram320_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram324_run box36653_6_gram324_left_eq box36653_6_gram324_right_eq box36653_6_gram325_checked box36653_6_gram326_checked

def box36653_6_gram320 : Tree 11 := .split 0 0x0 5 8 (-120908491555489) box36653_6_gram321 box36653_6_gram324
private theorem box36653_6_gram320_checked : box36653_6_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram319_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram320_run box36653_6_gram320_left_eq box36653_6_gram320_right_eq box36653_6_gram321_checked box36653_6_gram324_checked

private def box36653_6_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram319_right.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8a285a384a64343808210408331808150))).map Grid.toRows)
private def box36653_6_gram327_run0 : Option (Grid 11) := box36653_6_gram327_run0Rows.map Grid.ofRows
private theorem box36653_6_gram327_run0_eq : (box36653_6_gram319_right.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8a285a384a64343808210408331808150)) = box36653_6_gram327_run0 := by decide +kernel

private def box36653_6_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram327_run0.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8))).map Grid.toRows)
private def box36653_6_gram327_run8 : Option (Grid 11) := box36653_6_gram327_run8Rows.map Grid.ofRows
private theorem box36653_6_gram327_run8_eq : (box36653_6_gram327_run0.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8)) = box36653_6_gram327_run8 := by decide +kernel

private def box36653_6_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram327_run8.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a3605360643065206120))).map Grid.toRows)
private def box36653_6_gram327_run16 : Option (Grid 11) := box36653_6_gram327_run16Rows.map Grid.ofRows
private theorem box36653_6_gram327_run16_eq : (box36653_6_gram327_run8.bind (run row36653Orientation.signs 8 0x4086605264313150653053a86184a3544380a3605360643065206120)) = box36653_6_gram327_run16 := by decide +kernel

private def box36653_6_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram327_run16.bind (run row36653Orientation.signs 6 0x4086605264313150653053a8))).map Grid.toRows)
private def box36653_6_gram327_run24 : Option (Grid 11) := box36653_6_gram327_run24Rows.map Grid.ofRows
private theorem box36653_6_gram327_run24_eq : (box36653_6_gram327_run16.bind (run row36653Orientation.signs 6 0x4086605264313150653053a8)) = box36653_6_gram327_run24 := by decide +kernel

private theorem box36653_6_gram327_run : box36653_6_gram319_right.bind (run row36653Orientation.signs 30 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8a285a384a64343808210408331808150) = box36653_6_gram327_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8a285a384a64343808210408331808150 box36653_6_gram327_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8 box36653_6_gram327_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x4086605264313150653053a86184a3544380a3605360643065206120 box36653_6_gram327_run16_eq (box36653_6_gram327_run24_eq)))

def box36653_6_gram327 : Tree 11 := .close 30 0x4086605264313150653053a86184a3544380a36053606430652061205410a0834063a0526052532065a853a8a285a384a64343808210408331808150
private theorem box36653_6_gram327_checked : box36653_6_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram319_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram327_run (by decide +kernel)

def box36653_6_gram319 : Tree 11 := .split 2 0x40512150 0 8 (120908491555488) box36653_6_gram320 box36653_6_gram327
private theorem box36653_6_gram319_checked : box36653_6_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram303_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram319_run box36653_6_gram319_left_eq box36653_6_gram319_right_eq box36653_6_gram320_checked box36653_6_gram327_checked

def box36653_6_gram303 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram304 box36653_6_gram319
private theorem box36653_6_gram303_checked : box36653_6_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram295_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram303_run box36653_6_gram303_left_eq box36653_6_gram303_right_eq box36653_6_gram304_checked box36653_6_gram319_checked

def box36653_6_gram295 : Tree 11 := .split 0 0x0 5 8 (-146347924167766) box36653_6_gram296 box36653_6_gram303
private theorem box36653_6_gram295_checked : box36653_6_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram294_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram295_run box36653_6_gram295_left_eq box36653_6_gram295_right_eq box36653_6_gram296_checked box36653_6_gram303_checked

private def box36653_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram294_right.bind (run row36653Orientation.signs 2 0x40838130))).map Grid.toRows)
private def box36653_6_gram328_run0 : Option (Grid 11) := box36653_6_gram328_run0Rows.map Grid.ofRows
private theorem box36653_6_gram328_run0_eq : (box36653_6_gram294_right.bind (run row36653Orientation.signs 2 0x40838130)) = box36653_6_gram328_run0 := by decide +kernel

private theorem box36653_6_gram328_run : box36653_6_gram294_right.bind (run row36653Orientation.signs 2 0x40838130) = box36653_6_gram328_run0 :=
  box36653_6_gram328_run0_eq

private def box36653_6_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram328_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram328_left : Option (Grid 11) := box36653_6_gram328_leftRows.map Grid.ofRows
private theorem box36653_6_gram328_left_eq : splitChild? row36653Orientation.signs box36653_6_gram328_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram328_left := by decide +kernel

private def box36653_6_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram328_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram328_right : Option (Grid 11) := box36653_6_gram328_rightRows.map Grid.ofRows
private theorem box36653_6_gram328_right_eq : splitChild? row36653Orientation.signs box36653_6_gram328_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram328_right := by decide +kernel

private def box36653_6_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram328_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a384618481524380536032606120641054108210421082a54085618453626152605265808150))).map Grid.toRows)
private def box36653_6_gram329_run0 : Option (Grid 11) := box36653_6_gram329_run0Rows.map Grid.ofRows
private theorem box36653_6_gram329_run0_eq : (box36653_6_gram328_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a384618481524380536032606120641054108210421082a54085618453626152605265808150)) = box36653_6_gram329_run0 := by decide +kernel

private def box36653_6_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a3846184815243805360326061206410541082104210))).map Grid.toRows)
private def box36653_6_gram329_run8 : Option (Grid 11) := box36653_6_gram329_run8Rows.map Grid.ofRows
private theorem box36653_6_gram329_run8_eq : (box36653_6_gram329_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a3846184815243805360326061206410541082104210)) = box36653_6_gram329_run8 := by decide +kernel

private def box36653_6_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a38461848152))).map Grid.toRows)
private def box36653_6_gram329_run16 : Option (Grid 11) := box36653_6_gram329_run16Rows.map Grid.ofRows
private theorem box36653_6_gram329_run16_eq : (box36653_6_gram329_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a38461848152)) = box36653_6_gram329_run16 := by decide +kernel

private def box36653_6_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a342))).map Grid.toRows)
private def box36653_6_gram329_run24 : Option (Grid 11) := box36653_6_gram329_run24Rows.map Grid.ofRows
private theorem box36653_6_gram329_run24_eq : (box36653_6_gram329_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a342)) = box36653_6_gram329_run24 := by decide +kernel

private def box36653_6_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520))).map Grid.toRows)
private def box36653_6_gram329_run32 : Option (Grid 11) := box36653_6_gram329_run32Rows.map Grid.ofRows
private theorem box36653_6_gram329_run32_eq : (box36653_6_gram329_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520)) = box36653_6_gram329_run32 := by decide +kernel

private def box36653_6_gram329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a1838153605265315431))).map Grid.toRows)
private def box36653_6_gram329_run40 : Option (Grid 11) := box36653_6_gram329_run40Rows.map Grid.ofRows
private theorem box36653_6_gram329_run40_eq : (box36653_6_gram329_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a1838153605265315431)) = box36653_6_gram329_run40 := by decide +kernel

private def box36653_6_gram329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a4))).map Grid.toRows)
private def box36653_6_gram329_run48 : Option (Grid 11) := box36653_6_gram329_run48Rows.map Grid.ofRows
private theorem box36653_6_gram329_run48_eq : (box36653_6_gram329_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a4)) = box36653_6_gram329_run48 := by decide +kernel

private def box36653_6_gram329_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram329_run48.bind (run row36653Orientation.signs 6 0x813081a531a553a4a154a183))).map Grid.toRows)
private def box36653_6_gram329_run56 : Option (Grid 11) := box36653_6_gram329_run56Rows.map Grid.ofRows
private theorem box36653_6_gram329_run56_eq : (box36653_6_gram329_run48.bind (run row36653Orientation.signs 6 0x813081a531a553a4a154a183)) = box36653_6_gram329_run56 := by decide +kernel

private theorem box36653_6_gram329_run : box36653_6_gram328_left.bind (run row36653Orientation.signs 62 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a384618481524380536032606120641054108210421082a54085618453626152605265808150) = box36653_6_gram329_run56 :=
  run_from_eq row36653Orientation.signs 8 54 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a384618481524380536032606120641054108210421082a54085618453626152605265808150 box36653_6_gram329_run0_eq (run_from_eq row36653Orientation.signs 8 46 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a3846184815243805360326061206410541082104210 box36653_6_gram329_run8_eq (run_from_eq row36653Orientation.signs 8 38 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a38461848152 box36653_6_gram329_run16_eq (run_from_eq row36653Orientation.signs 8 30 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a342 box36653_6_gram329_run24_eq (run_from_eq row36653Orientation.signs 8 22 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520 box36653_6_gram329_run32_eq (run_from_eq row36653Orientation.signs 8 14 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a1838153605265315431 box36653_6_gram329_run40_eq (run_from_eq row36653Orientation.signs 8 6 0x813081a531a553a4a154a1838153a35154313160532032a8438553a4 box36653_6_gram329_run48_eq (box36653_6_gram329_run56_eq)))))))

def box36653_6_gram329 : Tree 11 := .close 62 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a183815360526531543131606184a35481536052543131606520532053a832a842866184a354a254a3426410821053a84286a285a384618481524380536032606120641054108210421082a54085618453626152605265808150
private theorem box36653_6_gram329_checked : box36653_6_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram329_run (by decide +kernel)

private theorem box36653_6_gram330_run : box36653_6_gram328_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram328_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram328_right

private def box36653_6_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram328_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram330_left : Option (Grid 11) := box36653_6_gram330_leftRows.map Grid.ofRows
private theorem box36653_6_gram330_left_eq : splitChild? row36653Orientation.signs box36653_6_gram328_right 0 0 0 5 (120908491555488) false = box36653_6_gram330_left := by decide +kernel

private def box36653_6_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram328_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram330_right : Option (Grid 11) := box36653_6_gram330_rightRows.map Grid.ofRows
private theorem box36653_6_gram330_right_eq : splitChild? row36653Orientation.signs box36653_6_gram328_right 0 0 0 5 (120908491555488) true = box36653_6_gram330_right := by decide +kernel

private def box36653_6_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram330_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram331_run0 : Option (Grid 11) := box36653_6_gram331_run0Rows.map Grid.ofRows
private theorem box36653_6_gram331_run0_eq : (box36653_6_gram330_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram331_run0 := by decide +kernel

private theorem box36653_6_gram331_run : box36653_6_gram330_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram331_run0 :=
  box36653_6_gram331_run0_eq

private def box36653_6_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram331_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram331_left : Option (Grid 11) := box36653_6_gram331_leftRows.map Grid.ofRows
private theorem box36653_6_gram331_left_eq : splitChild? row36653Orientation.signs box36653_6_gram331_run0 0 0 0 8 (171787356780042) false = box36653_6_gram331_left := by decide +kernel

private def box36653_6_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram331_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram331_right : Option (Grid 11) := box36653_6_gram331_rightRows.map Grid.ofRows
private theorem box36653_6_gram331_right_eq : splitChild? row36653Orientation.signs box36653_6_gram331_run0 0 0 0 8 (171787356780042) true = box36653_6_gram331_right := by decide +kernel

private def box36653_6_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram331_left.bind (run row36653Orientation.signs 8 0xa34243805360326060525410421053a84286a285a3844083658243805310821031808150))).map Grid.toRows)
private def box36653_6_gram332_run0 : Option (Grid 11) := box36653_6_gram332_run0Rows.map Grid.ofRows
private theorem box36653_6_gram332_run0_eq : (box36653_6_gram331_left.bind (run row36653Orientation.signs 8 0xa34243805360326060525410421053a84286a285a3844083658243805310821031808150)) = box36653_6_gram332_run0 := by decide +kernel

private def box36653_6_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram332_run0.bind (run row36653Orientation.signs 8 0xa34243805360326060525410421053a84286a285))).map Grid.toRows)
private def box36653_6_gram332_run8 : Option (Grid 11) := box36653_6_gram332_run8Rows.map Grid.ofRows
private theorem box36653_6_gram332_run8_eq : (box36653_6_gram332_run0.bind (run row36653Orientation.signs 8 0xa34243805360326060525410421053a84286a285)) = box36653_6_gram332_run8 := by decide +kernel

private def box36653_6_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram332_run8.bind (run row36653Orientation.signs 2 0xa3424380))).map Grid.toRows)
private def box36653_6_gram332_run16 : Option (Grid 11) := box36653_6_gram332_run16Rows.map Grid.ofRows
private theorem box36653_6_gram332_run16_eq : (box36653_6_gram332_run8.bind (run row36653Orientation.signs 2 0xa3424380)) = box36653_6_gram332_run16 := by decide +kernel

private theorem box36653_6_gram332_run : box36653_6_gram331_left.bind (run row36653Orientation.signs 18 0xa34243805360326060525410421053a84286a285a3844083658243805310821031808150) = box36653_6_gram332_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa34243805360326060525410421053a84286a285a3844083658243805310821031808150 box36653_6_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa34243805360326060525410421053a84286a285 box36653_6_gram332_run8_eq (box36653_6_gram332_run16_eq))

private def box36653_6_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram332_run16 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram332_left : Option (Grid 11) := box36653_6_gram332_leftRows.map Grid.ofRows
private theorem box36653_6_gram332_left_eq : splitChild? row36653Orientation.signs box36653_6_gram332_run16 0 0 5 8 (-120908491555489) false = box36653_6_gram332_left := by decide +kernel

private def box36653_6_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram332_run16 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram332_right : Option (Grid 11) := box36653_6_gram332_rightRows.map Grid.ofRows
private theorem box36653_6_gram332_right_eq : splitChild? row36653Orientation.signs box36653_6_gram332_run16 0 0 5 8 (-120908491555489) true = box36653_6_gram332_right := by decide +kernel

private def box36653_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram332_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_6_gram333_run0 : Option (Grid 11) := box36653_6_gram333_run0Rows.map Grid.ofRows
private theorem box36653_6_gram333_run0_eq : (box36653_6_gram332_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_6_gram333_run0 := by decide +kernel

private theorem box36653_6_gram333_run : box36653_6_gram332_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_6_gram333_run0 :=
  box36653_6_gram333_run0_eq

def box36653_6_gram333 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_6_gram333_checked : box36653_6_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram333_run (by decide +kernel)

private def box36653_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram332_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8))).map Grid.toRows)
private def box36653_6_gram334_run0 : Option (Grid 11) := box36653_6_gram334_run0Rows.map Grid.ofRows
private theorem box36653_6_gram334_run0_eq : (box36653_6_gram332_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8)) = box36653_6_gram334_run0 := by decide +kernel

private theorem box36653_6_gram334_run : box36653_6_gram332_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8) = box36653_6_gram334_run0 :=
  box36653_6_gram334_run0_eq

def box36653_6_gram334 : Tree 11 := .close 7 0x532053a8a35432515431315053a8
private theorem box36653_6_gram334_checked : box36653_6_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram332_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram334_run (by decide +kernel)

def box36653_6_gram332 : Tree 11 := .split 18 0xa34243805360326060525410421053a84286a285a3844083658243805310821031808150 5 8 (-120908491555489) box36653_6_gram333 box36653_6_gram334
private theorem box36653_6_gram332_checked : box36653_6_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram332_run box36653_6_gram332_left_eq box36653_6_gram332_right_eq box36653_6_gram333_checked box36653_6_gram334_checked

private def box36653_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram331_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a3424380536032605410421053a84286a285a384408353626052658043808210))).map Grid.toRows)
private def box36653_6_gram335_run0 : Option (Grid 11) := box36653_6_gram335_run0Rows.map Grid.ofRows
private theorem box36653_6_gram335_run0_eq : (box36653_6_gram331_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a3424380536032605410421053a84286a285a384408353626052658043808210)) = box36653_6_gram335_run0 := by decide +kernel

private def box36653_6_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram335_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a3424380536032605410421053a84286))).map Grid.toRows)
private def box36653_6_gram335_run8 : Option (Grid 11) := box36653_6_gram335_run8Rows.map Grid.ofRows
private theorem box36653_6_gram335_run8_eq : (box36653_6_gram335_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a3424380536032605410421053a84286)) = box36653_6_gram335_run8 := by decide +kernel

private def box36653_6_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram335_run8.bind (run row36653Orientation.signs 4 0x532053a832a8a354))).map Grid.toRows)
private def box36653_6_gram335_run16 : Option (Grid 11) := box36653_6_gram335_run16Rows.map Grid.ofRows
private theorem box36653_6_gram335_run16_eq : (box36653_6_gram335_run8.bind (run row36653Orientation.signs 4 0x532053a832a8a354)) = box36653_6_gram335_run16 := by decide +kernel

private theorem box36653_6_gram335_run : box36653_6_gram331_right.bind (run row36653Orientation.signs 20 0x532053a832a8a354a3424380536032605410421053a84286a285a384408353626052658043808210) = box36653_6_gram335_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x532053a832a8a354a3424380536032605410421053a84286a285a384408353626052658043808210 box36653_6_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x532053a832a8a354a3424380536032605410421053a84286 box36653_6_gram335_run8_eq (box36653_6_gram335_run16_eq))

def box36653_6_gram335 : Tree 11 := .close 20 0x532053a832a8a354a3424380536032605410421053a84286a285a384408353626052658043808210
private theorem box36653_6_gram335_checked : box36653_6_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram331_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram335_run (by decide +kernel)

def box36653_6_gram331 : Tree 11 := .split 1 0x2150 0 8 (171787356780042) box36653_6_gram332 box36653_6_gram335
private theorem box36653_6_gram331_checked : box36653_6_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram330_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram331_run box36653_6_gram331_left_eq box36653_6_gram331_right_eq box36653_6_gram332_checked box36653_6_gram335_checked

private def box36653_6_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram330_right.bind (run row36653Orientation.signs 8 0x61846430438065206120605240516580815021505320))).map Grid.toRows)
private def box36653_6_gram336_run0 : Option (Grid 11) := box36653_6_gram336_run0Rows.map Grid.ofRows
private theorem box36653_6_gram336_run0_eq : (box36653_6_gram330_right.bind (run row36653Orientation.signs 8 0x61846430438065206120605240516580815021505320)) = box36653_6_gram336_run0 := by decide +kernel

private def box36653_6_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram336_run0.bind (run row36653Orientation.signs 3 0x618464304380))).map Grid.toRows)
private def box36653_6_gram336_run8 : Option (Grid 11) := box36653_6_gram336_run8Rows.map Grid.ofRows
private theorem box36653_6_gram336_run8_eq : (box36653_6_gram336_run0.bind (run row36653Orientation.signs 3 0x618464304380)) = box36653_6_gram336_run8 := by decide +kernel

private theorem box36653_6_gram336_run : box36653_6_gram330_right.bind (run row36653Orientation.signs 11 0x61846430438065206120605240516580815021505320) = box36653_6_gram336_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846430438065206120605240516580815021505320 box36653_6_gram336_run0_eq (box36653_6_gram336_run8_eq)

private def box36653_6_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram336_run8 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram336_left : Option (Grid 11) := box36653_6_gram336_leftRows.map Grid.ofRows
private theorem box36653_6_gram336_left_eq : splitChild? row36653Orientation.signs box36653_6_gram336_run8 0 0 0 8 (171787356780042) false = box36653_6_gram336_left := by decide +kernel

private def box36653_6_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram336_run8 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram336_right : Option (Grid 11) := box36653_6_gram336_rightRows.map Grid.ofRows
private theorem box36653_6_gram336_right_eq : splitChild? row36653Orientation.signs box36653_6_gram336_run8 0 0 0 8 (171787356780042) true = box36653_6_gram336_right := by decide +kernel

private def box36653_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram336_left.bind (run row36653Orientation.signs 8 0x543154605360436031606140652040864063605265315360316053a8a38461436431438031808150))).map Grid.toRows)
private def box36653_6_gram337_run0 : Option (Grid 11) := box36653_6_gram337_run0Rows.map Grid.ofRows
private theorem box36653_6_gram337_run0_eq : (box36653_6_gram336_left.bind (run row36653Orientation.signs 8 0x543154605360436031606140652040864063605265315360316053a8a38461436431438031808150)) = box36653_6_gram337_run0 := by decide +kernel

private def box36653_6_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram337_run0.bind (run row36653Orientation.signs 8 0x543154605360436031606140652040864063605265315360))).map Grid.toRows)
private def box36653_6_gram337_run8 : Option (Grid 11) := box36653_6_gram337_run8Rows.map Grid.ofRows
private theorem box36653_6_gram337_run8_eq : (box36653_6_gram337_run0.bind (run row36653Orientation.signs 8 0x543154605360436031606140652040864063605265315360)) = box36653_6_gram337_run8 := by decide +kernel

private def box36653_6_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram337_run8.bind (run row36653Orientation.signs 4 0x5431546053604360))).map Grid.toRows)
private def box36653_6_gram337_run16 : Option (Grid 11) := box36653_6_gram337_run16Rows.map Grid.ofRows
private theorem box36653_6_gram337_run16_eq : (box36653_6_gram337_run8.bind (run row36653Orientation.signs 4 0x5431546053604360)) = box36653_6_gram337_run16 := by decide +kernel

private theorem box36653_6_gram337_run : box36653_6_gram336_left.bind (run row36653Orientation.signs 20 0x543154605360436031606140652040864063605265315360316053a8a38461436431438031808150) = box36653_6_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x543154605360436031606140652040864063605265315360316053a8a38461436431438031808150 box36653_6_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x543154605360436031606140652040864063605265315360 box36653_6_gram337_run8_eq (box36653_6_gram337_run16_eq))

def box36653_6_gram337 : Tree 11 := .close 20 0x543154605360436031606140652040864063605265315360316053a8a38461436431438031808150
private theorem box36653_6_gram337_checked : box36653_6_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram337_run (by decide +kernel)

private def box36653_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram336_right.bind (run row36653Orientation.signs 8 0x604161206184406360526580438081508130))).map Grid.toRows)
private def box36653_6_gram338_run0 : Option (Grid 11) := box36653_6_gram338_run0Rows.map Grid.ofRows
private theorem box36653_6_gram338_run0_eq : (box36653_6_gram336_right.bind (run row36653Orientation.signs 8 0x604161206184406360526580438081508130)) = box36653_6_gram338_run0 := by decide +kernel

private def box36653_6_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram338_run0.bind (run row36653Orientation.signs 1 0x6041))).map Grid.toRows)
private def box36653_6_gram338_run8 : Option (Grid 11) := box36653_6_gram338_run8Rows.map Grid.ofRows
private theorem box36653_6_gram338_run8_eq : (box36653_6_gram338_run0.bind (run row36653Orientation.signs 1 0x6041)) = box36653_6_gram338_run8 := by decide +kernel

private theorem box36653_6_gram338_run : box36653_6_gram336_right.bind (run row36653Orientation.signs 9 0x604161206184406360526580438081508130) = box36653_6_gram338_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x604161206184406360526580438081508130 box36653_6_gram338_run0_eq (box36653_6_gram338_run8_eq)

def box36653_6_gram338 : Tree 11 := .close 9 0x604161206184406360526580438081508130
private theorem box36653_6_gram338_checked : box36653_6_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram338_run (by decide +kernel)

def box36653_6_gram336 : Tree 11 := .split 11 0x61846430438065206120605240516580815021505320 0 8 (171787356780042) box36653_6_gram337 box36653_6_gram338
private theorem box36653_6_gram336_checked : box36653_6_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram330_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram336_run box36653_6_gram336_left_eq box36653_6_gram336_right_eq box36653_6_gram337_checked box36653_6_gram338_checked

def box36653_6_gram330 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram331 box36653_6_gram336
private theorem box36653_6_gram330_checked : box36653_6_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram328_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram330_run box36653_6_gram330_left_eq box36653_6_gram330_right_eq box36653_6_gram331_checked box36653_6_gram336_checked

def box36653_6_gram328 : Tree 11 := .split 2 0x40838130 5 8 (-146347924167766) box36653_6_gram329 box36653_6_gram330
private theorem box36653_6_gram328_checked : box36653_6_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram294_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram328_run box36653_6_gram328_left_eq box36653_6_gram328_right_eq box36653_6_gram329_checked box36653_6_gram330_checked

def box36653_6_gram294 : Tree 11 := .split 1 0x2150 0 8 (146347924167765) box36653_6_gram295 box36653_6_gram328
private theorem box36653_6_gram294_checked : box36653_6_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram293_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram294_run box36653_6_gram294_left_eq box36653_6_gram294_right_eq box36653_6_gram295_checked box36653_6_gram328_checked

private def box36653_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram293_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_6_gram339_run0 : Option (Grid 11) := box36653_6_gram339_run0Rows.map Grid.ofRows
private theorem box36653_6_gram339_run0_eq : (box36653_6_gram293_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_6_gram339_run0 := by decide +kernel

private theorem box36653_6_gram339_run : box36653_6_gram293_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_6_gram339_run0 :=
  box36653_6_gram339_run0_eq

private def box36653_6_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram339_run0 0 0 0 8 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram339_left : Option (Grid 11) := box36653_6_gram339_leftRows.map Grid.ofRows
private theorem box36653_6_gram339_left_eq : splitChild? row36653Orientation.signs box36653_6_gram339_run0 0 0 0 8 (146347924167765) false = box36653_6_gram339_left := by decide +kernel

private def box36653_6_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram339_run0 0 0 0 8 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram339_right : Option (Grid 11) := box36653_6_gram339_rightRows.map Grid.ofRows
private theorem box36653_6_gram339_right_eq : splitChild? row36653Orientation.signs box36653_6_gram339_run0 0 0 0 8 (146347924167765) true = box36653_6_gram339_right := by decide +kernel

private def box36653_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram339_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_6_gram340_run0 : Option (Grid 11) := box36653_6_gram340_run0Rows.map Grid.ofRows
private theorem box36653_6_gram340_run0_eq : (box36653_6_gram339_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_6_gram340_run0 := by decide +kernel

private theorem box36653_6_gram340_run : box36653_6_gram339_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_6_gram340_run0 :=
  box36653_6_gram340_run0_eq

private def box36653_6_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram340_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram340_left : Option (Grid 11) := box36653_6_gram340_leftRows.map Grid.ofRows
private theorem box36653_6_gram340_left_eq : splitChild? row36653Orientation.signs box36653_6_gram340_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram340_left := by decide +kernel

private def box36653_6_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram340_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram340_right : Option (Grid 11) := box36653_6_gram340_rightRows.map Grid.ofRows
private theorem box36653_6_gram340_right_eq : splitChild? row36653Orientation.signs box36653_6_gram340_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram340_right := by decide +kernel

private def box36653_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram340_left.bind (run row36653Orientation.signs 8 0x40866052504165a84086a643605243806430652040856052405165805480))).map Grid.toRows)
private def box36653_6_gram341_run0 : Option (Grid 11) := box36653_6_gram341_run0Rows.map Grid.ofRows
private theorem box36653_6_gram341_run0_eq : (box36653_6_gram340_left.bind (run row36653Orientation.signs 8 0x40866052504165a84086a643605243806430652040856052405165805480)) = box36653_6_gram341_run0 := by decide +kernel

private def box36653_6_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram341_run0.bind (run row36653Orientation.signs 7 0x40866052504165a84086a6436052))).map Grid.toRows)
private def box36653_6_gram341_run8 : Option (Grid 11) := box36653_6_gram341_run8Rows.map Grid.ofRows
private theorem box36653_6_gram341_run8_eq : (box36653_6_gram341_run0.bind (run row36653Orientation.signs 7 0x40866052504165a84086a6436052)) = box36653_6_gram341_run8 := by decide +kernel

private theorem box36653_6_gram341_run : box36653_6_gram340_left.bind (run row36653Orientation.signs 15 0x40866052504165a84086a643605243806430652040856052405165805480) = box36653_6_gram341_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x40866052504165a84086a643605243806430652040856052405165805480 box36653_6_gram341_run0_eq (box36653_6_gram341_run8_eq)

def box36653_6_gram341 : Tree 11 := .close 15 0x40866052504165a84086a643605243806430652040856052405165805480
private theorem box36653_6_gram341_checked : box36653_6_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram340_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram341_run (by decide +kernel)

private theorem box36653_6_gram342_run : box36653_6_gram340_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram340_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram340_right

private def box36653_6_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram340_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram342_left : Option (Grid 11) := box36653_6_gram342_leftRows.map Grid.ofRows
private theorem box36653_6_gram342_left_eq : splitChild? row36653Orientation.signs box36653_6_gram340_right 0 0 0 5 (171787356780042) false = box36653_6_gram342_left := by decide +kernel

private def box36653_6_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram340_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram342_right : Option (Grid 11) := box36653_6_gram342_rightRows.map Grid.ofRows
private theorem box36653_6_gram342_right_eq : splitChild? row36653Orientation.signs box36653_6_gram340_right 0 0 0 5 (171787356780042) true = box36653_6_gram342_right := by decide +kernel

private def box36653_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram342_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram343_run0 : Option (Grid 11) := box36653_6_gram343_run0Rows.map Grid.ofRows
private theorem box36653_6_gram343_run0_eq : (box36653_6_gram342_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram343_run0 := by decide +kernel

private theorem box36653_6_gram343_run : box36653_6_gram342_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram343_run0 :=
  box36653_6_gram343_run0_eq

private def box36653_6_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram343_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram343_left : Option (Grid 11) := box36653_6_gram343_leftRows.map Grid.ofRows
private theorem box36653_6_gram343_left_eq : splitChild? row36653Orientation.signs box36653_6_gram343_run0 0 0 0 8 (120908491555488) false = box36653_6_gram343_left := by decide +kernel

private def box36653_6_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram343_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram343_right : Option (Grid 11) := box36653_6_gram343_rightRows.map Grid.ofRows
private theorem box36653_6_gram343_right_eq : splitChild? row36653Orientation.signs box36653_6_gram343_run0 0 0 0 8 (120908491555488) true = box36653_6_gram343_right := by decide +kernel

private def box36653_6_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram343_left.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a643405154804380405154805310405154803180))).map Grid.toRows)
private def box36653_6_gram344_run0 : Option (Grid 11) := box36653_6_gram344_run0Rows.map Grid.ofRows
private theorem box36653_6_gram344_run0_eq : (box36653_6_gram343_left.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a643405154804380405154805310405154803180)) = box36653_6_gram344_run0 := by decide +kernel

private def box36653_6_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram344_run0.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a6434051))).map Grid.toRows)
private def box36653_6_gram344_run8 : Option (Grid 11) := box36653_6_gram344_run8Rows.map Grid.ofRows
private theorem box36653_6_gram344_run8_eq : (box36653_6_gram344_run0.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a6434051)) = box36653_6_gram344_run8 := by decide +kernel

private def box36653_6_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram344_run8.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a643))).map Grid.toRows)
private def box36653_6_gram344_run16 : Option (Grid 11) := box36653_6_gram344_run16Rows.map Grid.ofRows
private theorem box36653_6_gram344_run16_eq : (box36653_6_gram344_run8.bind (run row36653Orientation.signs 8 0x4380326065a8a384a6436052405154804380652065a8a643)) = box36653_6_gram344_run16 := by decide +kernel

private def box36653_6_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram344_run16.bind (run row36653Orientation.signs 4 0x4380326065a8a384))).map Grid.toRows)
private def box36653_6_gram344_run24 : Option (Grid 11) := box36653_6_gram344_run24Rows.map Grid.ofRows
private theorem box36653_6_gram344_run24_eq : (box36653_6_gram344_run16.bind (run row36653Orientation.signs 4 0x4380326065a8a384)) = box36653_6_gram344_run24 := by decide +kernel

private theorem box36653_6_gram344_run : box36653_6_gram343_left.bind (run row36653Orientation.signs 28 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a643405154804380405154805310405154803180) = box36653_6_gram344_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a643405154804380405154805310405154803180 box36653_6_gram344_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a6434051 box36653_6_gram344_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x4380326065a8a384a6436052405154804380652065a8a643 box36653_6_gram344_run16_eq (box36653_6_gram344_run24_eq)))

private def box36653_6_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram344_run24 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram344_left : Option (Grid 11) := box36653_6_gram344_leftRows.map Grid.ofRows
private theorem box36653_6_gram344_left_eq : splitChild? row36653Orientation.signs box36653_6_gram344_run24 0 0 5 8 (-120908491555489) false = box36653_6_gram344_left := by decide +kernel

private def box36653_6_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram344_run24 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram344_right : Option (Grid 11) := box36653_6_gram344_rightRows.map Grid.ofRows
private theorem box36653_6_gram344_right_eq : splitChild? row36653Orientation.signs box36653_6_gram344_run24 0 0 5 8 (-120908491555489) true = box36653_6_gram344_right := by decide +kernel

private def box36653_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram344_left.bind (run row36653Orientation.signs 8 0x40866052405164315480438064306520612065a8408561846052405165805480318081506520))).map Grid.toRows)
private def box36653_6_gram345_run0 : Option (Grid 11) := box36653_6_gram345_run0Rows.map Grid.ofRows
private theorem box36653_6_gram345_run0_eq : (box36653_6_gram344_left.bind (run row36653Orientation.signs 8 0x40866052405164315480438064306520612065a8408561846052405165805480318081506520)) = box36653_6_gram345_run0 := by decide +kernel

private def box36653_6_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram345_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438064306520612065a84085))).map Grid.toRows)
private def box36653_6_gram345_run8 : Option (Grid 11) := box36653_6_gram345_run8Rows.map Grid.ofRows
private theorem box36653_6_gram345_run8_eq : (box36653_6_gram345_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438064306520612065a84085)) = box36653_6_gram345_run8 := by decide +kernel

private def box36653_6_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram345_run8.bind (run row36653Orientation.signs 3 0x408660524051))).map Grid.toRows)
private def box36653_6_gram345_run16 : Option (Grid 11) := box36653_6_gram345_run16Rows.map Grid.ofRows
private theorem box36653_6_gram345_run16_eq : (box36653_6_gram345_run8.bind (run row36653Orientation.signs 3 0x408660524051)) = box36653_6_gram345_run16 := by decide +kernel

private theorem box36653_6_gram345_run : box36653_6_gram344_left.bind (run row36653Orientation.signs 19 0x40866052405164315480438064306520612065a8408561846052405165805480318081506520) = box36653_6_gram345_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40866052405164315480438064306520612065a8408561846052405165805480318081506520 box36653_6_gram345_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866052405164315480438064306520612065a84085 box36653_6_gram345_run8_eq (box36653_6_gram345_run16_eq))

def box36653_6_gram345 : Tree 11 := .close 19 0x40866052405164315480438064306520612065a8408561846052405165805480318081506520
private theorem box36653_6_gram345_checked : box36653_6_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram344_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram345_run (by decide +kernel)

private def box36653_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram344_right.bind (run row36653Orientation.signs 5 0x643053a8605265206120))).map Grid.toRows)
private def box36653_6_gram346_run0 : Option (Grid 11) := box36653_6_gram346_run0Rows.map Grid.ofRows
private theorem box36653_6_gram346_run0_eq : (box36653_6_gram344_right.bind (run row36653Orientation.signs 5 0x643053a8605265206120)) = box36653_6_gram346_run0 := by decide +kernel

private theorem box36653_6_gram346_run : box36653_6_gram344_right.bind (run row36653Orientation.signs 5 0x643053a8605265206120) = box36653_6_gram346_run0 :=
  box36653_6_gram346_run0_eq

private def box36653_6_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram346_run0 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram346_left : Option (Grid 11) := box36653_6_gram346_leftRows.map Grid.ofRows
private theorem box36653_6_gram346_left_eq : splitChild? row36653Orientation.signs box36653_6_gram346_run0 0 0 0 5 (159067640473903) false = box36653_6_gram346_left := by decide +kernel

private def box36653_6_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram346_run0 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram346_right : Option (Grid 11) := box36653_6_gram346_rightRows.map Grid.ofRows
private theorem box36653_6_gram346_right_eq : splitChild? row36653Orientation.signs box36653_6_gram346_run0 0 0 0 5 (159067640473903) true = box36653_6_gram346_right := by decide +kernel

private def box36653_6_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram346_left.bind (run row36653Orientation.signs 8 0x4086406360524052405164315431423131603120651042866184605253608250815021506520))).map Grid.toRows)
private def box36653_6_gram347_run0 : Option (Grid 11) := box36653_6_gram347_run0Rows.map Grid.ofRows
private theorem box36653_6_gram347_run0_eq : (box36653_6_gram346_left.bind (run row36653Orientation.signs 8 0x4086406360524052405164315431423131603120651042866184605253608250815021506520)) = box36653_6_gram347_run0 := by decide +kernel

private def box36653_6_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram347_run0.bind (run row36653Orientation.signs 8 0x40864063605240524051643154314231316031206510))).map Grid.toRows)
private def box36653_6_gram347_run8 : Option (Grid 11) := box36653_6_gram347_run8Rows.map Grid.ofRows
private theorem box36653_6_gram347_run8_eq : (box36653_6_gram347_run0.bind (run row36653Orientation.signs 8 0x40864063605240524051643154314231316031206510)) = box36653_6_gram347_run8 := by decide +kernel

private def box36653_6_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram347_run8.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_6_gram347_run16 : Option (Grid 11) := box36653_6_gram347_run16Rows.map Grid.ofRows
private theorem box36653_6_gram347_run16_eq : (box36653_6_gram347_run8.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_6_gram347_run16 := by decide +kernel

private theorem box36653_6_gram347_run : box36653_6_gram346_left.bind (run row36653Orientation.signs 19 0x4086406360524052405164315431423131603120651042866184605253608250815021506520) = box36653_6_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086406360524052405164315431423131603120651042866184605253608250815021506520 box36653_6_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40864063605240524051643154314231316031206510 box36653_6_gram347_run8_eq (box36653_6_gram347_run16_eq))

def box36653_6_gram347 : Tree 11 := .close 19 0x4086406360524052405164315431423131603120651042866184605253608250815021506520
private theorem box36653_6_gram347_checked : box36653_6_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram347_run (by decide +kernel)

private def box36653_6_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram346_right.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a28540856184645360524051543142315480318053608250815021506520))).map Grid.toRows)
private def box36653_6_gram348_run0 : Option (Grid 11) := box36653_6_gram348_run0Rows.map Grid.ofRows
private theorem box36653_6_gram348_run0_eq : (box36653_6_gram346_right.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a28540856184645360524051543142315480318053608250815021506520)) = box36653_6_gram348_run0 := by decide +kernel

private def box36653_6_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run0.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a285408561846453605240515431))).map Grid.toRows)
private def box36653_6_gram348_run8 : Option (Grid 11) := box36653_6_gram348_run8Rows.map Grid.ofRows
private theorem box36653_6_gram348_run8_eq : (box36653_6_gram348_run0.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a285408561846453605240515431)) = box36653_6_gram348_run8 := by decide +kernel

private def box36653_6_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run8.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a34232614051643154314380536032606520612031206510))).map Grid.toRows)
private def box36653_6_gram348_run16 : Option (Grid 11) := box36653_6_gram348_run16Rows.map Grid.ofRows
private theorem box36653_6_gram348_run16_eq : (box36653_6_gram348_run8.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a34232614051643154314380536032606520612031206510)) = box36653_6_gram348_run16 := by decide +kernel

private def box36653_6_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run16.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431))).map Grid.toRows)
private def box36653_6_gram348_run24 : Option (Grid 11) := box36653_6_gram348_run24Rows.map Grid.ofRows
private theorem box36653_6_gram348_run24_eq : (box36653_6_gram348_run16.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431)) = box36653_6_gram348_run24 := by decide +kernel

private def box36653_6_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run24.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054))).map Grid.toRows)
private def box36653_6_gram348_run32 : Option (Grid 11) := box36653_6_gram348_run32Rows.map Grid.ofRows
private theorem box36653_6_gram348_run32_eq : (box36653_6_gram348_run24.bind (run row36653Orientation.signs 8 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054)) = box36653_6_gram348_run32 := by decide +kernel

private def box36653_6_gram348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run32.bind (run row36653Orientation.signs 8 0x506265424251653154314321438032603150))).map Grid.toRows)
private def box36653_6_gram348_run40 : Option (Grid 11) := box36653_6_gram348_run40Rows.map Grid.ofRows
private theorem box36653_6_gram348_run40_eq : (box36653_6_gram348_run32.bind (run row36653Orientation.signs 8 0x506265424251653154314321438032603150)) = box36653_6_gram348_run40 := by decide +kernel

private def box36653_6_gram348_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram348_run40.bind (run row36653Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36653_6_gram348_run48 : Option (Grid 11) := box36653_6_gram348_run48Rows.map Grid.ofRows
private theorem box36653_6_gram348_run48_eq : (box36653_6_gram348_run40.bind (run row36653Orientation.signs 1 0x5062)) = box36653_6_gram348_run48 := by decide +kernel

private theorem box36653_6_gram348_run : box36653_6_gram346_right.bind (run row36653Orientation.signs 49 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a28540856184645360524051543142315480318053608250815021506520) = box36653_6_gram348_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a28540856184645360524051543142315480318053608250815021506520 box36653_6_gram348_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a285408561846453605240515431 box36653_6_gram348_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a34232614051643154314380536032606520612031206510 box36653_6_gram348_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431 box36653_6_gram348_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054 box36653_6_gram348_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x506265424251653154314321438032603150 box36653_6_gram348_run40_eq (box36653_6_gram348_run48_eq))))))

def box36653_6_gram348 : Tree 11 := .close 49 0x5062654242516531543143214380326031505320312053a840a64286a685a354a054a083a643a0526052a342326140516431543143805360326065206120312065104286a28540856184645360524051543142315480318053608250815021506520
private theorem box36653_6_gram348_checked : box36653_6_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram346_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram348_run (by decide +kernel)

def box36653_6_gram346 : Tree 11 := .split 5 0x643053a8605265206120 0 5 (159067640473903) box36653_6_gram347 box36653_6_gram348
private theorem box36653_6_gram346_checked : box36653_6_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram344_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram346_run box36653_6_gram346_left_eq box36653_6_gram346_right_eq box36653_6_gram347_checked box36653_6_gram348_checked

def box36653_6_gram344 : Tree 11 := .split 28 0x4380326065a8a384a6436052405154804380652065a8a6436052405154804380421065a8a643405154804380405154805310405154803180 5 8 (-120908491555489) box36653_6_gram345 box36653_6_gram346
private theorem box36653_6_gram344_checked : box36653_6_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram343_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram344_run box36653_6_gram344_left_eq box36653_6_gram344_right_eq box36653_6_gram345_checked box36653_6_gram346_checked

private def box36653_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram343_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a643605243804085405165805480))).map Grid.toRows)
private def box36653_6_gram349_run0 : Option (Grid 11) := box36653_6_gram349_run0Rows.map Grid.ofRows
private theorem box36653_6_gram349_run0_eq : (box36653_6_gram343_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a643605243804085405165805480)) = box36653_6_gram349_run0 := by decide +kernel

private def box36653_6_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram349_run0.bind (run row36653Orientation.signs 5 0x40864063605264306520))).map Grid.toRows)
private def box36653_6_gram349_run8 : Option (Grid 11) := box36653_6_gram349_run8Rows.map Grid.ofRows
private theorem box36653_6_gram349_run8_eq : (box36653_6_gram349_run0.bind (run row36653Orientation.signs 5 0x40864063605264306520)) = box36653_6_gram349_run8 := by decide +kernel

private theorem box36653_6_gram349_run : box36653_6_gram343_right.bind (run row36653Orientation.signs 13 0x4086406360526430652065a8a643605243804085405165805480) = box36653_6_gram349_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4086406360526430652065a8a643605243804085405165805480 box36653_6_gram349_run0_eq (box36653_6_gram349_run8_eq)

def box36653_6_gram349 : Tree 11 := .close 13 0x4086406360526430652065a8a643605243804085405165805480
private theorem box36653_6_gram349_checked : box36653_6_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram349_run (by decide +kernel)

def box36653_6_gram343 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram344 box36653_6_gram349
private theorem box36653_6_gram343_checked : box36653_6_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram343_run box36653_6_gram343_left_eq box36653_6_gram343_right_eq box36653_6_gram344_checked box36653_6_gram349_checked

private def box36653_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram342_right.bind (run row36653Orientation.signs 8 0xa3846052405154804380326065206052405154806520532060524051652054104085605265802150))).map Grid.toRows)
private def box36653_6_gram350_run0 : Option (Grid 11) := box36653_6_gram350_run0Rows.map Grid.ofRows
private theorem box36653_6_gram350_run0_eq : (box36653_6_gram342_right.bind (run row36653Orientation.signs 8 0xa3846052405154804380326065206052405154806520532060524051652054104085605265802150)) = box36653_6_gram350_run0 := by decide +kernel

private def box36653_6_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram350_run0.bind (run row36653Orientation.signs 8 0xa38460524051548043803260652060524051548065205320))).map Grid.toRows)
private def box36653_6_gram350_run8 : Option (Grid 11) := box36653_6_gram350_run8Rows.map Grid.ofRows
private theorem box36653_6_gram350_run8_eq : (box36653_6_gram350_run0.bind (run row36653Orientation.signs 8 0xa38460524051548043803260652060524051548065205320)) = box36653_6_gram350_run8 := by decide +kernel

private def box36653_6_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram350_run8.bind (run row36653Orientation.signs 4 0xa384605240515480))).map Grid.toRows)
private def box36653_6_gram350_run16 : Option (Grid 11) := box36653_6_gram350_run16Rows.map Grid.ofRows
private theorem box36653_6_gram350_run16_eq : (box36653_6_gram350_run8.bind (run row36653Orientation.signs 4 0xa384605240515480)) = box36653_6_gram350_run16 := by decide +kernel

private theorem box36653_6_gram350_run : box36653_6_gram342_right.bind (run row36653Orientation.signs 20 0xa3846052405154804380326065206052405154806520532060524051652054104085605265802150) = box36653_6_gram350_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa3846052405154804380326065206052405154806520532060524051652054104085605265802150 box36653_6_gram350_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa38460524051548043803260652060524051548065205320 box36653_6_gram350_run8_eq (box36653_6_gram350_run16_eq))

private def box36653_6_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram350_run16 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram350_left : Option (Grid 11) := box36653_6_gram350_leftRows.map Grid.ofRows
private theorem box36653_6_gram350_left_eq : splitChild? row36653Orientation.signs box36653_6_gram350_run16 0 0 0 8 (120908491555488) false = box36653_6_gram350_left := by decide +kernel

private def box36653_6_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram350_run16 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram350_right : Option (Grid 11) := box36653_6_gram350_rightRows.map Grid.ofRows
private theorem box36653_6_gram350_right_eq : splitChild? row36653Orientation.signs box36653_6_gram350_run16 0 0 0 8 (120908491555488) true = box36653_6_gram350_right := by decide +kernel

private def box36653_6_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram350_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648064306520605265a8a64354804380))).map Grid.toRows)
private def box36653_6_gram351_run0 : Option (Grid 11) := box36653_6_gram351_run0Rows.map Grid.ofRows
private theorem box36653_6_gram351_run0_eq : (box36653_6_gram350_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648064306520605265a8a64354804380)) = box36653_6_gram351_run0 := by decide +kernel

private def box36653_6_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram351_run0.bind (run row36653Orientation.signs 5 0x40866084406360524051))).map Grid.toRows)
private def box36653_6_gram351_run8 : Option (Grid 11) := box36653_6_gram351_run8Rows.map Grid.ofRows
private theorem box36653_6_gram351_run8_eq : (box36653_6_gram351_run0.bind (run row36653Orientation.signs 5 0x40866084406360524051)) = box36653_6_gram351_run8 := by decide +kernel

private theorem box36653_6_gram351_run : box36653_6_gram350_left.bind (run row36653Orientation.signs 13 0x40866084406360524051648064306520605265a8a64354804380) = box36653_6_gram351_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40866084406360524051648064306520605265a8a64354804380 box36653_6_gram351_run0_eq (box36653_6_gram351_run8_eq)

def box36653_6_gram351 : Tree 11 := .close 13 0x40866084406360524051648064306520605265a8a64354804380
private theorem box36653_6_gram351_checked : box36653_6_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram350_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram351_run (by decide +kernel)

private def box36653_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram350_right.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140643065206120541053a840856184a35453626052405165805480438081506520))).map Grid.toRows)
private def box36653_6_gram352_run0 : Option (Grid 11) := box36653_6_gram352_run0Rows.map Grid.ofRows
private theorem box36653_6_gram352_run0_eq : (box36653_6_gram350_right.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140643065206120541053a840856184a35453626052405165805480438081506520)) = box36653_6_gram352_run0 := by decide +kernel

private def box36653_6_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram352_run0.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140643065206120541053a840856184a354))).map Grid.toRows)
private def box36653_6_gram352_run8 : Option (Grid 11) := box36653_6_gram352_run8Rows.map Grid.ofRows
private theorem box36653_6_gram352_run8_eq : (box36653_6_gram352_run0.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140643065206120541053a840856184a354)) = box36653_6_gram352_run8 := by decide +kernel

private def box36653_6_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram352_run8.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140))).map Grid.toRows)
private def box36653_6_gram352_run16 : Option (Grid 11) := box36653_6_gram352_run16Rows.map Grid.ofRows
private theorem box36653_6_gram352_run16_eq : (box36653_6_gram352_run8.bind (run row36653Orientation.signs 8 0x10656084406364536543614360523180536043608140)) = box36653_6_gram352_run16 := by decide +kernel

private def box36653_6_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram352_run16.bind (run row36653Orientation.signs 3 0x106560844063))).map Grid.toRows)
private def box36653_6_gram352_run24 : Option (Grid 11) := box36653_6_gram352_run24Rows.map Grid.ofRows
private theorem box36653_6_gram352_run24_eq : (box36653_6_gram352_run16.bind (run row36653Orientation.signs 3 0x106560844063)) = box36653_6_gram352_run24 := by decide +kernel

private theorem box36653_6_gram352_run : box36653_6_gram350_right.bind (run row36653Orientation.signs 27 0x10656084406364536543614360523180536043608140643065206120541053a840856184a35453626052405165805480438081506520) = box36653_6_gram352_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x10656084406364536543614360523180536043608140643065206120541053a840856184a35453626052405165805480438081506520 box36653_6_gram352_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x10656084406364536543614360523180536043608140643065206120541053a840856184a354 box36653_6_gram352_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x10656084406364536543614360523180536043608140 box36653_6_gram352_run16_eq (box36653_6_gram352_run24_eq)))

def box36653_6_gram352 : Tree 11 := .close 27 0x10656084406364536543614360523180536043608140643065206120541053a840856184a35453626052405165805480438081506520
private theorem box36653_6_gram352_checked : box36653_6_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram350_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram352_run (by decide +kernel)

def box36653_6_gram350 : Tree 11 := .split 20 0xa3846052405154804380326065206052405154806520532060524051652054104085605265802150 0 8 (120908491555488) box36653_6_gram351 box36653_6_gram352
private theorem box36653_6_gram350_checked : box36653_6_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram342_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram350_run box36653_6_gram350_left_eq box36653_6_gram350_right_eq box36653_6_gram351_checked box36653_6_gram352_checked

def box36653_6_gram342 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram343 box36653_6_gram350
private theorem box36653_6_gram342_checked : box36653_6_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram342_run box36653_6_gram342_left_eq box36653_6_gram342_right_eq box36653_6_gram343_checked box36653_6_gram350_checked

def box36653_6_gram340 : Tree 11 := .split 1 0x4380 5 8 (-146347924167766) box36653_6_gram341 box36653_6_gram342
private theorem box36653_6_gram340_checked : box36653_6_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram340_run box36653_6_gram340_left_eq box36653_6_gram340_right_eq box36653_6_gram341_checked box36653_6_gram342_checked

private def box36653_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram339_right.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8a384605240514380652085105410408553628052605240516580548082308130))).map Grid.toRows)
private def box36653_6_gram353_run0 : Option (Grid 11) := box36653_6_gram353_run0Rows.map Grid.ofRows
private theorem box36653_6_gram353_run0_eq : (box36653_6_gram339_right.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8a384605240514380652085105410408553628052605240516580548082308130)) = box36653_6_gram353_run0 := by decide +kernel

private def box36653_6_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram353_run0.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8a3846052405143806520851054104085))).map Grid.toRows)
private def box36653_6_gram353_run8 : Option (Grid 11) := box36653_6_gram353_run8Rows.map Grid.ofRows
private theorem box36653_6_gram353_run8_eq : (box36653_6_gram353_run0.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8a3846052405143806520851054104085)) = box36653_6_gram353_run8 := by decide +kernel

private def box36653_6_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram353_run8.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8))).map Grid.toRows)
private def box36653_6_gram353_run16 : Option (Grid 11) := box36653_6_gram353_run16Rows.map Grid.ofRows
private theorem box36653_6_gram353_run16_eq : (box36653_6_gram353_run8.bind (run row36653Orientation.signs 8 0x504154634063605253604360652053a8)) = box36653_6_gram353_run16 := by decide +kernel

private theorem box36653_6_gram353_run : box36653_6_gram339_right.bind (run row36653Orientation.signs 24 0x504154634063605253604360652053a8a384605240514380652085105410408553628052605240516580548082308130) = box36653_6_gram353_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504154634063605253604360652053a8a384605240514380652085105410408553628052605240516580548082308130 box36653_6_gram353_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x504154634063605253604360652053a8a3846052405143806520851054104085 box36653_6_gram353_run8_eq (box36653_6_gram353_run16_eq))

def box36653_6_gram353 : Tree 11 := .close 24 0x504154634063605253604360652053a8a384605240514380652085105410408553628052605240516580548082308130
private theorem box36653_6_gram353_checked : box36653_6_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram339_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram353_run (by decide +kernel)

def box36653_6_gram339 : Tree 11 := .split 1 0x4051 0 8 (146347924167765) box36653_6_gram340 box36653_6_gram353
private theorem box36653_6_gram339_checked : box36653_6_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram293_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram339_run box36653_6_gram339_left_eq box36653_6_gram339_right_eq box36653_6_gram340_checked box36653_6_gram353_checked

def box36653_6_gram293 : Tree 11 := .split 0 0x0 0 5 (146347924167765) box36653_6_gram294 box36653_6_gram339
theorem box36653_6_gram293_checked : box36653_6_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram292_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram293_run box36653_6_gram293_left_eq box36653_6_gram293_right_eq box36653_6_gram294_checked box36653_6_gram339_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
