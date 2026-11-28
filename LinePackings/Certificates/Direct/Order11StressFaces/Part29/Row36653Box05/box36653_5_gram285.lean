module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_5_gram285_run : box36653_5_gram284_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram284_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram284_left

private def box36653_5_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram284_left 0 0 0 5 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram285_left : Option (Grid 11) := box36653_5_gram285_leftRows.map Grid.ofRows
private theorem box36653_5_gram285_left_eq : splitChild? row36653Orientation.signs box36653_5_gram284_left 0 0 0 5 (145725307807677) false = box36653_5_gram285_left := by decide +kernel

private def box36653_5_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram284_left 0 0 0 5 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram285_right : Option (Grid 11) := box36653_5_gram285_rightRows.map Grid.ofRows
private theorem box36653_5_gram285_right_eq : splitChild? row36653Orientation.signs box36653_5_gram284_left 0 0 0 5 (145725307807677) true = box36653_5_gram285_right := by decide +kernel

private def box36653_5_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram285_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram286_run0 : Option (Grid 11) := box36653_5_gram286_run0Rows.map Grid.ofRows
private theorem box36653_5_gram286_run0_eq : (box36653_5_gram285_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram286_run0 := by decide +kernel

private theorem box36653_5_gram286_run : box36653_5_gram285_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram286_run0 :=
  box36653_5_gram286_run0_eq

private def box36653_5_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram286_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram286_left : Option (Grid 11) := box36653_5_gram286_leftRows.map Grid.ofRows
private theorem box36653_5_gram286_left_eq : splitChild? row36653Orientation.signs box36653_5_gram286_run0 0 0 0 8 (145725307807677) false = box36653_5_gram286_left := by decide +kernel

private def box36653_5_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram286_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram286_right : Option (Grid 11) := box36653_5_gram286_rightRows.map Grid.ofRows
private theorem box36653_5_gram286_right_eq : splitChild? row36653Orientation.signs box36653_5_gram286_run0 0 0 0 8 (145725307807677) true = box36653_5_gram286_right := by decide +kernel

private def box36653_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram286_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram287_run0 : Option (Grid 11) := box36653_5_gram287_run0Rows.map Grid.ofRows
private theorem box36653_5_gram287_run0_eq : (box36653_5_gram286_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram287_run0 := by decide +kernel

private theorem box36653_5_gram287_run : box36653_5_gram286_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram287_run0 :=
  box36653_5_gram287_run0_eq

private def box36653_5_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram287_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram287_left : Option (Grid 11) := box36653_5_gram287_leftRows.map Grid.ofRows
private theorem box36653_5_gram287_left_eq : splitChild? row36653Orientation.signs box36653_5_gram287_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram287_left := by decide +kernel

private def box36653_5_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram287_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram287_right : Option (Grid 11) := box36653_5_gram287_rightRows.map Grid.ofRows
private theorem box36653_5_gram287_right_eq : splitChild? row36653Orientation.signs box36653_5_gram287_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram287_right := by decide +kernel

private def box36653_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram287_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a853a882a581a5))).map Grid.toRows)
private def box36653_5_gram288_run0 : Option (Grid 11) := box36653_5_gram288_run0Rows.map Grid.ofRows
private theorem box36653_5_gram288_run0_eq : (box36653_5_gram287_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a853a882a581a5)) = box36653_5_gram288_run0 := by decide +kernel

private def box36653_5_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram288_run0.bind (run row36653Orientation.signs 2 0xa052a685))).map Grid.toRows)
private def box36653_5_gram288_run8 : Option (Grid 11) := box36653_5_gram288_run8Rows.map Grid.ofRows
private theorem box36653_5_gram288_run8_eq : (box36653_5_gram288_run0.bind (run row36653Orientation.signs 2 0xa052a685)) = box36653_5_gram288_run8 := by decide +kernel

private theorem box36653_5_gram288_run : box36653_5_gram287_left.bind (run row36653Orientation.signs 10 0xa052a685a2856052821065a854a853a882a581a5) = box36653_5_gram288_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa052a685a2856052821065a854a853a882a581a5 box36653_5_gram288_run0_eq (box36653_5_gram288_run8_eq)

private def box36653_5_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram288_run8 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram288_left : Option (Grid 11) := box36653_5_gram288_leftRows.map Grid.ofRows
private theorem box36653_5_gram288_left_eq : splitChild? row36653Orientation.signs box36653_5_gram288_run8 0 0 0 5 (120189499548353) false = box36653_5_gram288_left := by decide +kernel

private def box36653_5_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram288_run8 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram288_right : Option (Grid 11) := box36653_5_gram288_rightRows.map Grid.ofRows
private theorem box36653_5_gram288_right_eq : splitChild? row36653Orientation.signs box36653_5_gram288_run8 0 0 0 5 (120189499548353) true = box36653_5_gram288_right := by decide +kernel

private def box36653_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram288_left.bind (run row36653Orientation.signs 4 0x6152a05242512150))).map Grid.toRows)
private def box36653_5_gram289_run0 : Option (Grid 11) := box36653_5_gram289_run0Rows.map Grid.ofRows
private theorem box36653_5_gram289_run0_eq : (box36653_5_gram288_left.bind (run row36653Orientation.signs 4 0x6152a05242512150)) = box36653_5_gram289_run0 := by decide +kernel

private theorem box36653_5_gram289_run : box36653_5_gram288_left.bind (run row36653Orientation.signs 4 0x6152a05242512150) = box36653_5_gram289_run0 :=
  box36653_5_gram289_run0_eq

private def box36653_5_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram289_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram289_left : Option (Grid 11) := box36653_5_gram289_leftRows.map Grid.ofRows
private theorem box36653_5_gram289_left_eq : splitChild? row36653Orientation.signs box36653_5_gram289_run0 0 0 0 8 (120189499548353) false = box36653_5_gram289_left := by decide +kernel

private def box36653_5_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram289_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram289_right : Option (Grid 11) := box36653_5_gram289_rightRows.map Grid.ofRows
private theorem box36653_5_gram289_right_eq : splitChild? row36653Orientation.signs box36653_5_gram289_run0 0 0 0 8 (120189499548353) true = box36653_5_gram289_right := by decide +kernel

private def box36653_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram289_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150))).map Grid.toRows)
private def box36653_5_gram290_run0 : Option (Grid 11) := box36653_5_gram290_run0Rows.map Grid.ofRows
private theorem box36653_5_gram290_run0_eq : (box36653_5_gram289_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150)) = box36653_5_gram290_run0 := by decide +kernel

private def box36653_5_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram290_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083))).map Grid.toRows)
private def box36653_5_gram290_run8 : Option (Grid 11) := box36653_5_gram290_run8Rows.map Grid.ofRows
private theorem box36653_5_gram290_run8_eq : (box36653_5_gram290_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083)) = box36653_5_gram290_run8 := by decide +kernel

private theorem box36653_5_gram290_run : box36653_5_gram289_left.bind (run row36653Orientation.signs 14 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150) = box36653_5_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150 box36653_5_gram290_run0_eq (box36653_5_gram290_run8_eq)

def box36653_5_gram290 : Tree 11 := .close 14 0xa450541040a5a083a360a083a3424286a28564a08210a08343808150
private theorem box36653_5_gram290_checked : box36653_5_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram290_run (by decide +kernel)

private def box36653_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram289_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643164a043808210a28540856184a083318081508210))).map Grid.toRows)
private def box36653_5_gram291_run0 : Option (Grid 11) := box36653_5_gram291_run0Rows.map Grid.ofRows
private theorem box36653_5_gram291_run0_eq : (box36653_5_gram289_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643164a043808210a28540856184a083318081508210)) = box36653_5_gram291_run0 := by decide +kernel

private def box36653_5_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram291_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643164a04380))).map Grid.toRows)
private def box36653_5_gram291_run8 : Option (Grid 11) := box36653_5_gram291_run8Rows.map Grid.ofRows
private theorem box36653_5_gram291_run8_eq : (box36653_5_gram291_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643164a04380)) = box36653_5_gram291_run8 := by decide +kernel

private def box36653_5_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram291_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410))).map Grid.toRows)
private def box36653_5_gram291_run16 : Option (Grid 11) := box36653_5_gram291_run16Rows.map Grid.ofRows
private theorem box36653_5_gram291_run16_eq : (box36653_5_gram291_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410)) = box36653_5_gram291_run16 := by decide +kernel

private theorem box36653_5_gram291_run : box36653_5_gram289_right.bind (run row36653Orientation.signs 21 0xa054a08354a0a360541040a5a083a3424286a052643164a043808210a28540856184a083318081508210) = box36653_5_gram291_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa054a08354a0a360541040a5a083a3424286a052643164a043808210a28540856184a083318081508210 box36653_5_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa054a08354a0a360541040a5a083a3424286a052643164a04380 box36653_5_gram291_run8_eq (box36653_5_gram291_run16_eq))

def box36653_5_gram291 : Tree 11 := .close 21 0xa054a08354a0a360541040a5a083a3424286a052643164a043808210a28540856184a083318081508210
private theorem box36653_5_gram291_checked : box36653_5_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram291_run (by decide +kernel)

def box36653_5_gram289 : Tree 11 := .split 4 0x6152a05242512150 0 8 (120189499548353) box36653_5_gram290 box36653_5_gram291
private theorem box36653_5_gram289_checked : box36653_5_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram289_run box36653_5_gram289_left_eq box36653_5_gram289_right_eq box36653_5_gram290_checked box36653_5_gram291_checked

private def box36653_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram288_right.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8a360a685438053606520408560524051))).map Grid.toRows)
private def box36653_5_gram292_run0 : Option (Grid 11) := box36653_5_gram292_run0Rows.map Grid.ofRows
private theorem box36653_5_gram292_run0_eq : (box36653_5_gram288_right.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8a360a685438053606520408560524051)) = box36653_5_gram292_run0 := by decide +kernel

private def box36653_5_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram292_run0.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8))).map Grid.toRows)
private def box36653_5_gram292_run8 : Option (Grid 11) := box36653_5_gram292_run8Rows.map Grid.ofRows
private theorem box36653_5_gram292_run8_eq : (box36653_5_gram292_run0.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8)) = box36653_5_gram292_run8 := by decide +kernel

private def box36653_5_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram292_run8.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5))).map Grid.toRows)
private def box36653_5_gram292_run16 : Option (Grid 11) := box36653_5_gram292_run16Rows.map Grid.ofRows
private theorem box36653_5_gram292_run16_eq : (box36653_5_gram292_run8.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5)) = box36653_5_gram292_run16 := by decide +kernel

private def box36653_5_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram292_run16.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463))).map Grid.toRows)
private def box36653_5_gram292_run24 : Option (Grid 11) := box36653_5_gram292_run24Rows.map Grid.ofRows
private theorem box36653_5_gram292_run24_eq : (box36653_5_gram292_run16.bind (run row36653Orientation.signs 8 0x4395937595a475a453a4958498645463)) = box36653_5_gram292_run24 := by decide +kernel

private theorem box36653_5_gram292_run : box36653_5_gram288_right.bind (run row36653Orientation.signs 32 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8a360a685438053606520408560524051) = box36653_5_gram292_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8a360a685438053606520408560524051 box36653_5_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8 box36653_5_gram292_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5 box36653_5_gram292_run16_eq (box36653_5_gram292_run24_eq)))

def box36653_5_gram292 : Tree 11 := .close 32 0x4395937595a475a453a4958498645463645353604360a45065205410408640a5a083605264a0653053a8a354a08353a8a360a685438053606520408560524051
private theorem box36653_5_gram292_checked : box36653_5_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram292_run (by decide +kernel)

def box36653_5_gram288 : Tree 11 := .split 10 0xa052a685a2856052821065a854a853a882a581a5 0 5 (120189499548353) box36653_5_gram289 box36653_5_gram292
private theorem box36653_5_gram288_checked : box36653_5_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram288_run box36653_5_gram288_left_eq box36653_5_gram288_right_eq box36653_5_gram289_checked box36653_5_gram292_checked

private theorem box36653_5_gram293_run : box36653_5_gram287_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram287_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram287_right

private def box36653_5_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram287_right 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram293_left : Option (Grid 11) := box36653_5_gram293_leftRows.map Grid.ofRows
private theorem box36653_5_gram293_left_eq : splitChild? row36653Orientation.signs box36653_5_gram287_right 0 0 0 5 (120189499548353) false = box36653_5_gram293_left := by decide +kernel

private def box36653_5_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram287_right 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram293_right : Option (Grid 11) := box36653_5_gram293_rightRows.map Grid.ofRows
private theorem box36653_5_gram293_right_eq : splitChild? row36653Orientation.signs box36653_5_gram287_right 0 0 0 5 (120189499548353) true = box36653_5_gram293_right := by decide +kernel

private def box36653_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram293_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram294_run0 : Option (Grid 11) := box36653_5_gram294_run0Rows.map Grid.ofRows
private theorem box36653_5_gram294_run0_eq : (box36653_5_gram293_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram294_run0 := by decide +kernel

private theorem box36653_5_gram294_run : box36653_5_gram293_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram294_run0 :=
  box36653_5_gram294_run0_eq

private def box36653_5_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram294_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram294_left : Option (Grid 11) := box36653_5_gram294_leftRows.map Grid.ofRows
private theorem box36653_5_gram294_left_eq : splitChild? row36653Orientation.signs box36653_5_gram294_run0 0 0 0 8 (120189499548353) false = box36653_5_gram294_left := by decide +kernel

private def box36653_5_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram294_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram294_right : Option (Grid 11) := box36653_5_gram294_rightRows.map Grid.ofRows
private theorem box36653_5_gram294_right_eq : splitChild? row36653Orientation.signs box36653_5_gram294_run0 0 0 0 8 (120189499548353) true = box36653_5_gram294_right := by decide +kernel

private def box36653_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram294_left.bind (run row36653Orientation.signs 5 0x53108210a08331808150))).map Grid.toRows)
private def box36653_5_gram295_run0 : Option (Grid 11) := box36653_5_gram295_run0Rows.map Grid.ofRows
private theorem box36653_5_gram295_run0_eq : (box36653_5_gram294_left.bind (run row36653Orientation.signs 5 0x53108210a08331808150)) = box36653_5_gram295_run0 := by decide +kernel

private theorem box36653_5_gram295_run : box36653_5_gram294_left.bind (run row36653Orientation.signs 5 0x53108210a08331808150) = box36653_5_gram295_run0 :=
  box36653_5_gram295_run0_eq

private def box36653_5_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram295_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram295_left : Option (Grid 11) := box36653_5_gram295_leftRows.map Grid.ofRows
private theorem box36653_5_gram295_left_eq : splitChild? row36653Orientation.signs box36653_5_gram295_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram295_left := by decide +kernel

private def box36653_5_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram295_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram295_right : Option (Grid 11) := box36653_5_gram295_rightRows.map Grid.ofRows
private theorem box36653_5_gram295_right_eq : splitChild? row36653Orientation.signs box36653_5_gram295_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram295_right := by decide +kernel

private def box36653_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram295_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a083a321a120a085a052a285821031808150))).map Grid.toRows)
private def box36653_5_gram296_run0 : Option (Grid 11) := box36653_5_gram296_run0Rows.map Grid.ofRows
private theorem box36653_5_gram296_run0_eq : (box36653_5_gram295_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a083a321a120a085a052a285821031808150)) = box36653_5_gram296_run0 := by decide +kernel

private def box36653_5_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram296_run0.bind (run row36653Orientation.signs 4 0xa85050a880a5a083))).map Grid.toRows)
private def box36653_5_gram296_run8 : Option (Grid 11) := box36653_5_gram296_run8Rows.map Grid.ofRows
private theorem box36653_5_gram296_run8_eq : (box36653_5_gram296_run0.bind (run row36653Orientation.signs 4 0xa85050a880a5a083)) = box36653_5_gram296_run8 := by decide +kernel

private theorem box36653_5_gram296_run : box36653_5_gram295_left.bind (run row36653Orientation.signs 12 0xa85050a880a5a083a321a120a085a052a285821031808150) = box36653_5_gram296_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa85050a880a5a083a321a120a085a052a285821031808150 box36653_5_gram296_run0_eq (box36653_5_gram296_run8_eq)

def box36653_5_gram296 : Tree 11 := .close 12 0xa85050a880a5a083a321a120a085a052a285821031808150
private theorem box36653_5_gram296_checked : box36653_5_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram295_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram296_run (by decide +kernel)

private def box36653_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram295_right.bind (run row36653Orientation.signs 3 0xa05253a8a285))).map Grid.toRows)
private def box36653_5_gram297_run0 : Option (Grid 11) := box36653_5_gram297_run0Rows.map Grid.ofRows
private theorem box36653_5_gram297_run0_eq : (box36653_5_gram295_right.bind (run row36653Orientation.signs 3 0xa05253a8a285)) = box36653_5_gram297_run0 := by decide +kernel

private theorem box36653_5_gram297_run : box36653_5_gram295_right.bind (run row36653Orientation.signs 3 0xa05253a8a285) = box36653_5_gram297_run0 :=
  box36653_5_gram297_run0_eq

private def box36653_5_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram297_run0 0 0 5 8 (-107421595418692) false).map Grid.toRows)
private def box36653_5_gram297_left : Option (Grid 11) := box36653_5_gram297_leftRows.map Grid.ofRows
private theorem box36653_5_gram297_left_eq : splitChild? row36653Orientation.signs box36653_5_gram297_run0 0 0 5 8 (-107421595418692) false = box36653_5_gram297_left := by decide +kernel

private def box36653_5_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram297_run0 0 0 5 8 (-107421595418692) true).map Grid.toRows)
private def box36653_5_gram297_right : Option (Grid 11) := box36653_5_gram297_rightRows.map Grid.ofRows
private theorem box36653_5_gram297_right_eq : splitChild? row36653Orientation.signs box36653_5_gram297_run0 0 0 5 8 (-107421595418692) true = box36653_5_gram297_right := by decide +kernel

private def box36653_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram297_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a1803180815050a8a285a085))).map Grid.toRows)
private def box36653_5_gram298_run0 : Option (Grid 11) := box36653_5_gram298_run0Rows.map Grid.ofRows
private theorem box36653_5_gram298_run0_eq : (box36653_5_gram297_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a1803180815050a8a285a085)) = box36653_5_gram298_run0 := by decide +kernel

private def box36653_5_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram298_run0.bind (run row36653Orientation.signs 1 0xa321))).map Grid.toRows)
private def box36653_5_gram298_run8 : Option (Grid 11) := box36653_5_gram298_run8Rows.map Grid.ofRows
private theorem box36653_5_gram298_run8_eq : (box36653_5_gram298_run0.bind (run row36653Orientation.signs 1 0xa321)) = box36653_5_gram298_run8 := by decide +kernel

private theorem box36653_5_gram298_run : box36653_5_gram297_left.bind (run row36653Orientation.signs 9 0xa32132a0a380a1803180815050a8a285a085) = box36653_5_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa32132a0a380a1803180815050a8a285a085 box36653_5_gram298_run0_eq (box36653_5_gram298_run8_eq)

def box36653_5_gram298 : Tree 11 := .close 9 0xa32132a0a380a1803180815050a8a285a085
private theorem box36653_5_gram298_checked : box36653_5_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram298_run (by decide +kernel)

private def box36653_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram297_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_5_gram299_run0 : Option (Grid 11) := box36653_5_gram299_run0Rows.map Grid.ofRows
private theorem box36653_5_gram299_run0_eq : (box36653_5_gram297_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_5_gram299_run0 := by decide +kernel

private theorem box36653_5_gram299_run : box36653_5_gram297_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_5_gram299_run0 :=
  box36653_5_gram299_run0_eq

def box36653_5_gram299 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_5_gram299_checked : box36653_5_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram299_run (by decide +kernel)

def box36653_5_gram297 : Tree 11 := .split 3 0xa05253a8a285 5 8 (-107421595418692) box36653_5_gram298 box36653_5_gram299
private theorem box36653_5_gram297_checked : box36653_5_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram295_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram297_run box36653_5_gram297_left_eq box36653_5_gram297_right_eq box36653_5_gram298_checked box36653_5_gram299_checked

def box36653_5_gram295 : Tree 11 := .split 5 0x53108210a08331808150 5 8 (-120189499548354) box36653_5_gram296 box36653_5_gram297
private theorem box36653_5_gram295_checked : box36653_5_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram294_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram295_run box36653_5_gram295_left_eq box36653_5_gram295_right_eq box36653_5_gram296_checked box36653_5_gram297_checked

private def box36653_5_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram294_right.bind (run row36653Orientation.signs 4 0x6483438042104083))).map Grid.toRows)
private def box36653_5_gram300_run0 : Option (Grid 11) := box36653_5_gram300_run0Rows.map Grid.ofRows
private theorem box36653_5_gram300_run0_eq : (box36653_5_gram294_right.bind (run row36653Orientation.signs 4 0x6483438042104083)) = box36653_5_gram300_run0 := by decide +kernel

private theorem box36653_5_gram300_run : box36653_5_gram294_right.bind (run row36653Orientation.signs 4 0x6483438042104083) = box36653_5_gram300_run0 :=
  box36653_5_gram300_run0_eq

private def box36653_5_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram300_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram300_left : Option (Grid 11) := box36653_5_gram300_leftRows.map Grid.ofRows
private theorem box36653_5_gram300_left_eq : splitChild? row36653Orientation.signs box36653_5_gram300_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram300_left := by decide +kernel

private def box36653_5_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram300_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram300_right : Option (Grid 11) := box36653_5_gram300_rightRows.map Grid.ofRows
private theorem box36653_5_gram300_right_eq : splitChild? row36653Orientation.signs box36653_5_gram300_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram300_right := by decide +kernel

private def box36653_5_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram300_left.bind (run row36653Orientation.signs 6 0xa052531054a8a28531808150))).map Grid.toRows)
private def box36653_5_gram301_run0 : Option (Grid 11) := box36653_5_gram301_run0Rows.map Grid.ofRows
private theorem box36653_5_gram301_run0_eq : (box36653_5_gram300_left.bind (run row36653Orientation.signs 6 0xa052531054a8a28531808150)) = box36653_5_gram301_run0 := by decide +kernel

private theorem box36653_5_gram301_run : box36653_5_gram300_left.bind (run row36653Orientation.signs 6 0xa052531054a8a28531808150) = box36653_5_gram301_run0 :=
  box36653_5_gram301_run0_eq

private def box36653_5_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram301_run0 0 0 0 8 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram301_left : Option (Grid 11) := box36653_5_gram301_leftRows.map Grid.ofRows
private theorem box36653_5_gram301_left_eq : splitChild? row36653Orientation.signs box36653_5_gram301_run0 0 0 0 8 (132957403678015) false = box36653_5_gram301_left := by decide +kernel

private def box36653_5_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram301_run0 0 0 0 8 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram301_right : Option (Grid 11) := box36653_5_gram301_rightRows.map Grid.ofRows
private theorem box36653_5_gram301_right_eq : splitChild? row36653Orientation.signs box36653_5_gram301_run0 0 0 0 8 (132957403678015) true = box36653_5_gram301_right := by decide +kernel

private def box36653_5_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram301_left.bind (run row36653Orientation.signs 8 0xa085a054a083a342543153a84286a285a38443803180825081508210))).map Grid.toRows)
private def box36653_5_gram302_run0 : Option (Grid 11) := box36653_5_gram302_run0Rows.map Grid.ofRows
private theorem box36653_5_gram302_run0_eq : (box36653_5_gram301_left.bind (run row36653Orientation.signs 8 0xa085a054a083a342543153a84286a285a38443803180825081508210)) = box36653_5_gram302_run0 := by decide +kernel

private def box36653_5_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram302_run0.bind (run row36653Orientation.signs 6 0xa085a054a083a342543153a8))).map Grid.toRows)
private def box36653_5_gram302_run8 : Option (Grid 11) := box36653_5_gram302_run8Rows.map Grid.ofRows
private theorem box36653_5_gram302_run8_eq : (box36653_5_gram302_run0.bind (run row36653Orientation.signs 6 0xa085a054a083a342543153a8)) = box36653_5_gram302_run8 := by decide +kernel

private theorem box36653_5_gram302_run : box36653_5_gram301_left.bind (run row36653Orientation.signs 14 0xa085a054a083a342543153a84286a285a38443803180825081508210) = box36653_5_gram302_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a054a083a342543153a84286a285a38443803180825081508210 box36653_5_gram302_run0_eq (box36653_5_gram302_run8_eq)

def box36653_5_gram302 : Tree 11 := .close 14 0xa085a054a083a342543153a84286a285a38443803180825081508210
private theorem box36653_5_gram302_checked : box36653_5_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram301_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram302_run (by decide +kernel)

private def box36653_5_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram301_right.bind (run row36653Orientation.signs 8 0x50a880a5a08550a4a054a083a3425431438053a84286a285a3846483408343803180825081508210))).map Grid.toRows)
private def box36653_5_gram303_run0 : Option (Grid 11) := box36653_5_gram303_run0Rows.map Grid.ofRows
private theorem box36653_5_gram303_run0_eq : (box36653_5_gram301_right.bind (run row36653Orientation.signs 8 0x50a880a5a08550a4a054a083a3425431438053a84286a285a3846483408343803180825081508210)) = box36653_5_gram303_run0 := by decide +kernel

private def box36653_5_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram303_run0.bind (run row36653Orientation.signs 8 0x50a880a5a08550a4a054a083a3425431438053a84286a285))).map Grid.toRows)
private def box36653_5_gram303_run8 : Option (Grid 11) := box36653_5_gram303_run8Rows.map Grid.ofRows
private theorem box36653_5_gram303_run8_eq : (box36653_5_gram303_run0.bind (run row36653Orientation.signs 8 0x50a880a5a08550a4a054a083a3425431438053a84286a285)) = box36653_5_gram303_run8 := by decide +kernel

private def box36653_5_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram303_run8.bind (run row36653Orientation.signs 4 0x50a880a5a08550a4))).map Grid.toRows)
private def box36653_5_gram303_run16 : Option (Grid 11) := box36653_5_gram303_run16Rows.map Grid.ofRows
private theorem box36653_5_gram303_run16_eq : (box36653_5_gram303_run8.bind (run row36653Orientation.signs 4 0x50a880a5a08550a4)) = box36653_5_gram303_run16 := by decide +kernel

private theorem box36653_5_gram303_run : box36653_5_gram301_right.bind (run row36653Orientation.signs 20 0x50a880a5a08550a4a054a083a3425431438053a84286a285a3846483408343803180825081508210) = box36653_5_gram303_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50a880a5a08550a4a054a083a3425431438053a84286a285a3846483408343803180825081508210 box36653_5_gram303_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x50a880a5a08550a4a054a083a3425431438053a84286a285 box36653_5_gram303_run8_eq (box36653_5_gram303_run16_eq))

def box36653_5_gram303 : Tree 11 := .close 20 0x50a880a5a08550a4a054a083a3425431438053a84286a285a3846483408343803180825081508210
private theorem box36653_5_gram303_checked : box36653_5_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram301_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram303_run (by decide +kernel)

def box36653_5_gram301 : Tree 11 := .split 6 0xa052531054a8a28531808150 0 8 (132957403678015) box36653_5_gram302 box36653_5_gram303
private theorem box36653_5_gram301_checked : box36653_5_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram300_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram301_run box36653_5_gram301_left_eq box36653_5_gram301_right_eq box36653_5_gram302_checked box36653_5_gram303_checked

private def box36653_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram300_right.bind (run row36653Orientation.signs 8 0x53a8a052a3424286a2855310821031808150))).map Grid.toRows)
private def box36653_5_gram304_run0 : Option (Grid 11) := box36653_5_gram304_run0Rows.map Grid.ofRows
private theorem box36653_5_gram304_run0_eq : (box36653_5_gram300_right.bind (run row36653Orientation.signs 8 0x53a8a052a3424286a2855310821031808150)) = box36653_5_gram304_run0 := by decide +kernel

private def box36653_5_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram304_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram304_run8 : Option (Grid 11) := box36653_5_gram304_run8Rows.map Grid.ofRows
private theorem box36653_5_gram304_run8_eq : (box36653_5_gram304_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram304_run8 := by decide +kernel

private theorem box36653_5_gram304_run : box36653_5_gram300_right.bind (run row36653Orientation.signs 9 0x53a8a052a3424286a2855310821031808150) = box36653_5_gram304_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a052a3424286a2855310821031808150 box36653_5_gram304_run0_eq (box36653_5_gram304_run8_eq)

private def box36653_5_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram304_run8 0 0 0 8 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram304_left : Option (Grid 11) := box36653_5_gram304_leftRows.map Grid.ofRows
private theorem box36653_5_gram304_left_eq : splitChild? row36653Orientation.signs box36653_5_gram304_run8 0 0 0 8 (132957403678015) false = box36653_5_gram304_left := by decide +kernel

private def box36653_5_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram304_run8 0 0 0 8 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram304_right : Option (Grid 11) := box36653_5_gram304_rightRows.map Grid.ofRows
private theorem box36653_5_gram304_right_eq : splitChild? row36653Orientation.signs box36653_5_gram304_run8 0 0 0 8 (132957403678015) true = box36653_5_gram304_right := by decide +kernel

private def box36653_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram304_left.bind (run row36653Orientation.signs 6 0xa085a0835083a34253804380))).map Grid.toRows)
private def box36653_5_gram305_run0 : Option (Grid 11) := box36653_5_gram305_run0Rows.map Grid.ofRows
private theorem box36653_5_gram305_run0_eq : (box36653_5_gram304_left.bind (run row36653Orientation.signs 6 0xa085a0835083a34253804380)) = box36653_5_gram305_run0 := by decide +kernel

private theorem box36653_5_gram305_run : box36653_5_gram304_left.bind (run row36653Orientation.signs 6 0xa085a0835083a34253804380) = box36653_5_gram305_run0 :=
  box36653_5_gram305_run0_eq

def box36653_5_gram305 : Tree 11 := .close 6 0xa085a0835083a34253804380
private theorem box36653_5_gram305_checked : box36653_5_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram304_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram305_run (by decide +kernel)

private def box36653_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram304_right.bind (run row36653Orientation.signs 8 0x30a8a385a085a0835083a34253804380))).map Grid.toRows)
private def box36653_5_gram306_run0 : Option (Grid 11) := box36653_5_gram306_run0Rows.map Grid.ofRows
private theorem box36653_5_gram306_run0_eq : (box36653_5_gram304_right.bind (run row36653Orientation.signs 8 0x30a8a385a085a0835083a34253804380)) = box36653_5_gram306_run0 := by decide +kernel

private theorem box36653_5_gram306_run : box36653_5_gram304_right.bind (run row36653Orientation.signs 8 0x30a8a385a085a0835083a34253804380) = box36653_5_gram306_run0 :=
  box36653_5_gram306_run0_eq

def box36653_5_gram306 : Tree 11 := .close 8 0x30a8a385a085a0835083a34253804380
private theorem box36653_5_gram306_checked : box36653_5_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram304_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram306_run (by decide +kernel)

def box36653_5_gram304 : Tree 11 := .split 9 0x53a8a052a3424286a2855310821031808150 0 8 (132957403678015) box36653_5_gram305 box36653_5_gram306
private theorem box36653_5_gram304_checked : box36653_5_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram300_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram304_run box36653_5_gram304_left_eq box36653_5_gram304_right_eq box36653_5_gram305_checked box36653_5_gram306_checked

def box36653_5_gram300 : Tree 11 := .split 4 0x6483438042104083 5 8 (-120189499548354) box36653_5_gram301 box36653_5_gram304
private theorem box36653_5_gram300_checked : box36653_5_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram294_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram300_run box36653_5_gram300_left_eq box36653_5_gram300_right_eq box36653_5_gram301_checked box36653_5_gram304_checked

def box36653_5_gram294 : Tree 11 := .split 1 0x2150 0 8 (120189499548353) box36653_5_gram295 box36653_5_gram300
private theorem box36653_5_gram294_checked : box36653_5_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram293_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram294_run box36653_5_gram294_left_eq box36653_5_gram294_right_eq box36653_5_gram295_checked box36653_5_gram300_checked

private def box36653_5_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram293_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_5_gram307_run0 : Option (Grid 11) := box36653_5_gram307_run0Rows.map Grid.ofRows
private theorem box36653_5_gram307_run0_eq : (box36653_5_gram293_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_5_gram307_run0 := by decide +kernel

private theorem box36653_5_gram307_run : box36653_5_gram293_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_5_gram307_run0 :=
  box36653_5_gram307_run0_eq

private def box36653_5_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram307_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram307_left : Option (Grid 11) := box36653_5_gram307_leftRows.map Grid.ofRows
private theorem box36653_5_gram307_left_eq : splitChild? row36653Orientation.signs box36653_5_gram307_run0 0 0 0 8 (120189499548353) false = box36653_5_gram307_left := by decide +kernel

private def box36653_5_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram307_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram307_right : Option (Grid 11) := box36653_5_gram307_rightRows.map Grid.ofRows
private theorem box36653_5_gram307_right_eq : splitChild? row36653Orientation.signs box36653_5_gram307_run0 0 0 0 8 (120189499548353) true = box36653_5_gram307_right := by decide +kernel

private def box36653_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram307_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_5_gram308_run0 : Option (Grid 11) := box36653_5_gram308_run0Rows.map Grid.ofRows
private theorem box36653_5_gram308_run0_eq : (box36653_5_gram307_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_5_gram308_run0 := by decide +kernel

private theorem box36653_5_gram308_run : box36653_5_gram307_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_5_gram308_run0 :=
  box36653_5_gram308_run0_eq

private def box36653_5_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram308_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram308_left : Option (Grid 11) := box36653_5_gram308_leftRows.map Grid.ofRows
private theorem box36653_5_gram308_left_eq : splitChild? row36653Orientation.signs box36653_5_gram308_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram308_left := by decide +kernel

private def box36653_5_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram308_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram308_right : Option (Grid 11) := box36653_5_gram308_rightRows.map Grid.ofRows
private theorem box36653_5_gram308_right_eq : splitChild? row36653Orientation.signs box36653_5_gram308_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram308_right := by decide +kernel

private def box36653_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram308_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a8425154808150))).map Grid.toRows)
private def box36653_5_gram309_run0 : Option (Grid 11) := box36653_5_gram309_run0Rows.map Grid.ofRows
private theorem box36653_5_gram309_run0_eq : (box36653_5_gram308_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a8425154808150)) = box36653_5_gram309_run0 := by decide +kernel

private def box36653_5_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram309_run0.bind (run row36653Orientation.signs 3 0x64a0a052a685))).map Grid.toRows)
private def box36653_5_gram309_run8 : Option (Grid 11) := box36653_5_gram309_run8Rows.map Grid.ofRows
private theorem box36653_5_gram309_run8_eq : (box36653_5_gram309_run0.bind (run row36653Orientation.signs 3 0x64a0a052a685)) = box36653_5_gram309_run8 := by decide +kernel

private theorem box36653_5_gram309_run : box36653_5_gram308_left.bind (run row36653Orientation.signs 11 0x64a0a052a685a28561526052821065a8425154808150) = box36653_5_gram309_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a0a052a685a28561526052821065a8425154808150 box36653_5_gram309_run0_eq (box36653_5_gram309_run8_eq)

private def box36653_5_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram309_run8 0 0 0 5 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram309_left : Option (Grid 11) := box36653_5_gram309_leftRows.map Grid.ofRows
private theorem box36653_5_gram309_left_eq : splitChild? row36653Orientation.signs box36653_5_gram309_run8 0 0 0 5 (132957403678015) false = box36653_5_gram309_left := by decide +kernel

private def box36653_5_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram309_run8 0 0 0 5 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram309_right : Option (Grid 11) := box36653_5_gram309_rightRows.map Grid.ofRows
private theorem box36653_5_gram309_right_eq : splitChild? row36653Orientation.signs box36653_5_gram309_run8 0 0 0 5 (132957403678015) true = box36653_5_gram309_right := by decide +kernel

private def box36653_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram309_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150))).map Grid.toRows)
private def box36653_5_gram310_run0 : Option (Grid 11) := box36653_5_gram310_run0Rows.map Grid.ofRows
private theorem box36653_5_gram310_run0_eq : (box36653_5_gram309_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150)) = box36653_5_gram310_run0 := by decide +kernel

private def box36653_5_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram310_run0.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a3424286a285))).map Grid.toRows)
private def box36653_5_gram310_run8 : Option (Grid 11) := box36653_5_gram310_run8Rows.map Grid.ofRows
private theorem box36653_5_gram310_run8_eq : (box36653_5_gram310_run0.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a3424286a285)) = box36653_5_gram310_run8 := by decide +kernel

private theorem box36653_5_gram310_run : box36653_5_gram309_left.bind (run row36653Orientation.signs 15 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150) = box36653_5_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150 box36653_5_gram310_run0_eq (box36653_5_gram310_run8_eq)

def box36653_5_gram310 : Tree 11 := .close 15 0x50a880a5a085a083a3424286a285a054a052423154803180825081502150
private theorem box36653_5_gram310_checked : box36653_5_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram309_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram310_run (by decide +kernel)

private def box36653_5_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram309_right.bind (run row36653Orientation.signs 8 0x6530652053a860a4a054a08360525480a3606510a6856184a05460524051548081506520))).map Grid.toRows)
private def box36653_5_gram311_run0 : Option (Grid 11) := box36653_5_gram311_run0Rows.map Grid.ofRows
private theorem box36653_5_gram311_run0_eq : (box36653_5_gram309_right.bind (run row36653Orientation.signs 8 0x6530652053a860a4a054a08360525480a3606510a6856184a05460524051548081506520)) = box36653_5_gram311_run0 := by decide +kernel

private def box36653_5_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram311_run0.bind (run row36653Orientation.signs 8 0x6530652053a860a4a054a08360525480a3606510))).map Grid.toRows)
private def box36653_5_gram311_run8 : Option (Grid 11) := box36653_5_gram311_run8Rows.map Grid.ofRows
private theorem box36653_5_gram311_run8_eq : (box36653_5_gram311_run0.bind (run row36653Orientation.signs 8 0x6530652053a860a4a054a08360525480a3606510)) = box36653_5_gram311_run8 := by decide +kernel

private def box36653_5_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram311_run8.bind (run row36653Orientation.signs 2 0x65306520))).map Grid.toRows)
private def box36653_5_gram311_run16 : Option (Grid 11) := box36653_5_gram311_run16Rows.map Grid.ofRows
private theorem box36653_5_gram311_run16_eq : (box36653_5_gram311_run8.bind (run row36653Orientation.signs 2 0x65306520)) = box36653_5_gram311_run16 := by decide +kernel

private theorem box36653_5_gram311_run : box36653_5_gram309_right.bind (run row36653Orientation.signs 18 0x6530652053a860a4a054a08360525480a3606510a6856184a05460524051548081506520) = box36653_5_gram311_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6530652053a860a4a054a08360525480a3606510a6856184a05460524051548081506520 box36653_5_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6530652053a860a4a054a08360525480a3606510 box36653_5_gram311_run8_eq (box36653_5_gram311_run16_eq))

def box36653_5_gram311 : Tree 11 := .close 18 0x6530652053a860a4a054a08360525480a3606510a6856184a05460524051548081506520
private theorem box36653_5_gram311_checked : box36653_5_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram309_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram311_run (by decide +kernel)

def box36653_5_gram309 : Tree 11 := .split 11 0x64a0a052a685a28561526052821065a8425154808150 0 5 (132957403678015) box36653_5_gram310 box36653_5_gram311
private theorem box36653_5_gram309_checked : box36653_5_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram309_run box36653_5_gram309_left_eq box36653_5_gram309_right_eq box36653_5_gram310_checked box36653_5_gram311_checked

private theorem box36653_5_gram312_run : box36653_5_gram308_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram308_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram308_right

private def box36653_5_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram308_right 0 0 0 5 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram312_left : Option (Grid 11) := box36653_5_gram312_leftRows.map Grid.ofRows
private theorem box36653_5_gram312_left_eq : splitChild? row36653Orientation.signs box36653_5_gram308_right 0 0 0 5 (132957403678015) false = box36653_5_gram312_left := by decide +kernel

private def box36653_5_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram308_right 0 0 0 5 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram312_right : Option (Grid 11) := box36653_5_gram312_rightRows.map Grid.ofRows
private theorem box36653_5_gram312_right_eq : splitChild? row36653Orientation.signs box36653_5_gram308_right 0 0 0 5 (132957403678015) true = box36653_5_gram312_right := by decide +kernel

private def box36653_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram312_left.bind (run row36653Orientation.signs 8 0x8350853053a8a36453804380531064a8a68565824081318082508150))).map Grid.toRows)
private def box36653_5_gram313_run0 : Option (Grid 11) := box36653_5_gram313_run0Rows.map Grid.ofRows
private theorem box36653_5_gram313_run0_eq : (box36653_5_gram312_left.bind (run row36653Orientation.signs 8 0x8350853053a8a36453804380531064a8a68565824081318082508150)) = box36653_5_gram313_run0 := by decide +kernel

private def box36653_5_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram313_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a36453804380))).map Grid.toRows)
private def box36653_5_gram313_run8 : Option (Grid 11) := box36653_5_gram313_run8Rows.map Grid.ofRows
private theorem box36653_5_gram313_run8_eq : (box36653_5_gram313_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a36453804380)) = box36653_5_gram313_run8 := by decide +kernel

private theorem box36653_5_gram313_run : box36653_5_gram312_left.bind (run row36653Orientation.signs 14 0x8350853053a8a36453804380531064a8a68565824081318082508150) = box36653_5_gram313_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a36453804380531064a8a68565824081318082508150 box36653_5_gram313_run0_eq (box36653_5_gram313_run8_eq)

def box36653_5_gram313 : Tree 11 := .close 14 0x8350853053a8a36453804380531064a8a68565824081318082508150
private theorem box36653_5_gram313_checked : box36653_5_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram313_run (by decide +kernel)

private def box36653_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram312_right.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a6436032438082104210321040513180825081502150))).map Grid.toRows)
private def box36653_5_gram314_run0 : Option (Grid 11) := box36653_5_gram314_run0Rows.map Grid.ofRows
private theorem box36653_5_gram314_run0_eq : (box36653_5_gram312_right.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a6436032438082104210321040513180825081502150)) = box36653_5_gram314_run0 := by decide +kernel

private def box36653_5_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram314_run0.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a64360324380))).map Grid.toRows)
private def box36653_5_gram314_run8 : Option (Grid 11) := box36653_5_gram314_run8Rows.map Grid.ofRows
private theorem box36653_5_gram314_run8_eq : (box36653_5_gram314_run0.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a64360324380)) = box36653_5_gram314_run8 := by decide +kernel

private def box36653_5_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram314_run8.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231))).map Grid.toRows)
private def box36653_5_gram314_run16 : Option (Grid 11) := box36653_5_gram314_run16Rows.map Grid.ofRows
private theorem box36653_5_gram314_run16_eq : (box36653_5_gram314_run8.bind (run row36653Orientation.signs 8 0x4120421042864086406340a2605264316120651042866184a052605264314231)) = box36653_5_gram314_run16 := by decide +kernel

private def box36653_5_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram314_run16.bind (run row36653Orientation.signs 8 0x4120421042864086406340a260526431))).map Grid.toRows)
private def box36653_5_gram314_run24 : Option (Grid 11) := box36653_5_gram314_run24Rows.map Grid.ofRows
private theorem box36653_5_gram314_run24_eq : (box36653_5_gram314_run16.bind (run row36653Orientation.signs 8 0x4120421042864086406340a260526431)) = box36653_5_gram314_run24 := by decide +kernel

private theorem box36653_5_gram314_run : box36653_5_gram312_right.bind (run row36653Orientation.signs 32 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a6436032438082104210321040513180825081502150) = box36653_5_gram314_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a6436032438082104210321040513180825081502150 box36653_5_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a64360324380 box36653_5_gram314_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x4120421042864086406340a2605264316120651042866184a052605264314231 box36653_5_gram314_run16_eq (box36653_5_gram314_run24_eq)))

def box36653_5_gram314 : Tree 11 := .close 32 0x4120421042864086406340a2605264316120651042866184a052605264314231612065a8a28561846483a6436032438082104210321040513180825081502150
private theorem box36653_5_gram314_checked : box36653_5_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram314_run (by decide +kernel)

def box36653_5_gram312 : Tree 11 := .split 0 0x0 0 5 (132957403678015) box36653_5_gram313 box36653_5_gram314
private theorem box36653_5_gram312_checked : box36653_5_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram312_run box36653_5_gram312_left_eq box36653_5_gram312_right_eq box36653_5_gram313_checked box36653_5_gram314_checked

def box36653_5_gram308 : Tree 11 := .split 3 0xa083a3844380 5 8 (-120189499548354) box36653_5_gram309 box36653_5_gram312
private theorem box36653_5_gram308_checked : box36653_5_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram308_run box36653_5_gram308_left_eq box36653_5_gram308_right_eq box36653_5_gram309_checked box36653_5_gram312_checked

private def box36653_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram307_right.bind (run row36653Orientation.signs 8 0x40866052653053a8a354536064306520541040636052532065a853a8a384a64343804083))).map Grid.toRows)
private def box36653_5_gram315_run0 : Option (Grid 11) := box36653_5_gram315_run0Rows.map Grid.ofRows
private theorem box36653_5_gram315_run0_eq : (box36653_5_gram307_right.bind (run row36653Orientation.signs 8 0x40866052653053a8a354536064306520541040636052532065a853a8a384a64343804083)) = box36653_5_gram315_run0 := by decide +kernel

private def box36653_5_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram315_run0.bind (run row36653Orientation.signs 8 0x40866052653053a8a35453606430652054104063))).map Grid.toRows)
private def box36653_5_gram315_run8 : Option (Grid 11) := box36653_5_gram315_run8Rows.map Grid.ofRows
private theorem box36653_5_gram315_run8_eq : (box36653_5_gram315_run0.bind (run row36653Orientation.signs 8 0x40866052653053a8a35453606430652054104063)) = box36653_5_gram315_run8 := by decide +kernel

private def box36653_5_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram315_run8.bind (run row36653Orientation.signs 2 0x40866052))).map Grid.toRows)
private def box36653_5_gram315_run16 : Option (Grid 11) := box36653_5_gram315_run16Rows.map Grid.ofRows
private theorem box36653_5_gram315_run16_eq : (box36653_5_gram315_run8.bind (run row36653Orientation.signs 2 0x40866052)) = box36653_5_gram315_run16 := by decide +kernel

private theorem box36653_5_gram315_run : box36653_5_gram307_right.bind (run row36653Orientation.signs 18 0x40866052653053a8a354536064306520541040636052532065a853a8a384a64343804083) = box36653_5_gram315_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x40866052653053a8a354536064306520541040636052532065a853a8a384a64343804083 box36653_5_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x40866052653053a8a35453606430652054104063 box36653_5_gram315_run8_eq (box36653_5_gram315_run16_eq))

def box36653_5_gram315 : Tree 11 := .close 18 0x40866052653053a8a354536064306520541040636052532065a853a8a384a64343804083
private theorem box36653_5_gram315_checked : box36653_5_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram315_run (by decide +kernel)

def box36653_5_gram307 : Tree 11 := .split 1 0x4051 0 8 (120189499548353) box36653_5_gram308 box36653_5_gram315
private theorem box36653_5_gram307_checked : box36653_5_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram293_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram307_run box36653_5_gram307_left_eq box36653_5_gram307_right_eq box36653_5_gram308_checked box36653_5_gram315_checked

def box36653_5_gram293 : Tree 11 := .split 0 0x0 0 5 (120189499548353) box36653_5_gram294 box36653_5_gram307
private theorem box36653_5_gram293_checked : box36653_5_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram293_run box36653_5_gram293_left_eq box36653_5_gram293_right_eq box36653_5_gram294_checked box36653_5_gram307_checked

def box36653_5_gram287 : Tree 11 := .split 1 0xa083 5 8 (-145725307807677) box36653_5_gram288 box36653_5_gram293
private theorem box36653_5_gram287_checked : box36653_5_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram286_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram287_run box36653_5_gram287_left_eq box36653_5_gram287_right_eq box36653_5_gram288_checked box36653_5_gram293_checked

private def box36653_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram286_right.bind (run row36653Orientation.signs 2 0x40838130))).map Grid.toRows)
private def box36653_5_gram316_run0 : Option (Grid 11) := box36653_5_gram316_run0Rows.map Grid.ofRows
private theorem box36653_5_gram316_run0_eq : (box36653_5_gram286_right.bind (run row36653Orientation.signs 2 0x40838130)) = box36653_5_gram316_run0 := by decide +kernel

private theorem box36653_5_gram316_run : box36653_5_gram286_right.bind (run row36653Orientation.signs 2 0x40838130) = box36653_5_gram316_run0 :=
  box36653_5_gram316_run0_eq

private def box36653_5_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram316_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram316_left : Option (Grid 11) := box36653_5_gram316_leftRows.map Grid.ofRows
private theorem box36653_5_gram316_left_eq : splitChild? row36653Orientation.signs box36653_5_gram316_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram316_left := by decide +kernel

private def box36653_5_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram316_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram316_right : Option (Grid 11) := box36653_5_gram316_rightRows.map Grid.ofRows
private theorem box36653_5_gram316_right_eq : splitChild? row36653Orientation.signs box36653_5_gram316_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram316_right := by decide +kernel

private def box36653_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram316_left.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a54085536260526580))).map Grid.toRows)
private def box36653_5_gram317_run0 : Option (Grid 11) := box36653_5_gram317_run0Rows.map Grid.ofRows
private theorem box36653_5_gram317_run0_eq : (box36653_5_gram316_left.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a54085536260526580)) = box36653_5_gram317_run0 := by decide +kernel

private def box36653_5_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run0.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a38461848152438053603260643061205410))).map Grid.toRows)
private def box36653_5_gram317_run8 : Option (Grid 11) := box36653_5_gram317_run8Rows.map Grid.ofRows
private theorem box36653_5_gram317_run8_eq : (box36653_5_gram317_run0.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a38461848152438053603260643061205410)) = box36653_5_gram317_run8 := by decide +kernel

private def box36653_5_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run8.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384))).map Grid.toRows)
private def box36653_5_gram317_run16 : Option (Grid 11) := box36653_5_gram317_run16Rows.map Grid.ofRows
private theorem box36653_5_gram317_run16_eq : (box36653_5_gram317_run8.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384)) = box36653_5_gram317_run16 := by decide +kernel

private def box36653_5_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run16.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184))).map Grid.toRows)
private def box36653_5_gram317_run24 : Option (Grid 11) := box36653_5_gram317_run24Rows.map Grid.ofRows
private theorem box36653_5_gram317_run24_eq : (box36653_5_gram317_run16.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184)) = box36653_5_gram317_run24 := by decide +kernel

private def box36653_5_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run24.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052))).map Grid.toRows)
private def box36653_5_gram317_run32 : Option (Grid 11) := box36653_5_gram317_run32Rows.map Grid.ofRows
private theorem box36653_5_gram317_run32_eq : (box36653_5_gram317_run24.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052)) = box36653_5_gram317_run32 := by decide +kernel

private def box36653_5_gram317_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run32.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160))).map Grid.toRows)
private def box36653_5_gram317_run40 : Option (Grid 11) := box36653_5_gram317_run40Rows.map Grid.ofRows
private theorem box36653_5_gram317_run40_eq : (box36653_5_gram317_run32.bind (run row36653Orientation.signs 8 0x4381813043a531a553a4a154a183815354313160)) = box36653_5_gram317_run40 := by decide +kernel

private def box36653_5_gram317_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram317_run40.bind (run row36653Orientation.signs 2 0x43818130))).map Grid.toRows)
private def box36653_5_gram317_run48 : Option (Grid 11) := box36653_5_gram317_run48Rows.map Grid.ofRows
private theorem box36653_5_gram317_run48_eq : (box36653_5_gram317_run40.bind (run row36653Orientation.signs 2 0x43818130)) = box36653_5_gram317_run48 := by decide +kernel

private theorem box36653_5_gram317_run : box36653_5_gram316_left.bind (run row36653Orientation.signs 50 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a54085536260526580) = box36653_5_gram317_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a54085536260526580 box36653_5_gram317_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a38461848152438053603260643061205410 box36653_5_gram317_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384 box36653_5_gram317_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184 box36653_5_gram317_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052 box36653_5_gram317_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x4381813043a531a553a4a154a183815354313160 box36653_5_gram317_run40_eq (box36653_5_gram317_run48_eq))))))

def box36653_5_gram317 : Tree 11 := .close 50 0x4381813043a531a553a4a154a183815354313160532032a843856184a354a25481536052653154313160532053a832a842866184a354a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a54085536260526580
private theorem box36653_5_gram317_checked : box36653_5_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram317_run (by decide +kernel)

private theorem box36653_5_gram318_run : box36653_5_gram316_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram316_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram316_right

private def box36653_5_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram316_right 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram318_left : Option (Grid 11) := box36653_5_gram318_leftRows.map Grid.ofRows
private theorem box36653_5_gram318_left_eq : splitChild? row36653Orientation.signs box36653_5_gram316_right 0 0 0 5 (120189499548353) false = box36653_5_gram318_left := by decide +kernel

private def box36653_5_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram316_right 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram318_right : Option (Grid 11) := box36653_5_gram318_rightRows.map Grid.ofRows
private theorem box36653_5_gram318_right_eq : splitChild? row36653Orientation.signs box36653_5_gram316_right 0 0 0 5 (120189499548353) true = box36653_5_gram318_right := by decide +kernel

private def box36653_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram318_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram319_run0 : Option (Grid 11) := box36653_5_gram319_run0Rows.map Grid.ofRows
private theorem box36653_5_gram319_run0_eq : (box36653_5_gram318_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram319_run0 := by decide +kernel

private theorem box36653_5_gram319_run : box36653_5_gram318_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram319_run0 :=
  box36653_5_gram319_run0_eq

private def box36653_5_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram319_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram319_left : Option (Grid 11) := box36653_5_gram319_leftRows.map Grid.ofRows
private theorem box36653_5_gram319_left_eq : splitChild? row36653Orientation.signs box36653_5_gram319_run0 0 0 0 8 (171261116067000) false = box36653_5_gram319_left := by decide +kernel

private def box36653_5_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram319_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram319_right : Option (Grid 11) := box36653_5_gram319_rightRows.map Grid.ofRows
private theorem box36653_5_gram319_right_eq : splitChild? row36653Orientation.signs box36653_5_gram319_run0 0 0 0 8 (171261116067000) true = box36653_5_gram319_right := by decide +kernel

private def box36653_5_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram319_left.bind (run row36653Orientation.signs 8 0x536053a860526582541053108210a384438031808150))).map Grid.toRows)
private def box36653_5_gram320_run0 : Option (Grid 11) := box36653_5_gram320_run0Rows.map Grid.ofRows
private theorem box36653_5_gram320_run0_eq : (box36653_5_gram319_left.bind (run row36653Orientation.signs 8 0x536053a860526582541053108210a384438031808150)) = box36653_5_gram320_run0 := by decide +kernel

private def box36653_5_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram320_run0.bind (run row36653Orientation.signs 3 0x536053a86052))).map Grid.toRows)
private def box36653_5_gram320_run8 : Option (Grid 11) := box36653_5_gram320_run8Rows.map Grid.ofRows
private theorem box36653_5_gram320_run8_eq : (box36653_5_gram320_run0.bind (run row36653Orientation.signs 3 0x536053a86052)) = box36653_5_gram320_run8 := by decide +kernel

private theorem box36653_5_gram320_run : box36653_5_gram319_left.bind (run row36653Orientation.signs 11 0x536053a860526582541053108210a384438031808150) = box36653_5_gram320_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x536053a860526582541053108210a384438031808150 box36653_5_gram320_run0_eq (box36653_5_gram320_run8_eq)

private def box36653_5_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram320_run8 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram320_left : Option (Grid 11) := box36653_5_gram320_leftRows.map Grid.ofRows
private theorem box36653_5_gram320_left_eq : splitChild? row36653Orientation.signs box36653_5_gram320_run8 0 0 5 8 (-120189499548354) false = box36653_5_gram320_left := by decide +kernel

private def box36653_5_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram320_run8 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram320_right : Option (Grid 11) := box36653_5_gram320_rightRows.map Grid.ofRows
private theorem box36653_5_gram320_right_eq : splitChild? row36653Orientation.signs box36653_5_gram320_run8 0 0 5 8 (-120189499548354) true = box36653_5_gram320_right := by decide +kernel

private def box36653_5_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram320_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_5_gram321_run0 : Option (Grid 11) := box36653_5_gram321_run0Rows.map Grid.ofRows
private theorem box36653_5_gram321_run0_eq : (box36653_5_gram320_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_5_gram321_run0 := by decide +kernel

private theorem box36653_5_gram321_run : box36653_5_gram320_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_5_gram321_run0 :=
  box36653_5_gram321_run0_eq

def box36653_5_gram321 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_5_gram321_checked : box36653_5_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram320_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram321_run (by decide +kernel)

private def box36653_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram320_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8))).map Grid.toRows)
private def box36653_5_gram322_run0 : Option (Grid 11) := box36653_5_gram322_run0Rows.map Grid.ofRows
private theorem box36653_5_gram322_run0_eq : (box36653_5_gram320_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8)) = box36653_5_gram322_run0 := by decide +kernel

private theorem box36653_5_gram322_run : box36653_5_gram320_right.bind (run row36653Orientation.signs 7 0x532053a8a35432515431315053a8) = box36653_5_gram322_run0 :=
  box36653_5_gram322_run0_eq

def box36653_5_gram322 : Tree 11 := .close 7 0x532053a8a35432515431315053a8
private theorem box36653_5_gram322_checked : box36653_5_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram320_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram322_run (by decide +kernel)

def box36653_5_gram320 : Tree 11 := .split 11 0x536053a860526582541053108210a384438031808150 5 8 (-120189499548354) box36653_5_gram321 box36653_5_gram322
private theorem box36653_5_gram320_checked : box36653_5_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram319_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram320_run box36653_5_gram320_left_eq box36653_5_gram320_right_eq box36653_5_gram321_checked box36653_5_gram322_checked

private def box36653_5_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram319_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360326054105310421053a84286a285408360526580438031808210))).map Grid.toRows)
private def box36653_5_gram323_run0 : Option (Grid 11) := box36653_5_gram323_run0Rows.map Grid.ofRows
private theorem box36653_5_gram323_run0_eq : (box36653_5_gram319_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360326054105310421053a84286a285408360526580438031808210)) = box36653_5_gram323_run0 := by decide +kernel

private def box36653_5_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram323_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360326054105310421053a8))).map Grid.toRows)
private def box36653_5_gram323_run8 : Option (Grid 11) := box36653_5_gram323_run8Rows.map Grid.ofRows
private theorem box36653_5_gram323_run8_eq : (box36653_5_gram323_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805360326054105310421053a8)) = box36653_5_gram323_run8 := by decide +kernel

private def box36653_5_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram323_run8.bind (run row36653Orientation.signs 4 0x532053a832a8a354))).map Grid.toRows)
private def box36653_5_gram323_run16 : Option (Grid 11) := box36653_5_gram323_run16Rows.map Grid.ofRows
private theorem box36653_5_gram323_run16_eq : (box36653_5_gram323_run8.bind (run row36653Orientation.signs 4 0x532053a832a8a354)) = box36653_5_gram323_run16 := by decide +kernel

private theorem box36653_5_gram323_run : box36653_5_gram319_right.bind (run row36653Orientation.signs 20 0x532053a832a8a354a34243805360326054105310421053a84286a285408360526580438031808210) = box36653_5_gram323_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x532053a832a8a354a34243805360326054105310421053a84286a285408360526580438031808210 box36653_5_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x532053a832a8a354a34243805360326054105310421053a8 box36653_5_gram323_run8_eq (box36653_5_gram323_run16_eq))

def box36653_5_gram323 : Tree 11 := .close 20 0x532053a832a8a354a34243805360326054105310421053a84286a285408360526580438031808210
private theorem box36653_5_gram323_checked : box36653_5_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram319_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram323_run (by decide +kernel)

def box36653_5_gram319 : Tree 11 := .split 1 0x2150 0 8 (171261116067000) box36653_5_gram320 box36653_5_gram323
private theorem box36653_5_gram319_checked : box36653_5_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram318_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram319_run box36653_5_gram319_left_eq box36653_5_gram319_right_eq box36653_5_gram320_checked box36653_5_gram323_checked

private def box36653_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram318_right.bind (run row36653Orientation.signs 8 0x408361846430438065206120605240516580815021505320))).map Grid.toRows)
private def box36653_5_gram324_run0 : Option (Grid 11) := box36653_5_gram324_run0Rows.map Grid.ofRows
private theorem box36653_5_gram324_run0_eq : (box36653_5_gram318_right.bind (run row36653Orientation.signs 8 0x408361846430438065206120605240516580815021505320)) = box36653_5_gram324_run0 := by decide +kernel

private def box36653_5_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram324_run0.bind (run row36653Orientation.signs 4 0x4083618464304380))).map Grid.toRows)
private def box36653_5_gram324_run8 : Option (Grid 11) := box36653_5_gram324_run8Rows.map Grid.ofRows
private theorem box36653_5_gram324_run8_eq : (box36653_5_gram324_run0.bind (run row36653Orientation.signs 4 0x4083618464304380)) = box36653_5_gram324_run8 := by decide +kernel

private theorem box36653_5_gram324_run : box36653_5_gram318_right.bind (run row36653Orientation.signs 12 0x408361846430438065206120605240516580815021505320) = box36653_5_gram324_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408361846430438065206120605240516580815021505320 box36653_5_gram324_run0_eq (box36653_5_gram324_run8_eq)

private def box36653_5_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram324_run8 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram324_left : Option (Grid 11) := box36653_5_gram324_leftRows.map Grid.ofRows
private theorem box36653_5_gram324_left_eq : splitChild? row36653Orientation.signs box36653_5_gram324_run8 0 0 0 8 (171261116067000) false = box36653_5_gram324_left := by decide +kernel

private def box36653_5_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram324_run8 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram324_right : Option (Grid 11) := box36653_5_gram324_rightRows.map Grid.ofRows
private theorem box36653_5_gram324_right_eq : splitChild? row36653Orientation.signs box36653_5_gram324_run8 0 0 0 8 (171261116067000) true = box36653_5_gram324_right := by decide +kernel

private def box36653_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram324_left.bind (run row36653Orientation.signs 8 0x54606520541040864063605265315360316053a8a38461436431438031808150))).map Grid.toRows)
private def box36653_5_gram325_run0 : Option (Grid 11) := box36653_5_gram325_run0Rows.map Grid.ofRows
private theorem box36653_5_gram325_run0_eq : (box36653_5_gram324_left.bind (run row36653Orientation.signs 8 0x54606520541040864063605265315360316053a8a38461436431438031808150)) = box36653_5_gram325_run0 := by decide +kernel

private def box36653_5_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram325_run0.bind (run row36653Orientation.signs 8 0x54606520541040864063605265315360))).map Grid.toRows)
private def box36653_5_gram325_run8 : Option (Grid 11) := box36653_5_gram325_run8Rows.map Grid.ofRows
private theorem box36653_5_gram325_run8_eq : (box36653_5_gram325_run0.bind (run row36653Orientation.signs 8 0x54606520541040864063605265315360)) = box36653_5_gram325_run8 := by decide +kernel

private theorem box36653_5_gram325_run : box36653_5_gram324_left.bind (run row36653Orientation.signs 16 0x54606520541040864063605265315360316053a8a38461436431438031808150) = box36653_5_gram325_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x54606520541040864063605265315360316053a8a38461436431438031808150 box36653_5_gram325_run0_eq (box36653_5_gram325_run8_eq)

def box36653_5_gram325 : Tree 11 := .close 16 0x54606520541040864063605265315360316053a8a38461436431438031808150
private theorem box36653_5_gram325_checked : box36653_5_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram324_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram325_run (by decide +kernel)

private def box36653_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram324_right.bind (run row36653Orientation.signs 8 0x604161206184406360526580438081508130))).map Grid.toRows)
private def box36653_5_gram326_run0 : Option (Grid 11) := box36653_5_gram326_run0Rows.map Grid.ofRows
private theorem box36653_5_gram326_run0_eq : (box36653_5_gram324_right.bind (run row36653Orientation.signs 8 0x604161206184406360526580438081508130)) = box36653_5_gram326_run0 := by decide +kernel

private def box36653_5_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram326_run0.bind (run row36653Orientation.signs 1 0x6041))).map Grid.toRows)
private def box36653_5_gram326_run8 : Option (Grid 11) := box36653_5_gram326_run8Rows.map Grid.ofRows
private theorem box36653_5_gram326_run8_eq : (box36653_5_gram326_run0.bind (run row36653Orientation.signs 1 0x6041)) = box36653_5_gram326_run8 := by decide +kernel

private theorem box36653_5_gram326_run : box36653_5_gram324_right.bind (run row36653Orientation.signs 9 0x604161206184406360526580438081508130) = box36653_5_gram326_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x604161206184406360526580438081508130 box36653_5_gram326_run0_eq (box36653_5_gram326_run8_eq)

def box36653_5_gram326 : Tree 11 := .close 9 0x604161206184406360526580438081508130
private theorem box36653_5_gram326_checked : box36653_5_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram324_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram326_run (by decide +kernel)

def box36653_5_gram324 : Tree 11 := .split 12 0x408361846430438065206120605240516580815021505320 0 8 (171261116067000) box36653_5_gram325 box36653_5_gram326
private theorem box36653_5_gram324_checked : box36653_5_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram318_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram324_run box36653_5_gram324_left_eq box36653_5_gram324_right_eq box36653_5_gram325_checked box36653_5_gram326_checked

def box36653_5_gram318 : Tree 11 := .split 0 0x0 0 5 (120189499548353) box36653_5_gram319 box36653_5_gram324
private theorem box36653_5_gram318_checked : box36653_5_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram316_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram318_run box36653_5_gram318_left_eq box36653_5_gram318_right_eq box36653_5_gram319_checked box36653_5_gram324_checked

def box36653_5_gram316 : Tree 11 := .split 2 0x40838130 5 8 (-145725307807677) box36653_5_gram317 box36653_5_gram318
private theorem box36653_5_gram316_checked : box36653_5_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram316_run box36653_5_gram316_left_eq box36653_5_gram316_right_eq box36653_5_gram317_checked box36653_5_gram318_checked

def box36653_5_gram286 : Tree 11 := .split 1 0x2150 0 8 (145725307807677) box36653_5_gram287 box36653_5_gram316
private theorem box36653_5_gram286_checked : box36653_5_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram285_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram286_run box36653_5_gram286_left_eq box36653_5_gram286_right_eq box36653_5_gram287_checked box36653_5_gram316_checked

private def box36653_5_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram285_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_5_gram327_run0 : Option (Grid 11) := box36653_5_gram327_run0Rows.map Grid.ofRows
private theorem box36653_5_gram327_run0_eq : (box36653_5_gram285_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_5_gram327_run0 := by decide +kernel

private theorem box36653_5_gram327_run : box36653_5_gram285_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_5_gram327_run0 :=
  box36653_5_gram327_run0_eq

private def box36653_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram327_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram327_left : Option (Grid 11) := box36653_5_gram327_leftRows.map Grid.ofRows
private theorem box36653_5_gram327_left_eq : splitChild? row36653Orientation.signs box36653_5_gram327_run0 0 0 0 8 (145725307807677) false = box36653_5_gram327_left := by decide +kernel

private def box36653_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram327_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram327_right : Option (Grid 11) := box36653_5_gram327_rightRows.map Grid.ofRows
private theorem box36653_5_gram327_right_eq : splitChild? row36653Orientation.signs box36653_5_gram327_run0 0 0 0 8 (145725307807677) true = box36653_5_gram327_right := by decide +kernel

private theorem box36653_5_gram328_run : box36653_5_gram327_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram327_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram327_left

private def box36653_5_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram327_left 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram328_left : Option (Grid 11) := box36653_5_gram328_leftRows.map Grid.ofRows
private theorem box36653_5_gram328_left_eq : splitChild? row36653Orientation.signs box36653_5_gram327_left 0 0 5 8 (-145725307807677) false = box36653_5_gram328_left := by decide +kernel

private def box36653_5_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram327_left 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram328_right : Option (Grid 11) := box36653_5_gram328_rightRows.map Grid.ofRows
private theorem box36653_5_gram328_right_eq : splitChild? row36653Orientation.signs box36653_5_gram327_left 0 0 5 8 (-145725307807677) true = box36653_5_gram328_right := by decide +kernel

private def box36653_5_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram328_left.bind (run row36653Orientation.signs 8 0x546065205410408650626052405164306520541065a8a64360524051438054104085405165805480))).map Grid.toRows)
private def box36653_5_gram329_run0 : Option (Grid 11) := box36653_5_gram329_run0Rows.map Grid.ofRows
private theorem box36653_5_gram329_run0_eq : (box36653_5_gram328_left.bind (run row36653Orientation.signs 8 0x546065205410408650626052405164306520541065a8a64360524051438054104085405165805480)) = box36653_5_gram329_run0 := by decide +kernel

private def box36653_5_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram329_run0.bind (run row36653Orientation.signs 8 0x546065205410408650626052405164306520541065a8a643))).map Grid.toRows)
private def box36653_5_gram329_run8 : Option (Grid 11) := box36653_5_gram329_run8Rows.map Grid.ofRows
private theorem box36653_5_gram329_run8_eq : (box36653_5_gram329_run0.bind (run row36653Orientation.signs 8 0x546065205410408650626052405164306520541065a8a643)) = box36653_5_gram329_run8 := by decide +kernel

private def box36653_5_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram329_run8.bind (run row36653Orientation.signs 4 0x5460652054104086))).map Grid.toRows)
private def box36653_5_gram329_run16 : Option (Grid 11) := box36653_5_gram329_run16Rows.map Grid.ofRows
private theorem box36653_5_gram329_run16_eq : (box36653_5_gram329_run8.bind (run row36653Orientation.signs 4 0x5460652054104086)) = box36653_5_gram329_run16 := by decide +kernel

private theorem box36653_5_gram329_run : box36653_5_gram328_left.bind (run row36653Orientation.signs 20 0x546065205410408650626052405164306520541065a8a64360524051438054104085405165805480) = box36653_5_gram329_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x546065205410408650626052405164306520541065a8a64360524051438054104085405165805480 box36653_5_gram329_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x546065205410408650626052405164306520541065a8a643 box36653_5_gram329_run8_eq (box36653_5_gram329_run16_eq))

def box36653_5_gram329 : Tree 11 := .close 20 0x546065205410408650626052405164306520541065a8a64360524051438054104085405165805480
private theorem box36653_5_gram329_checked : box36653_5_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram329_run (by decide +kernel)

private theorem box36653_5_gram330_run : box36653_5_gram328_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram328_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram328_right

private def box36653_5_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram328_right 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram330_left : Option (Grid 11) := box36653_5_gram330_leftRows.map Grid.ofRows
private theorem box36653_5_gram330_left_eq : splitChild? row36653Orientation.signs box36653_5_gram328_right 0 0 0 5 (171261116067000) false = box36653_5_gram330_left := by decide +kernel

private def box36653_5_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram328_right 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram330_right : Option (Grid 11) := box36653_5_gram330_rightRows.map Grid.ofRows
private theorem box36653_5_gram330_right_eq : splitChild? row36653Orientation.signs box36653_5_gram328_right 0 0 0 5 (171261116067000) true = box36653_5_gram330_right := by decide +kernel

private def box36653_5_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram330_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram331_run0 : Option (Grid 11) := box36653_5_gram331_run0Rows.map Grid.ofRows
private theorem box36653_5_gram331_run0_eq : (box36653_5_gram330_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram331_run0 := by decide +kernel

private theorem box36653_5_gram331_run : box36653_5_gram330_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram331_run0 :=
  box36653_5_gram331_run0_eq

private def box36653_5_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram331_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram331_left : Option (Grid 11) := box36653_5_gram331_leftRows.map Grid.ofRows
private theorem box36653_5_gram331_left_eq : splitChild? row36653Orientation.signs box36653_5_gram331_run0 0 0 0 8 (120189499548353) false = box36653_5_gram331_left := by decide +kernel

private def box36653_5_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram331_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram331_right : Option (Grid 11) := box36653_5_gram331_rightRows.map Grid.ofRows
private theorem box36653_5_gram331_right_eq : splitChild? row36653Orientation.signs box36653_5_gram331_run0 0 0 0 8 (120189499548353) true = box36653_5_gram331_right := by decide +kernel

private def box36653_5_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram331_left.bind (run row36653Orientation.signs 8 0xa0836052652065a8a6436052438065a8a384a643405154804380405154805310405131808150))).map Grid.toRows)
private def box36653_5_gram332_run0 : Option (Grid 11) := box36653_5_gram332_run0Rows.map Grid.ofRows
private theorem box36653_5_gram332_run0_eq : (box36653_5_gram331_left.bind (run row36653Orientation.signs 8 0xa0836052652065a8a6436052438065a8a384a643405154804380405154805310405131808150)) = box36653_5_gram332_run0 := by decide +kernel

private def box36653_5_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram332_run0.bind (run row36653Orientation.signs 8 0xa0836052652065a8a6436052438065a8a384a6434051))).map Grid.toRows)
private def box36653_5_gram332_run8 : Option (Grid 11) := box36653_5_gram332_run8Rows.map Grid.ofRows
private theorem box36653_5_gram332_run8_eq : (box36653_5_gram332_run0.bind (run row36653Orientation.signs 8 0xa0836052652065a8a6436052438065a8a384a6434051)) = box36653_5_gram332_run8 := by decide +kernel

private def box36653_5_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram332_run8.bind (run row36653Orientation.signs 3 0xa08360526520))).map Grid.toRows)
private def box36653_5_gram332_run16 : Option (Grid 11) := box36653_5_gram332_run16Rows.map Grid.ofRows
private theorem box36653_5_gram332_run16_eq : (box36653_5_gram332_run8.bind (run row36653Orientation.signs 3 0xa08360526520)) = box36653_5_gram332_run16 := by decide +kernel

private theorem box36653_5_gram332_run : box36653_5_gram331_left.bind (run row36653Orientation.signs 19 0xa0836052652065a8a6436052438065a8a384a643405154804380405154805310405131808150) = box36653_5_gram332_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa0836052652065a8a6436052438065a8a384a643405154804380405154805310405131808150 box36653_5_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa0836052652065a8a6436052438065a8a384a6434051 box36653_5_gram332_run8_eq (box36653_5_gram332_run16_eq))

private def box36653_5_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram332_run16 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram332_left : Option (Grid 11) := box36653_5_gram332_leftRows.map Grid.ofRows
private theorem box36653_5_gram332_left_eq : splitChild? row36653Orientation.signs box36653_5_gram332_run16 0 0 5 8 (-120189499548354) false = box36653_5_gram332_left := by decide +kernel

private def box36653_5_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram332_run16 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram332_right : Option (Grid 11) := box36653_5_gram332_rightRows.map Grid.ofRows
private theorem box36653_5_gram332_right_eq : splitChild? row36653Orientation.signs box36653_5_gram332_run16 0 0 5 8 (-120189499548354) true = box36653_5_gram332_right := by decide +kernel

private def box36653_5_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram332_left.bind (run row36653Orientation.signs 8 0x4086406360524051643154804380643065a840856184318081506120))).map Grid.toRows)
private def box36653_5_gram333_run0 : Option (Grid 11) := box36653_5_gram333_run0Rows.map Grid.ofRows
private theorem box36653_5_gram333_run0_eq : (box36653_5_gram332_left.bind (run row36653Orientation.signs 8 0x4086406360524051643154804380643065a840856184318081506120)) = box36653_5_gram333_run0 := by decide +kernel

private def box36653_5_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram333_run0.bind (run row36653Orientation.signs 6 0x408640636052405164315480))).map Grid.toRows)
private def box36653_5_gram333_run8 : Option (Grid 11) := box36653_5_gram333_run8Rows.map Grid.ofRows
private theorem box36653_5_gram333_run8_eq : (box36653_5_gram333_run0.bind (run row36653Orientation.signs 6 0x408640636052405164315480)) = box36653_5_gram333_run8 := by decide +kernel

private theorem box36653_5_gram333_run : box36653_5_gram332_left.bind (run row36653Orientation.signs 14 0x4086406360524051643154804380643065a840856184318081506120) = box36653_5_gram333_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4086406360524051643154804380643065a840856184318081506120 box36653_5_gram333_run0_eq (box36653_5_gram333_run8_eq)

def box36653_5_gram333 : Tree 11 := .close 14 0x4086406360524051643154804380643065a840856184318081506120
private theorem box36653_5_gram333_checked : box36653_5_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram333_run (by decide +kernel)

private def box36653_5_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram332_right.bind (run row36653Orientation.signs 8 0x64a0a052a685a2855360825065206120))).map Grid.toRows)
private def box36653_5_gram334_run0 : Option (Grid 11) := box36653_5_gram334_run0Rows.map Grid.ofRows
private theorem box36653_5_gram334_run0_eq : (box36653_5_gram332_right.bind (run row36653Orientation.signs 8 0x64a0a052a685a2855360825065206120)) = box36653_5_gram334_run0 := by decide +kernel

private theorem box36653_5_gram334_run : box36653_5_gram332_right.bind (run row36653Orientation.signs 8 0x64a0a052a685a2855360825065206120) = box36653_5_gram334_run0 :=
  box36653_5_gram334_run0_eq

private def box36653_5_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram334_run0 0 0 5 8 (-107421595418692) false).map Grid.toRows)
private def box36653_5_gram334_left : Option (Grid 11) := box36653_5_gram334_leftRows.map Grid.ofRows
private theorem box36653_5_gram334_left_eq : splitChild? row36653Orientation.signs box36653_5_gram334_run0 0 0 5 8 (-107421595418692) false = box36653_5_gram334_left := by decide +kernel

private def box36653_5_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram334_run0 0 0 5 8 (-107421595418692) true).map Grid.toRows)
private def box36653_5_gram334_right : Option (Grid 11) := box36653_5_gram334_rightRows.map Grid.ofRows
private theorem box36653_5_gram334_right_eq : splitChild? row36653Orientation.signs box36653_5_gram334_run0 0 0 5 8 (-107421595418692) true = box36653_5_gram334_right := by decide +kernel

private def box36653_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram334_left.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086a35440636143605264315431438065a853a840a6a68561844051548031808150))).map Grid.toRows)
private def box36653_5_gram335_run0 : Option (Grid 11) := box36653_5_gram335_run0Rows.map Grid.ofRows
private theorem box36653_5_gram335_run0_eq : (box36653_5_gram334_left.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086a35440636143605264315431438065a853a840a6a68561844051548031808150)) = box36653_5_gram335_run0 := by decide +kernel

private def box36653_5_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram335_run0.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086a35440636143605264315431438065a8))).map Grid.toRows)
private def box36653_5_gram335_run8 : Option (Grid 11) := box36653_5_gram335_run8Rows.map Grid.ofRows
private theorem box36653_5_gram335_run8_eq : (box36653_5_gram335_run0.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086a35440636143605264315431438065a8)) = box36653_5_gram335_run8 := by decide +kernel

private def box36653_5_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram335_run8.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086))).map Grid.toRows)
private def box36653_5_gram335_run16 : Option (Grid 11) := box36653_5_gram335_run16Rows.map Grid.ofRows
private theorem box36653_5_gram335_run16_eq : (box36653_5_gram335_run8.bind (run row36653Orientation.signs 8 0x50626041653131808140612053a84086)) = box36653_5_gram335_run16 := by decide +kernel

private theorem box36653_5_gram335_run : box36653_5_gram334_left.bind (run row36653Orientation.signs 24 0x50626041653131808140612053a84086a35440636143605264315431438065a853a840a6a68561844051548031808150) = box36653_5_gram335_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x50626041653131808140612053a84086a35440636143605264315431438065a853a840a6a68561844051548031808150 box36653_5_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x50626041653131808140612053a84086a35440636143605264315431438065a8 box36653_5_gram335_run8_eq (box36653_5_gram335_run16_eq))

def box36653_5_gram335 : Tree 11 := .close 24 0x50626041653131808140612053a84086a35440636143605264315431438065a853a840a6a68561844051548031808150
private theorem box36653_5_gram335_checked : box36653_5_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram334_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram335_run (by decide +kernel)

private def box36653_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram334_right.bind (run row36653Orientation.signs 8 0x4086406360524051653154313160652061206184605264313160651053a840a6a68561848150))).map Grid.toRows)
private def box36653_5_gram336_run0 : Option (Grid 11) := box36653_5_gram336_run0Rows.map Grid.ofRows
private theorem box36653_5_gram336_run0_eq : (box36653_5_gram334_right.bind (run row36653Orientation.signs 8 0x4086406360524051653154313160652061206184605264313160651053a840a6a68561848150)) = box36653_5_gram336_run0 := by decide +kernel

private def box36653_5_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram336_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531543131606520612061846052))).map Grid.toRows)
private def box36653_5_gram336_run8 : Option (Grid 11) := box36653_5_gram336_run8Rows.map Grid.ofRows
private theorem box36653_5_gram336_run8_eq : (box36653_5_gram336_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531543131606520612061846052)) = box36653_5_gram336_run8 := by decide +kernel

private def box36653_5_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram336_run8.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_5_gram336_run16 : Option (Grid 11) := box36653_5_gram336_run16Rows.map Grid.ofRows
private theorem box36653_5_gram336_run16_eq : (box36653_5_gram336_run8.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_5_gram336_run16 := by decide +kernel

private theorem box36653_5_gram336_run : box36653_5_gram334_right.bind (run row36653Orientation.signs 19 0x4086406360524051653154313160652061206184605264313160651053a840a6a68561848150) = box36653_5_gram336_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086406360524051653154313160652061206184605264313160651053a840a6a68561848150 box36653_5_gram336_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40864063605240516531543131606520612061846052 box36653_5_gram336_run8_eq (box36653_5_gram336_run16_eq))

def box36653_5_gram336 : Tree 11 := .close 19 0x4086406360524051653154313160652061206184605264313160651053a840a6a68561848150
private theorem box36653_5_gram336_checked : box36653_5_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram334_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram336_run (by decide +kernel)

def box36653_5_gram334 : Tree 11 := .split 8 0x64a0a052a685a2855360825065206120 5 8 (-107421595418692) box36653_5_gram335 box36653_5_gram336
private theorem box36653_5_gram334_checked : box36653_5_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram332_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram334_run box36653_5_gram334_left_eq box36653_5_gram334_right_eq box36653_5_gram335_checked box36653_5_gram336_checked

def box36653_5_gram332 : Tree 11 := .split 19 0xa0836052652065a8a6436052438065a8a384a643405154804380405154805310405131808150 5 8 (-120189499548354) box36653_5_gram333 box36653_5_gram334
private theorem box36653_5_gram332_checked : box36653_5_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram332_run box36653_5_gram332_left_eq box36653_5_gram332_right_eq box36653_5_gram333_checked box36653_5_gram334_checked

private def box36653_5_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram331_right.bind (run row36653Orientation.signs 8 0x408640636052643065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_5_gram337_run0 : Option (Grid 11) := box36653_5_gram337_run0Rows.map Grid.ofRows
private theorem box36653_5_gram337_run0_eq : (box36653_5_gram331_right.bind (run row36653Orientation.signs 8 0x408640636052643065a8a64360524380652040856052405165805480)) = box36653_5_gram337_run0 := by decide +kernel

private def box36653_5_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram337_run0.bind (run row36653Orientation.signs 6 0x408640636052643065a8a643))).map Grid.toRows)
private def box36653_5_gram337_run8 : Option (Grid 11) := box36653_5_gram337_run8Rows.map Grid.ofRows
private theorem box36653_5_gram337_run8_eq : (box36653_5_gram337_run0.bind (run row36653Orientation.signs 6 0x408640636052643065a8a643)) = box36653_5_gram337_run8 := by decide +kernel

private theorem box36653_5_gram337_run : box36653_5_gram331_right.bind (run row36653Orientation.signs 14 0x408640636052643065a8a64360524380652040856052405165805480) = box36653_5_gram337_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408640636052643065a8a64360524380652040856052405165805480 box36653_5_gram337_run0_eq (box36653_5_gram337_run8_eq)

def box36653_5_gram337 : Tree 11 := .close 14 0x408640636052643065a8a64360524380652040856052405165805480
private theorem box36653_5_gram337_checked : box36653_5_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram331_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram337_run (by decide +kernel)

def box36653_5_gram331 : Tree 11 := .split 1 0x2150 0 8 (120189499548353) box36653_5_gram332 box36653_5_gram337
private theorem box36653_5_gram331_checked : box36653_5_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram330_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram331_run box36653_5_gram331_left_eq box36653_5_gram331_right_eq box36653_5_gram332_checked box36653_5_gram337_checked

private def box36653_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram330_right.bind (run row36653Orientation.signs 8 0x6052405154806520605240515480652040856052405165805480))).map Grid.toRows)
private def box36653_5_gram338_run0 : Option (Grid 11) := box36653_5_gram338_run0Rows.map Grid.ofRows
private theorem box36653_5_gram338_run0_eq : (box36653_5_gram330_right.bind (run row36653Orientation.signs 8 0x6052405154806520605240515480652040856052405165805480)) = box36653_5_gram338_run0 := by decide +kernel

private def box36653_5_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram338_run0.bind (run row36653Orientation.signs 5 0x60524051548065206052))).map Grid.toRows)
private def box36653_5_gram338_run8 : Option (Grid 11) := box36653_5_gram338_run8Rows.map Grid.ofRows
private theorem box36653_5_gram338_run8_eq : (box36653_5_gram338_run0.bind (run row36653Orientation.signs 5 0x60524051548065206052)) = box36653_5_gram338_run8 := by decide +kernel

private theorem box36653_5_gram338_run : box36653_5_gram330_right.bind (run row36653Orientation.signs 13 0x6052405154806520605240515480652040856052405165805480) = box36653_5_gram338_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6052405154806520605240515480652040856052405165805480 box36653_5_gram338_run0_eq (box36653_5_gram338_run8_eq)

private def box36653_5_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram338_run8 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram338_left : Option (Grid 11) := box36653_5_gram338_leftRows.map Grid.ofRows
private theorem box36653_5_gram338_left_eq : splitChild? row36653Orientation.signs box36653_5_gram338_run8 0 0 0 8 (120189499548353) false = box36653_5_gram338_left := by decide +kernel

private def box36653_5_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram338_run8 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram338_right : Option (Grid 11) := box36653_5_gram338_rightRows.map Grid.ofRows
private theorem box36653_5_gram338_right_eq : splitChild? row36653Orientation.signs box36653_5_gram338_run8 0 0 0 8 (120189499548353) true = box36653_5_gram338_right := by decide +kernel

private def box36653_5_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram338_left.bind (run row36653Orientation.signs 8 0x4086608460524051648064306520541040636052652065a8a6434380))).map Grid.toRows)
private def box36653_5_gram339_run0 : Option (Grid 11) := box36653_5_gram339_run0Rows.map Grid.ofRows
private theorem box36653_5_gram339_run0_eq : (box36653_5_gram338_left.bind (run row36653Orientation.signs 8 0x4086608460524051648064306520541040636052652065a8a6434380)) = box36653_5_gram339_run0 := by decide +kernel

private def box36653_5_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram339_run0.bind (run row36653Orientation.signs 6 0x408660846052405164806430))).map Grid.toRows)
private def box36653_5_gram339_run8 : Option (Grid 11) := box36653_5_gram339_run8Rows.map Grid.ofRows
private theorem box36653_5_gram339_run8_eq : (box36653_5_gram339_run0.bind (run row36653Orientation.signs 6 0x408660846052405164806430)) = box36653_5_gram339_run8 := by decide +kernel

private theorem box36653_5_gram339_run : box36653_5_gram338_left.bind (run row36653Orientation.signs 14 0x4086608460524051648064306520541040636052652065a8a6434380) = box36653_5_gram339_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4086608460524051648064306520541040636052652065a8a6434380 box36653_5_gram339_run0_eq (box36653_5_gram339_run8_eq)

def box36653_5_gram339 : Tree 11 := .close 14 0x4086608460524051648064306520541040636052652065a8a6434380
private theorem box36653_5_gram339_checked : box36653_5_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram338_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram339_run (by decide +kernel)

private def box36653_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram338_right.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652054104085605240516580548043806520))).map Grid.toRows)
private def box36653_5_gram340_run0 : Option (Grid 11) := box36653_5_gram340_run0Rows.map Grid.ofRows
private theorem box36653_5_gram340_run0_eq : (box36653_5_gram338_right.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652054104085605240516580548043806520)) = box36653_5_gram340_run0 := by decide +kernel

private def box36653_5_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram340_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520))).map Grid.toRows)
private def box36653_5_gram340_run8 : Option (Grid 11) := box36653_5_gram340_run8Rows.map Grid.ofRows
private theorem box36653_5_gram340_run8_eq : (box36653_5_gram340_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520)) = box36653_5_gram340_run8 := by decide +kernel

private def box36653_5_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram340_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_5_gram340_run16 : Option (Grid 11) := box36653_5_gram340_run16Rows.map Grid.ofRows
private theorem box36653_5_gram340_run16_eq : (box36653_5_gram340_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_5_gram340_run16 := by decide +kernel

private theorem box36653_5_gram340_run : box36653_5_gram338_right.bind (run row36653Orientation.signs 17 0x40866084406360524051648043806430652054104085605240516580548043806520) = box36653_5_gram340_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40866084406360524051648043806430652054104085605240516580548043806520 box36653_5_gram340_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063605240516480438064306520 box36653_5_gram340_run8_eq (box36653_5_gram340_run16_eq))

def box36653_5_gram340 : Tree 11 := .close 17 0x40866084406360524051648043806430652054104085605240516580548043806520
private theorem box36653_5_gram340_checked : box36653_5_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram338_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram340_run (by decide +kernel)

def box36653_5_gram338 : Tree 11 := .split 13 0x6052405154806520605240515480652040856052405165805480 0 8 (120189499548353) box36653_5_gram339 box36653_5_gram340
private theorem box36653_5_gram338_checked : box36653_5_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram330_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram338_run box36653_5_gram338_left_eq box36653_5_gram338_right_eq box36653_5_gram339_checked box36653_5_gram340_checked

def box36653_5_gram330 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram331 box36653_5_gram338
private theorem box36653_5_gram330_checked : box36653_5_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram328_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram330_run box36653_5_gram330_left_eq box36653_5_gram330_right_eq box36653_5_gram331_checked box36653_5_gram338_checked

def box36653_5_gram328 : Tree 11 := .split 0 0x0 5 8 (-145725307807677) box36653_5_gram329 box36653_5_gram330
private theorem box36653_5_gram328_checked : box36653_5_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram327_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram328_run box36653_5_gram328_left_eq box36653_5_gram328_right_eq box36653_5_gram329_checked box36653_5_gram330_checked

private def box36653_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram327_right.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a0548052605240514380826065205410408553626052658081308510))).map Grid.toRows)
private def box36653_5_gram341_run0 : Option (Grid 11) := box36653_5_gram341_run0Rows.map Grid.ofRows
private theorem box36653_5_gram341_run0_eq : (box36653_5_gram327_right.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a0548052605240514380826065205410408553626052658081308510)) = box36653_5_gram341_run0 := by decide +kernel

private def box36653_5_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run0.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a05480526052405143808260))).map Grid.toRows)
private def box36653_5_gram341_run8 : Option (Grid 11) := box36653_5_gram341_run8Rows.map Grid.ofRows
private theorem box36653_5_gram341_run8_eq : (box36653_5_gram341_run0.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a05480526052405143808260)) = box36653_5_gram341_run8 := by decide +kernel

private def box36653_5_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run8.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520))).map Grid.toRows)
private def box36653_5_gram341_run16 : Option (Grid 11) := box36653_5_gram341_run16Rows.map Grid.ofRows
private theorem box36653_5_gram341_run16_eq : (box36653_5_gram341_run8.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520)) = box36653_5_gram341_run16 := by decide +kernel

private def box36653_5_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run16.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a35481526052))).map Grid.toRows)
private def box36653_5_gram341_run24 : Option (Grid 11) := box36653_5_gram341_run24Rows.map Grid.ofRows
private theorem box36653_5_gram341_run24_eq : (box36653_5_gram341_run16.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a35481526052)) = box36653_5_gram341_run24 := by decide +kernel

private def box36653_5_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run24.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a15454634263216364536543614354315360436032603160))).map Grid.toRows)
private def box36653_5_gram341_run32 : Option (Grid 11) := box36653_5_gram341_run32Rows.map Grid.ofRows
private theorem box36653_5_gram341_run32_eq : (box36653_5_gram341_run24.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a15454634263216364536543614354315360436032603160)) = box36653_5_gram341_run32 := by decide +kernel

private def box36653_5_gram341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run32.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163))).map Grid.toRows)
private def box36653_5_gram341_run40 : Option (Grid 11) := box36653_5_gram341_run40Rows.map Grid.ofRows
private theorem box36653_5_gram341_run40_eq : (box36653_5_gram341_run32.bind (run row36653Orientation.signs 8 0x32103165216553a431a43254a154546342632163)) = box36653_5_gram341_run40 := by decide +kernel

private def box36653_5_gram341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram341_run40.bind (run row36653Orientation.signs 2 0x32103165))).map Grid.toRows)
private def box36653_5_gram341_run48 : Option (Grid 11) := box36653_5_gram341_run48Rows.map Grid.ofRows
private theorem box36653_5_gram341_run48_eq : (box36653_5_gram341_run40.bind (run row36653Orientation.signs 2 0x32103165)) = box36653_5_gram341_run48 := by decide +kernel

private theorem box36653_5_gram341_run : box36653_5_gram327_right.bind (run row36653Orientation.signs 50 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a0548052605240514380826065205410408553626052658081308510) = box36653_5_gram341_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a0548052605240514380826065205410408553626052658081308510 box36653_5_gram341_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a05480526052405143808260 box36653_5_gram341_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520 box36653_5_gram341_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a35481526052 box36653_5_gram341_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x32103165216553a431a43254a15454634263216364536543614354315360436032603160 box36653_5_gram341_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x32103165216553a431a43254a154546342632163 box36653_5_gram341_run40_eq (box36653_5_gram341_run48_eq))))))

def box36653_5_gram341 : Tree 11 := .close 50 0x32103165216553a431a43254a154546342632163645365436143543153604360326031606520612053a842866184a3548152605265804380856053608260a34064306520a384a084a0548052605240514380826065205410408553626052658081308510
private theorem box36653_5_gram341_checked : box36653_5_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram327_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram341_run (by decide +kernel)

def box36653_5_gram327 : Tree 11 := .split 2 0x40512150 0 8 (145725307807677) box36653_5_gram328 box36653_5_gram341
private theorem box36653_5_gram327_checked : box36653_5_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram285_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram327_run box36653_5_gram327_left_eq box36653_5_gram327_right_eq box36653_5_gram328_checked box36653_5_gram341_checked

def box36653_5_gram285 : Tree 11 := .split 0 0x0 0 5 (145725307807677) box36653_5_gram286 box36653_5_gram327
theorem box36653_5_gram285_checked : box36653_5_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram284_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram285_run box36653_5_gram285_left_eq box36653_5_gram285_right_eq box36653_5_gram286_checked box36653_5_gram327_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
