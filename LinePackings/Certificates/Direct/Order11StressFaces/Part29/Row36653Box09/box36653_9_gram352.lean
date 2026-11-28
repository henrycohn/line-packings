module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram351_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram352_run0 : Option (Grid 11) := box36653_9_gram352_run0Rows.map Grid.ofRows
private theorem box36653_9_gram352_run0_eq : (box36653_9_gram351_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram352_run0 := by decide +kernel

private theorem box36653_9_gram352_run : box36653_9_gram351_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram352_run0 :=
  box36653_9_gram352_run0_eq

private def box36653_9_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram352_run0 0 0 0 8 (148219712155363) false).map Grid.toRows)
private def box36653_9_gram352_left : Option (Grid 11) := box36653_9_gram352_leftRows.map Grid.ofRows
private theorem box36653_9_gram352_left_eq : splitChild? row36653Orientation.signs box36653_9_gram352_run0 0 0 0 8 (148219712155363) false = box36653_9_gram352_left := by decide +kernel

private def box36653_9_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram352_run0 0 0 0 8 (148219712155363) true).map Grid.toRows)
private def box36653_9_gram352_right : Option (Grid 11) := box36653_9_gram352_rightRows.map Grid.ofRows
private theorem box36653_9_gram352_right_eq : splitChild? row36653Orientation.signs box36653_9_gram352_run0 0 0 0 8 (148219712155363) true = box36653_9_gram352_right := by decide +kernel

private theorem box36653_9_gram353_run : box36653_9_gram352_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram352_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram352_left

private def box36653_9_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram352_left 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram353_left : Option (Grid 11) := box36653_9_gram353_leftRows.map Grid.ofRows
private theorem box36653_9_gram353_left_eq : splitChild? row36653Orientation.signs box36653_9_gram352_left 0 0 5 8 (-148219712155364) false = box36653_9_gram353_left := by decide +kernel

private def box36653_9_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram352_left 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram353_right : Option (Grid 11) := box36653_9_gram353_rightRows.map Grid.ofRows
private theorem box36653_9_gram353_right_eq : splitChild? row36653Orientation.signs box36653_9_gram352_left 0 0 5 8 (-148219712155364) true = box36653_9_gram353_right := by decide +kernel

private def box36653_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram353_left.bind (run row36653Orientation.signs 3 0xa15454a882a5))).map Grid.toRows)
private def box36653_9_gram354_run0 : Option (Grid 11) := box36653_9_gram354_run0Rows.map Grid.ofRows
private theorem box36653_9_gram354_run0_eq : (box36653_9_gram353_left.bind (run row36653Orientation.signs 3 0xa15454a882a5)) = box36653_9_gram354_run0 := by decide +kernel

private theorem box36653_9_gram354_run : box36653_9_gram353_left.bind (run row36653Orientation.signs 3 0xa15454a882a5) = box36653_9_gram354_run0 :=
  box36653_9_gram354_run0_eq

private def box36653_9_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram354_run0 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram354_left : Option (Grid 11) := box36653_9_gram354_leftRows.map Grid.ofRows
private theorem box36653_9_gram354_left_eq : splitChild? row36653Orientation.signs box36653_9_gram354_run0 0 0 0 5 (123071375937892) false = box36653_9_gram354_left := by decide +kernel

private def box36653_9_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram354_run0 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram354_right : Option (Grid 11) := box36653_9_gram354_rightRows.map Grid.ofRows
private theorem box36653_9_gram354_right_eq : splitChild? row36653Orientation.signs box36653_9_gram354_run0 0 0 0 5 (123071375937892) true = box36653_9_gram354_right := by decide +kernel

private def box36653_9_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram354_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_9_gram355_run0 : Option (Grid 11) := box36653_9_gram355_run0Rows.map Grid.ofRows
private theorem box36653_9_gram355_run0_eq : (box36653_9_gram354_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_9_gram355_run0 := by decide +kernel

private theorem box36653_9_gram355_run : box36653_9_gram354_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_9_gram355_run0 :=
  box36653_9_gram355_run0_eq

private def box36653_9_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram355_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram355_left : Option (Grid 11) := box36653_9_gram355_leftRows.map Grid.ofRows
private theorem box36653_9_gram355_left_eq : splitChild? row36653Orientation.signs box36653_9_gram355_run0 0 0 0 8 (123071375937892) false = box36653_9_gram355_left := by decide +kernel

private def box36653_9_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram355_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram355_right : Option (Grid 11) := box36653_9_gram355_rightRows.map Grid.ofRows
private theorem box36653_9_gram355_right_eq : splitChild? row36653Orientation.signs box36653_9_gram355_run0 0 0 0 8 (123071375937892) true = box36653_9_gram355_right := by decide +kernel

private def box36653_9_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram355_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_9_gram356_run0 : Option (Grid 11) := box36653_9_gram356_run0Rows.map Grid.ofRows
private theorem box36653_9_gram356_run0_eq : (box36653_9_gram355_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_9_gram356_run0 := by decide +kernel

private theorem box36653_9_gram356_run : box36653_9_gram355_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_9_gram356_run0 :=
  box36653_9_gram356_run0_eq

private def box36653_9_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram356_run0 0 0 5 8 (-173368048372835) false).map Grid.toRows)
private def box36653_9_gram356_left : Option (Grid 11) := box36653_9_gram356_leftRows.map Grid.ofRows
private theorem box36653_9_gram356_left_eq : splitChild? row36653Orientation.signs box36653_9_gram356_run0 0 0 5 8 (-173368048372835) false = box36653_9_gram356_left := by decide +kernel

private def box36653_9_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram356_run0 0 0 5 8 (-173368048372835) true).map Grid.toRows)
private def box36653_9_gram356_right : Option (Grid 11) := box36653_9_gram356_rightRows.map Grid.ofRows
private theorem box36653_9_gram356_right_eq : splitChild? row36653Orientation.signs box36653_9_gram356_run0 0 0 5 8 (-173368048372835) true = box36653_9_gram356_right := by decide +kernel

private def box36653_9_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram356_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150))).map Grid.toRows)
private def box36653_9_gram357_run0 : Option (Grid 11) := box36653_9_gram357_run0Rows.map Grid.ofRows
private theorem box36653_9_gram357_run0_eq : (box36653_9_gram356_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150)) = box36653_9_gram357_run0 := by decide +kernel

private def box36653_9_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram357_run0.bind (run row36653Orientation.signs 7 0xa054a08354a0a36054a84085a054))).map Grid.toRows)
private def box36653_9_gram357_run8 : Option (Grid 11) := box36653_9_gram357_run8Rows.map Grid.ofRows
private theorem box36653_9_gram357_run8_eq : (box36653_9_gram357_run0.bind (run row36653Orientation.signs 7 0xa054a08354a0a36054a84085a054)) = box36653_9_gram357_run8 := by decide +kernel

private theorem box36653_9_gram357_run : box36653_9_gram356_left.bind (run row36653Orientation.signs 15 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150) = box36653_9_gram357_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150 box36653_9_gram357_run0_eq (box36653_9_gram357_run8_eq)

def box36653_9_gram357 : Tree 11 := .close 15 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150
private theorem box36653_9_gram357_checked : box36653_9_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram356_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram357_run (by decide +kernel)

private def box36653_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram356_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285))).map Grid.toRows)
private def box36653_9_gram358_run0 : Option (Grid 11) := box36653_9_gram358_run0Rows.map Grid.ofRows
private theorem box36653_9_gram358_run0_eq : (box36653_9_gram356_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285)) = box36653_9_gram358_run0 := by decide +kernel

private def box36653_9_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram358_run0.bind (run row36653Orientation.signs 2 0xa083a051))).map Grid.toRows)
private def box36653_9_gram358_run8 : Option (Grid 11) := box36653_9_gram358_run8Rows.map Grid.ofRows
private theorem box36653_9_gram358_run8_eq : (box36653_9_gram358_run0.bind (run row36653Orientation.signs 2 0xa083a051)) = box36653_9_gram358_run8 := by decide +kernel

private theorem box36653_9_gram358_run : box36653_9_gram356_right.bind (run row36653Orientation.signs 10 0xa083a051a360a150a120a0836052a32165a8a285) = box36653_9_gram358_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a051a360a150a120a0836052a32165a8a285 box36653_9_gram358_run0_eq (box36653_9_gram358_run8_eq)

def box36653_9_gram358 : Tree 11 := .close 10 0xa083a051a360a150a120a0836052a32165a8a285
private theorem box36653_9_gram358_checked : box36653_9_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram356_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram358_run (by decide +kernel)

def box36653_9_gram356 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-173368048372835) box36653_9_gram357 box36653_9_gram358
private theorem box36653_9_gram356_checked : box36653_9_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram355_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram356_run box36653_9_gram356_left_eq box36653_9_gram356_right_eq box36653_9_gram357_checked box36653_9_gram358_checked

private def box36653_9_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram355_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a28540856184615260526580318081508210))).map Grid.toRows)
private def box36653_9_gram359_run0 : Option (Grid 11) := box36653_9_gram359_run0Rows.map Grid.ofRows
private theorem box36653_9_gram359_run0_eq : (box36653_9_gram355_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a28540856184615260526580318081508210)) = box36653_9_gram359_run0 := by decide +kernel

private def box36653_9_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram359_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a285))).map Grid.toRows)
private def box36653_9_gram359_run8 : Option (Grid 11) := box36653_9_gram359_run8Rows.map Grid.ofRows
private theorem box36653_9_gram359_run8_eq : (box36653_9_gram359_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a285)) = box36653_9_gram359_run8 := by decide +kernel

private def box36653_9_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram359_run8.bind (run row36653Orientation.signs 7 0xa054a08354a0a360541040a5a083))).map Grid.toRows)
private def box36653_9_gram359_run16 : Option (Grid 11) := box36653_9_gram359_run16Rows.map Grid.ofRows
private theorem box36653_9_gram359_run16_eq : (box36653_9_gram359_run8.bind (run row36653Orientation.signs 7 0xa054a08354a0a360541040a5a083)) = box36653_9_gram359_run16 := by decide +kernel

private theorem box36653_9_gram359_run : box36653_9_gram355_right.bind (run row36653Orientation.signs 23 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a28540856184615260526580318081508210) = box36653_9_gram359_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a28540856184615260526580318081508210 box36653_9_gram359_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a285 box36653_9_gram359_run8_eq (box36653_9_gram359_run16_eq))

def box36653_9_gram359 : Tree 11 := .close 23 0xa054a08354a0a360541040a5a083a3424286a052643143804210a685a28540856184615260526580318081508210
private theorem box36653_9_gram359_checked : box36653_9_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram355_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram359_run (by decide +kernel)

def box36653_9_gram355 : Tree 11 := .split 2 0x81502150 0 8 (123071375937892) box36653_9_gram356 box36653_9_gram359
private theorem box36653_9_gram355_checked : box36653_9_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram354_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram355_run box36653_9_gram355_left_eq box36653_9_gram355_right_eq box36653_9_gram356_checked box36653_9_gram359_checked

private def box36653_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram354_right.bind (run row36653Orientation.signs 8 0x652061204085618460524051658081502150))).map Grid.toRows)
private def box36653_9_gram360_run0 : Option (Grid 11) := box36653_9_gram360_run0Rows.map Grid.ofRows
private theorem box36653_9_gram360_run0_eq : (box36653_9_gram354_right.bind (run row36653Orientation.signs 8 0x652061204085618460524051658081502150)) = box36653_9_gram360_run0 := by decide +kernel

private def box36653_9_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram360_run0.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_9_gram360_run8 : Option (Grid 11) := box36653_9_gram360_run8Rows.map Grid.ofRows
private theorem box36653_9_gram360_run8_eq : (box36653_9_gram360_run0.bind (run row36653Orientation.signs 1 0x6520)) = box36653_9_gram360_run8 := by decide +kernel

private theorem box36653_9_gram360_run : box36653_9_gram354_right.bind (run row36653Orientation.signs 9 0x652061204085618460524051658081502150) = box36653_9_gram360_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x652061204085618460524051658081502150 box36653_9_gram360_run0_eq (box36653_9_gram360_run8_eq)

private def box36653_9_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram360_run8 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram360_left : Option (Grid 11) := box36653_9_gram360_leftRows.map Grid.ofRows
private theorem box36653_9_gram360_left_eq : splitChild? row36653Orientation.signs box36653_9_gram360_run8 0 0 0 8 (123071375937892) false = box36653_9_gram360_left := by decide +kernel

private def box36653_9_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram360_run8 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram360_right : Option (Grid 11) := box36653_9_gram360_rightRows.map Grid.ofRows
private theorem box36653_9_gram360_right_eq : splitChild? row36653Orientation.signs box36653_9_gram360_run8 0 0 0 8 (123071375937892) true = box36653_9_gram360_right := by decide +kernel

private def box36653_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram360_left.bind (run row36653Orientation.signs 8 0x4086605265a8a6436431438031808150))).map Grid.toRows)
private def box36653_9_gram361_run0 : Option (Grid 11) := box36653_9_gram361_run0Rows.map Grid.ofRows
private theorem box36653_9_gram361_run0_eq : (box36653_9_gram360_left.bind (run row36653Orientation.signs 8 0x4086605265a8a6436431438031808150)) = box36653_9_gram361_run0 := by decide +kernel

private theorem box36653_9_gram361_run : box36653_9_gram360_left.bind (run row36653Orientation.signs 8 0x4086605265a8a6436431438031808150) = box36653_9_gram361_run0 :=
  box36653_9_gram361_run0_eq

def box36653_9_gram361 : Tree 11 := .close 8 0x4086605265a8a6436431438031808150
private theorem box36653_9_gram361_checked : box36653_9_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram360_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram361_run (by decide +kernel)

private def box36653_9_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram360_right.bind (run row36653Orientation.signs 8 0x546065205410408660526431658043803180))).map Grid.toRows)
private def box36653_9_gram362_run0 : Option (Grid 11) := box36653_9_gram362_run0Rows.map Grid.ofRows
private theorem box36653_9_gram362_run0_eq : (box36653_9_gram360_right.bind (run row36653Orientation.signs 8 0x546065205410408660526431658043803180)) = box36653_9_gram362_run0 := by decide +kernel

private def box36653_9_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram362_run0.bind (run row36653Orientation.signs 1 0x5460))).map Grid.toRows)
private def box36653_9_gram362_run8 : Option (Grid 11) := box36653_9_gram362_run8Rows.map Grid.ofRows
private theorem box36653_9_gram362_run8_eq : (box36653_9_gram362_run0.bind (run row36653Orientation.signs 1 0x5460)) = box36653_9_gram362_run8 := by decide +kernel

private theorem box36653_9_gram362_run : box36653_9_gram360_right.bind (run row36653Orientation.signs 9 0x546065205410408660526431658043803180) = box36653_9_gram362_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x546065205410408660526431658043803180 box36653_9_gram362_run0_eq (box36653_9_gram362_run8_eq)

def box36653_9_gram362 : Tree 11 := .close 9 0x546065205410408660526431658043803180
private theorem box36653_9_gram362_checked : box36653_9_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram360_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram362_run (by decide +kernel)

def box36653_9_gram360 : Tree 11 := .split 9 0x652061204085618460524051658081502150 0 8 (123071375937892) box36653_9_gram361 box36653_9_gram362
private theorem box36653_9_gram360_checked : box36653_9_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram354_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram360_run box36653_9_gram360_left_eq box36653_9_gram360_right_eq box36653_9_gram361_checked box36653_9_gram362_checked

def box36653_9_gram354 : Tree 11 := .split 3 0xa15454a882a5 0 5 (123071375937892) box36653_9_gram355 box36653_9_gram360
private theorem box36653_9_gram354_checked : box36653_9_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram353_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram354_run box36653_9_gram354_left_eq box36653_9_gram354_right_eq box36653_9_gram355_checked box36653_9_gram360_checked

private theorem box36653_9_gram363_run : box36653_9_gram353_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram353_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram353_right

private def box36653_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram353_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram363_left : Option (Grid 11) := box36653_9_gram363_leftRows.map Grid.ofRows
private theorem box36653_9_gram363_left_eq : splitChild? row36653Orientation.signs box36653_9_gram353_right 0 0 0 5 (123071375937892) false = box36653_9_gram363_left := by decide +kernel

private def box36653_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram353_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram363_right : Option (Grid 11) := box36653_9_gram363_rightRows.map Grid.ofRows
private theorem box36653_9_gram363_right_eq : splitChild? row36653Orientation.signs box36653_9_gram353_right 0 0 0 5 (123071375937892) true = box36653_9_gram363_right := by decide +kernel

private def box36653_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram363_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram364_run0 : Option (Grid 11) := box36653_9_gram364_run0Rows.map Grid.ofRows
private theorem box36653_9_gram364_run0_eq : (box36653_9_gram363_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram364_run0 := by decide +kernel

private theorem box36653_9_gram364_run : box36653_9_gram363_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram364_run0 :=
  box36653_9_gram364_run0_eq

private def box36653_9_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram364_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram364_left : Option (Grid 11) := box36653_9_gram364_leftRows.map Grid.ofRows
private theorem box36653_9_gram364_left_eq : splitChild? row36653Orientation.signs box36653_9_gram364_run0 0 0 0 8 (123071375937892) false = box36653_9_gram364_left := by decide +kernel

private def box36653_9_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram364_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram364_right : Option (Grid 11) := box36653_9_gram364_rightRows.map Grid.ofRows
private theorem box36653_9_gram364_right_eq : splitChild? row36653Orientation.signs box36653_9_gram364_run0 0 0 0 8 (123071375937892) true = box36653_9_gram364_right := by decide +kernel

private def box36653_9_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram364_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_9_gram365_run0 : Option (Grid 11) := box36653_9_gram365_run0Rows.map Grid.ofRows
private theorem box36653_9_gram365_run0_eq : (box36653_9_gram364_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_9_gram365_run0 := by decide +kernel

private theorem box36653_9_gram365_run : box36653_9_gram364_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_9_gram365_run0 :=
  box36653_9_gram365_run0_eq

private def box36653_9_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram365_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram365_left : Option (Grid 11) := box36653_9_gram365_leftRows.map Grid.ofRows
private theorem box36653_9_gram365_left_eq : splitChild? row36653Orientation.signs box36653_9_gram365_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram365_left := by decide +kernel

private def box36653_9_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram365_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram365_right : Option (Grid 11) := box36653_9_gram365_rightRows.map Grid.ofRows
private theorem box36653_9_gram365_right_eq : splitChild? row36653Orientation.signs box36653_9_gram365_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram365_right := by decide +kernel

private def box36653_9_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram365_left.bind (run row36653Orientation.signs 8 0xa0523260a28560528210321065a831808150))).map Grid.toRows)
private def box36653_9_gram366_run0 : Option (Grid 11) := box36653_9_gram366_run0Rows.map Grid.ofRows
private theorem box36653_9_gram366_run0_eq : (box36653_9_gram365_left.bind (run row36653Orientation.signs 8 0xa0523260a28560528210321065a831808150)) = box36653_9_gram366_run0 := by decide +kernel

private def box36653_9_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram366_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_9_gram366_run8 : Option (Grid 11) := box36653_9_gram366_run8Rows.map Grid.ofRows
private theorem box36653_9_gram366_run8_eq : (box36653_9_gram366_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_9_gram366_run8 := by decide +kernel

private theorem box36653_9_gram366_run : box36653_9_gram365_left.bind (run row36653Orientation.signs 9 0xa0523260a28560528210321065a831808150) = box36653_9_gram366_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa0523260a28560528210321065a831808150 box36653_9_gram366_run0_eq (box36653_9_gram366_run8_eq)

private def box36653_9_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram366_run8 0 0 0 5 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram366_left : Option (Grid 11) := box36653_9_gram366_leftRows.map Grid.ofRows
private theorem box36653_9_gram366_left_eq : splitChild? row36653Orientation.signs box36653_9_gram366_run8 0 0 0 5 (110497207829156) false = box36653_9_gram366_left := by decide +kernel

private def box36653_9_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram366_run8 0 0 0 5 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram366_right : Option (Grid 11) := box36653_9_gram366_rightRows.map Grid.ofRows
private theorem box36653_9_gram366_right_eq : splitChild? row36653Orientation.signs box36653_9_gram366_run8 0 0 0 5 (110497207829156) true = box36653_9_gram366_right := by decide +kernel

private def box36653_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram366_left.bind (run row36653Orientation.signs 8 0xa06360a2a682a321a250a120821080a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_9_gram367_run0 : Option (Grid 11) := box36653_9_gram367_run0Rows.map Grid.ofRows
private theorem box36653_9_gram367_run0_eq : (box36653_9_gram366_left.bind (run row36653Orientation.signs 8 0xa06360a2a682a321a250a120821080a5a085a083a321318081502150)) = box36653_9_gram367_run0 := by decide +kernel

private def box36653_9_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram367_run0.bind (run row36653Orientation.signs 6 0xa06360a2a682a321a250a120))).map Grid.toRows)
private def box36653_9_gram367_run8 : Option (Grid 11) := box36653_9_gram367_run8Rows.map Grid.ofRows
private theorem box36653_9_gram367_run8_eq : (box36653_9_gram367_run0.bind (run row36653Orientation.signs 6 0xa06360a2a682a321a250a120)) = box36653_9_gram367_run8 := by decide +kernel

private theorem box36653_9_gram367_run : box36653_9_gram366_left.bind (run row36653Orientation.signs 14 0xa06360a2a682a321a250a120821080a5a085a083a321318081502150) = box36653_9_gram367_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa06360a2a682a321a250a120821080a5a085a083a321318081502150 box36653_9_gram367_run0_eq (box36653_9_gram367_run8_eq)

def box36653_9_gram367 : Tree 11 := .close 14 0xa06360a2a682a321a250a120821080a5a085a083a321318081502150
private theorem box36653_9_gram367_checked : box36653_9_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram366_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram367_run (by decide +kernel)

private def box36653_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram366_right.bind (run row36653Orientation.signs 8 0xa083a321a1203210a085318081502150))).map Grid.toRows)
private def box36653_9_gram368_run0 : Option (Grid 11) := box36653_9_gram368_run0Rows.map Grid.ofRows
private theorem box36653_9_gram368_run0_eq : (box36653_9_gram366_right.bind (run row36653Orientation.signs 8 0xa083a321a1203210a085318081502150)) = box36653_9_gram368_run0 := by decide +kernel

private theorem box36653_9_gram368_run : box36653_9_gram366_right.bind (run row36653Orientation.signs 8 0xa083a321a1203210a085318081502150) = box36653_9_gram368_run0 :=
  box36653_9_gram368_run0_eq

def box36653_9_gram368 : Tree 11 := .close 8 0xa083a321a1203210a085318081502150
private theorem box36653_9_gram368_checked : box36653_9_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram366_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram368_run (by decide +kernel)

def box36653_9_gram366 : Tree 11 := .split 9 0xa0523260a28560528210321065a831808150 0 5 (110497207829156) box36653_9_gram367 box36653_9_gram368
private theorem box36653_9_gram366_checked : box36653_9_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram366_run box36653_9_gram366_left_eq box36653_9_gram366_right_eq box36653_9_gram367_checked box36653_9_gram368_checked

private def box36653_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram365_right.bind (run row36653Orientation.signs 2 0x821053a8))).map Grid.toRows)
private def box36653_9_gram369_run0 : Option (Grid 11) := box36653_9_gram369_run0Rows.map Grid.ofRows
private theorem box36653_9_gram369_run0_eq : (box36653_9_gram365_right.bind (run row36653Orientation.signs 2 0x821053a8)) = box36653_9_gram369_run0 := by decide +kernel

private theorem box36653_9_gram369_run : box36653_9_gram365_right.bind (run row36653Orientation.signs 2 0x821053a8) = box36653_9_gram369_run0 :=
  box36653_9_gram369_run0_eq

private def box36653_9_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram369_run0 0 0 0 5 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram369_left : Option (Grid 11) := box36653_9_gram369_leftRows.map Grid.ofRows
private theorem box36653_9_gram369_left_eq : splitChild? row36653Orientation.signs box36653_9_gram369_run0 0 0 0 5 (110497207829156) false = box36653_9_gram369_left := by decide +kernel

private def box36653_9_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram369_run0 0 0 0 5 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram369_right : Option (Grid 11) := box36653_9_gram369_rightRows.map Grid.ofRows
private theorem box36653_9_gram369_right_eq : splitChild? row36653Orientation.signs box36653_9_gram369_run0 0 0 0 5 (110497207829156) true = box36653_9_gram369_right := by decide +kernel

private def box36653_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram369_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310))).map Grid.toRows)
private def box36653_9_gram370_run0 : Option (Grid 11) := box36653_9_gram370_run0Rows.map Grid.ofRows
private theorem box36653_9_gram370_run0_eq : (box36653_9_gram369_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310)) = box36653_9_gram370_run0 := by decide +kernel

private theorem box36653_9_gram370_run : box36653_9_gram369_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310) = box36653_9_gram370_run0 :=
  box36653_9_gram370_run0_eq

def box36653_9_gram370 : Tree 11 := .close 4 0x53a8a38553805310
private theorem box36653_9_gram370_checked : box36653_9_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram369_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram370_run (by decide +kernel)

private def box36653_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram369_right.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285a1856582408142513180825081502150))).map Grid.toRows)
private def box36653_9_gram371_run0 : Option (Grid 11) := box36653_9_gram371_run0Rows.map Grid.ofRows
private theorem box36653_9_gram371_run0_eq : (box36653_9_gram369_right.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285a1856582408142513180825081502150)) = box36653_9_gram371_run0 := by decide +kernel

private def box36653_9_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram371_run0.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285))).map Grid.toRows)
private def box36653_9_gram371_run8 : Option (Grid 11) := box36653_9_gram371_run8Rows.map Grid.ofRows
private theorem box36653_9_gram371_run8_eq : (box36653_9_gram371_run0.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285)) = box36653_9_gram371_run8 := by decide +kernel

private def box36653_9_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram371_run8.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a321))).map Grid.toRows)
private def box36653_9_gram371_run16 : Option (Grid 11) := box36653_9_gram371_run16Rows.map Grid.ofRows
private theorem box36653_9_gram371_run16_eq : (box36653_9_gram371_run8.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a321)) = box36653_9_gram371_run16 := by decide +kernel

private def box36653_9_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram371_run16.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a8))).map Grid.toRows)
private def box36653_9_gram371_run24 : Option (Grid 11) := box36653_9_gram371_run24Rows.map Grid.ofRows
private theorem box36653_9_gram371_run24_eq : (box36653_9_gram371_run16.bind (run row36653Orientation.signs 8 0xa085a065a083508380536052a3426531318081508530612053a8)) = box36653_9_gram371_run24 := by decide +kernel

private def box36653_9_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram371_run24.bind (run row36653Orientation.signs 5 0xa085a065a08350838053))).map Grid.toRows)
private def box36653_9_gram371_run32 : Option (Grid 11) := box36653_9_gram371_run32Rows.map Grid.ofRows
private theorem box36653_9_gram371_run32_eq : (box36653_9_gram371_run24.bind (run row36653Orientation.signs 5 0xa085a065a08350838053)) = box36653_9_gram371_run32 := by decide +kernel

private theorem box36653_9_gram371_run : box36653_9_gram369_right.bind (run row36653Orientation.signs 37 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285a1856582408142513180825081502150) = box36653_9_gram371_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285a1856582408142513180825081502150 box36653_9_gram371_run0_eq (run_from_eq row36653Orientation.signs 8 21 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285 box36653_9_gram371_run8_eq (run_from_eq row36653Orientation.signs 8 13 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a321 box36653_9_gram371_run16_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a065a083508380536052a3426531318081508530612053a8 box36653_9_gram371_run24_eq (box36653_9_gram371_run32_eq))))

def box36653_9_gram371 : Tree 11 := .close 37 0xa085a065a083508380536052a3426531318081508530612053a860a84286a6856184a364a0836582a3215380438053108210321064a8a685a285a1856582408142513180825081502150
private theorem box36653_9_gram371_checked : box36653_9_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram369_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram371_run (by decide +kernel)

def box36653_9_gram369 : Tree 11 := .split 2 0x821053a8 0 5 (110497207829156) box36653_9_gram370 box36653_9_gram371
private theorem box36653_9_gram369_checked : box36653_9_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram365_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram369_run box36653_9_gram369_left_eq box36653_9_gram369_right_eq box36653_9_gram370_checked box36653_9_gram371_checked

def box36653_9_gram365 : Tree 11 := .split 2 0x31808150 5 8 (-123071375937893) box36653_9_gram366 box36653_9_gram369
private theorem box36653_9_gram365_checked : box36653_9_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram364_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram365_run box36653_9_gram365_left_eq box36653_9_gram365_right_eq box36653_9_gram366_checked box36653_9_gram369_checked

private theorem box36653_9_gram372_run : box36653_9_gram364_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram364_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram364_right

private def box36653_9_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram364_right 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram372_left : Option (Grid 11) := box36653_9_gram372_leftRows.map Grid.ofRows
private theorem box36653_9_gram372_left_eq : splitChild? row36653Orientation.signs box36653_9_gram364_right 0 0 5 8 (-123071375937893) false = box36653_9_gram372_left := by decide +kernel

private def box36653_9_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram364_right 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram372_right : Option (Grid 11) := box36653_9_gram372_rightRows.map Grid.ofRows
private theorem box36653_9_gram372_right_eq : splitChild? row36653Orientation.signs box36653_9_gram364_right 0 0 5 8 (-123071375937893) true = box36653_9_gram372_right := by decide +kernel

private def box36653_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram372_left.bind (run row36653Orientation.signs 8 0x536032606052a28565825310821054a831808150))).map Grid.toRows)
private def box36653_9_gram373_run0 : Option (Grid 11) := box36653_9_gram373_run0Rows.map Grid.ofRows
private theorem box36653_9_gram373_run0_eq : (box36653_9_gram372_left.bind (run row36653Orientation.signs 8 0x536032606052a28565825310821054a831808150)) = box36653_9_gram373_run0 := by decide +kernel

private def box36653_9_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram373_run0.bind (run row36653Orientation.signs 2 0x53603260))).map Grid.toRows)
private def box36653_9_gram373_run8 : Option (Grid 11) := box36653_9_gram373_run8Rows.map Grid.ofRows
private theorem box36653_9_gram373_run8_eq : (box36653_9_gram373_run0.bind (run row36653Orientation.signs 2 0x53603260)) = box36653_9_gram373_run8 := by decide +kernel

private theorem box36653_9_gram373_run : box36653_9_gram372_left.bind (run row36653Orientation.signs 10 0x536032606052a28565825310821054a831808150) = box36653_9_gram373_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x536032606052a28565825310821054a831808150 box36653_9_gram373_run0_eq (box36653_9_gram373_run8_eq)

private def box36653_9_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram373_run8 0 0 0 5 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram373_left : Option (Grid 11) := box36653_9_gram373_leftRows.map Grid.ofRows
private theorem box36653_9_gram373_left_eq : splitChild? row36653Orientation.signs box36653_9_gram373_run8 0 0 0 5 (110497207829156) false = box36653_9_gram373_left := by decide +kernel

private def box36653_9_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram373_run8 0 0 0 5 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram373_right : Option (Grid 11) := box36653_9_gram373_rightRows.map Grid.ofRows
private theorem box36653_9_gram373_right_eq : splitChild? row36653Orientation.signs box36653_9_gram373_run8 0 0 0 5 (110497207829156) true = box36653_9_gram373_right := by decide +kernel

private def box36653_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram373_left.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a32143803150a12053a8a2854085a083a052a321538031805360825081502150))).map Grid.toRows)
private def box36653_9_gram374_run0 : Option (Grid 11) := box36653_9_gram374_run0Rows.map Grid.ofRows
private theorem box36653_9_gram374_run0_eq : (box36653_9_gram373_left.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a32143803150a12053a8a2854085a083a052a321538031805360825081502150)) = box36653_9_gram374_run0 := by decide +kernel

private def box36653_9_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram374_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a32143803150a12053a8a2854085a083))).map Grid.toRows)
private def box36653_9_gram374_run8 : Option (Grid 11) := box36653_9_gram374_run8Rows.map Grid.ofRows
private theorem box36653_9_gram374_run8_eq : (box36653_9_gram374_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a32143803150a12053a8a2854085a083)) = box36653_9_gram374_run8 := by decide +kernel

private def box36653_9_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram374_run8.bind (run row36653Orientation.signs 5 0xa085a054a083a3515431))).map Grid.toRows)
private def box36653_9_gram374_run16 : Option (Grid 11) := box36653_9_gram374_run16Rows.map Grid.ofRows
private theorem box36653_9_gram374_run16_eq : (box36653_9_gram374_run8.bind (run row36653Orientation.signs 5 0xa085a054a083a3515431)) = box36653_9_gram374_run16 := by decide +kernel

private theorem box36653_9_gram374_run : box36653_9_gram373_left.bind (run row36653Orientation.signs 21 0xa085a054a083a3515431a32143803150a12053a8a2854085a083a052a321538031805360825081502150) = box36653_9_gram374_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa085a054a083a3515431a32143803150a12053a8a2854085a083a052a321538031805360825081502150 box36653_9_gram374_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a054a083a3515431a32143803150a12053a8a2854085a083 box36653_9_gram374_run8_eq (box36653_9_gram374_run16_eq))

def box36653_9_gram374 : Tree 11 := .close 21 0xa085a054a083a3515431a32143803150a12053a8a2854085a083a052a321538031805360825081502150
private theorem box36653_9_gram374_checked : box36653_9_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram373_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram374_run (by decide +kernel)

private def box36653_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram373_right.bind (run row36653Orientation.signs 8 0x325053a832a8a35454314380315053a840854051a321318081502150))).map Grid.toRows)
private def box36653_9_gram375_run0 : Option (Grid 11) := box36653_9_gram375_run0Rows.map Grid.ofRows
private theorem box36653_9_gram375_run0_eq : (box36653_9_gram373_right.bind (run row36653Orientation.signs 8 0x325053a832a8a35454314380315053a840854051a321318081502150)) = box36653_9_gram375_run0 := by decide +kernel

private def box36653_9_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram375_run0.bind (run row36653Orientation.signs 6 0x325053a832a8a35454314380))).map Grid.toRows)
private def box36653_9_gram375_run8 : Option (Grid 11) := box36653_9_gram375_run8Rows.map Grid.ofRows
private theorem box36653_9_gram375_run8_eq : (box36653_9_gram375_run0.bind (run row36653Orientation.signs 6 0x325053a832a8a35454314380)) = box36653_9_gram375_run8 := by decide +kernel

private theorem box36653_9_gram375_run : box36653_9_gram373_right.bind (run row36653Orientation.signs 14 0x325053a832a8a35454314380315053a840854051a321318081502150) = box36653_9_gram375_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x325053a832a8a35454314380315053a840854051a321318081502150 box36653_9_gram375_run0_eq (box36653_9_gram375_run8_eq)

def box36653_9_gram375 : Tree 11 := .close 14 0x325053a832a8a35454314380315053a840854051a321318081502150
private theorem box36653_9_gram375_checked : box36653_9_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram373_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram375_run (by decide +kernel)

def box36653_9_gram373 : Tree 11 := .split 10 0x536032606052a28565825310821054a831808150 0 5 (110497207829156) box36653_9_gram374 box36653_9_gram375
private theorem box36653_9_gram373_checked : box36653_9_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram372_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram373_run box36653_9_gram373_left_eq box36653_9_gram373_right_eq box36653_9_gram374_checked box36653_9_gram375_checked

private def box36653_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram372_right.bind (run row36653Orientation.signs 5 0xa2858210a18531808150))).map Grid.toRows)
private def box36653_9_gram376_run0 : Option (Grid 11) := box36653_9_gram376_run0Rows.map Grid.ofRows
private theorem box36653_9_gram376_run0_eq : (box36653_9_gram372_right.bind (run row36653Orientation.signs 5 0xa2858210a18531808150)) = box36653_9_gram376_run0 := by decide +kernel

private theorem box36653_9_gram376_run : box36653_9_gram372_right.bind (run row36653Orientation.signs 5 0xa2858210a18531808150) = box36653_9_gram376_run0 :=
  box36653_9_gram376_run0_eq

private def box36653_9_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram376_run0 0 0 0 5 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram376_left : Option (Grid 11) := box36653_9_gram376_leftRows.map Grid.ofRows
private theorem box36653_9_gram376_left_eq : splitChild? row36653Orientation.signs box36653_9_gram376_run0 0 0 0 5 (110497207829156) false = box36653_9_gram376_left := by decide +kernel

private def box36653_9_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram376_run0 0 0 0 5 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram376_right : Option (Grid 11) := box36653_9_gram376_rightRows.map Grid.ofRows
private theorem box36653_9_gram376_right_eq : splitChild? row36653Orientation.signs box36653_9_gram376_run0 0 0 0 5 (110497207829156) true = box36653_9_gram376_right := by decide +kernel

private def box36653_9_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram376_left.bind (run row36653Orientation.signs 8 0x835053a8a32153803180815021505310))).map Grid.toRows)
private def box36653_9_gram377_run0 : Option (Grid 11) := box36653_9_gram377_run0Rows.map Grid.ofRows
private theorem box36653_9_gram377_run0_eq : (box36653_9_gram376_left.bind (run row36653Orientation.signs 8 0x835053a8a32153803180815021505310)) = box36653_9_gram377_run0 := by decide +kernel

private theorem box36653_9_gram377_run : box36653_9_gram376_left.bind (run row36653Orientation.signs 8 0x835053a8a32153803180815021505310) = box36653_9_gram377_run0 :=
  box36653_9_gram377_run0_eq

def box36653_9_gram377 : Tree 11 := .close 8 0x835053a8a32153803180815021505310
private theorem box36653_9_gram377_checked : box36653_9_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram376_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram377_run (by decide +kernel)

private def box36653_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram376_right.bind (run row36653Orientation.signs 8 0xa085a054a08380535431a3215380438031505320321053a8a1854051a321318081502150))).map Grid.toRows)
private def box36653_9_gram378_run0 : Option (Grid 11) := box36653_9_gram378_run0Rows.map Grid.ofRows
private theorem box36653_9_gram378_run0_eq : (box36653_9_gram376_right.bind (run row36653Orientation.signs 8 0xa085a054a08380535431a3215380438031505320321053a8a1854051a321318081502150)) = box36653_9_gram378_run0 := by decide +kernel

private def box36653_9_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram378_run0.bind (run row36653Orientation.signs 8 0xa085a054a08380535431a3215380438031505320))).map Grid.toRows)
private def box36653_9_gram378_run8 : Option (Grid 11) := box36653_9_gram378_run8Rows.map Grid.ofRows
private theorem box36653_9_gram378_run8_eq : (box36653_9_gram378_run0.bind (run row36653Orientation.signs 8 0xa085a054a08380535431a3215380438031505320)) = box36653_9_gram378_run8 := by decide +kernel

private def box36653_9_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram378_run8.bind (run row36653Orientation.signs 2 0xa085a054))).map Grid.toRows)
private def box36653_9_gram378_run16 : Option (Grid 11) := box36653_9_gram378_run16Rows.map Grid.ofRows
private theorem box36653_9_gram378_run16_eq : (box36653_9_gram378_run8.bind (run row36653Orientation.signs 2 0xa085a054)) = box36653_9_gram378_run16 := by decide +kernel

private theorem box36653_9_gram378_run : box36653_9_gram376_right.bind (run row36653Orientation.signs 18 0xa085a054a08380535431a3215380438031505320321053a8a1854051a321318081502150) = box36653_9_gram378_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a054a08380535431a3215380438031505320321053a8a1854051a321318081502150 box36653_9_gram378_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a054a08380535431a3215380438031505320 box36653_9_gram378_run8_eq (box36653_9_gram378_run16_eq))

def box36653_9_gram378 : Tree 11 := .close 18 0xa085a054a08380535431a3215380438031505320321053a8a1854051a321318081502150
private theorem box36653_9_gram378_checked : box36653_9_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram376_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram378_run (by decide +kernel)

def box36653_9_gram376 : Tree 11 := .split 5 0xa2858210a18531808150 0 5 (110497207829156) box36653_9_gram377 box36653_9_gram378
private theorem box36653_9_gram376_checked : box36653_9_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram372_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram376_run box36653_9_gram376_left_eq box36653_9_gram376_right_eq box36653_9_gram377_checked box36653_9_gram378_checked

def box36653_9_gram372 : Tree 11 := .split 0 0x0 5 8 (-123071375937893) box36653_9_gram373 box36653_9_gram376
private theorem box36653_9_gram372_checked : box36653_9_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram364_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram372_run box36653_9_gram372_left_eq box36653_9_gram372_right_eq box36653_9_gram373_checked box36653_9_gram376_checked

def box36653_9_gram364 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram365 box36653_9_gram372
private theorem box36653_9_gram364_checked : box36653_9_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram363_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram364_run box36653_9_gram364_left_eq box36653_9_gram364_right_eq box36653_9_gram365_checked box36653_9_gram372_checked

private def box36653_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram363_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram379_run0 : Option (Grid 11) := box36653_9_gram379_run0Rows.map Grid.ofRows
private theorem box36653_9_gram379_run0_eq : (box36653_9_gram363_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram379_run0 := by decide +kernel

private theorem box36653_9_gram379_run : box36653_9_gram363_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram379_run0 :=
  box36653_9_gram379_run0_eq

private def box36653_9_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram379_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram379_left : Option (Grid 11) := box36653_9_gram379_leftRows.map Grid.ofRows
private theorem box36653_9_gram379_left_eq : splitChild? row36653Orientation.signs box36653_9_gram379_run0 0 0 0 8 (123071375937892) false = box36653_9_gram379_left := by decide +kernel

private def box36653_9_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram379_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram379_right : Option (Grid 11) := box36653_9_gram379_rightRows.map Grid.ofRows
private theorem box36653_9_gram379_right_eq : splitChild? row36653Orientation.signs box36653_9_gram379_run0 0 0 0 8 (123071375937892) true = box36653_9_gram379_right := by decide +kernel

private def box36653_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram379_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_9_gram380_run0 : Option (Grid 11) := box36653_9_gram380_run0Rows.map Grid.ofRows
private theorem box36653_9_gram380_run0_eq : (box36653_9_gram379_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_9_gram380_run0 := by decide +kernel

private theorem box36653_9_gram380_run : box36653_9_gram379_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_9_gram380_run0 :=
  box36653_9_gram380_run0_eq

private def box36653_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram380_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram380_left : Option (Grid 11) := box36653_9_gram380_leftRows.map Grid.ofRows
private theorem box36653_9_gram380_left_eq : splitChild? row36653Orientation.signs box36653_9_gram380_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram380_left := by decide +kernel

private def box36653_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram380_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram380_right : Option (Grid 11) := box36653_9_gram380_rightRows.map Grid.ofRows
private theorem box36653_9_gram380_right_eq : splitChild? row36653Orientation.signs box36653_9_gram380_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram380_right := by decide +kernel

private def box36653_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram380_left.bind (run row36653Orientation.signs 8 0x64a0a083a05232606120a685a285a3846052438065a8408561848150))).map Grid.toRows)
private def box36653_9_gram381_run0 : Option (Grid 11) := box36653_9_gram381_run0Rows.map Grid.ofRows
private theorem box36653_9_gram381_run0_eq : (box36653_9_gram380_left.bind (run row36653Orientation.signs 8 0x64a0a083a05232606120a685a285a3846052438065a8408561848150)) = box36653_9_gram381_run0 := by decide +kernel

private def box36653_9_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram381_run0.bind (run row36653Orientation.signs 6 0x64a0a083a05232606120a685))).map Grid.toRows)
private def box36653_9_gram381_run8 : Option (Grid 11) := box36653_9_gram381_run8Rows.map Grid.ofRows
private theorem box36653_9_gram381_run8_eq : (box36653_9_gram381_run0.bind (run row36653Orientation.signs 6 0x64a0a083a05232606120a685)) = box36653_9_gram381_run8 := by decide +kernel

private theorem box36653_9_gram381_run : box36653_9_gram380_left.bind (run row36653Orientation.signs 14 0x64a0a083a05232606120a685a285a3846052438065a8408561848150) = box36653_9_gram381_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x64a0a083a05232606120a685a285a3846052438065a8408561848150 box36653_9_gram381_run0_eq (box36653_9_gram381_run8_eq)

private def box36653_9_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram381_run8 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram381_left : Option (Grid 11) := box36653_9_gram381_leftRows.map Grid.ofRows
private theorem box36653_9_gram381_left_eq : splitChild? row36653Orientation.signs box36653_9_gram381_run8 0 0 0 5 (135645544046627) false = box36653_9_gram381_left := by decide +kernel

private def box36653_9_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram381_run8 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram381_right : Option (Grid 11) := box36653_9_gram381_rightRows.map Grid.ofRows
private theorem box36653_9_gram381_right_eq : splitChild? row36653Orientation.signs box36653_9_gram381_run8 0 0 0 5 (135645544046627) true = box36653_9_gram381_right := by decide +kernel

private def box36653_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram381_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a3425320421032104286a285408564313180825081502150))).map Grid.toRows)
private def box36653_9_gram382_run0 : Option (Grid 11) := box36653_9_gram382_run0Rows.map Grid.ofRows
private theorem box36653_9_gram382_run0_eq : (box36653_9_gram381_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a3425320421032104286a285408564313180825081502150)) = box36653_9_gram382_run0 := by decide +kernel

private def box36653_9_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram382_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a342532042103210))).map Grid.toRows)
private def box36653_9_gram382_run8 : Option (Grid 11) := box36653_9_gram382_run8Rows.map Grid.ofRows
private theorem box36653_9_gram382_run8_eq : (box36653_9_gram382_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a342532042103210)) = box36653_9_gram382_run8 := by decide +kernel

private theorem box36653_9_gram382_run : box36653_9_gram381_left.bind (run row36653Orientation.signs 16 0x53213250315053a8a3425320421032104286a285408564313180825081502150) = box36653_9_gram382_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53213250315053a8a3425320421032104286a285408564313180825081502150 box36653_9_gram382_run0_eq (box36653_9_gram382_run8_eq)

def box36653_9_gram382 : Tree 11 := .close 16 0x53213250315053a8a3425320421032104286a285408564313180825081502150
private theorem box36653_9_gram382_checked : box36653_9_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram381_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram382_run (by decide +kernel)

private def box36653_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram381_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360326065205320a05460524051658054803180))).map Grid.toRows)
private def box36653_9_gram383_run0 : Option (Grid 11) := box36653_9_gram383_run0Rows.map Grid.ofRows
private theorem box36653_9_gram383_run0_eq : (box36653_9_gram381_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360326065205320a05460524051658054803180)) = box36653_9_gram383_run0 := by decide +kernel

private def box36653_9_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram383_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a36053603260))).map Grid.toRows)
private def box36653_9_gram383_run8 : Option (Grid 11) := box36653_9_gram383_run8Rows.map Grid.ofRows
private theorem box36653_9_gram383_run8_eq : (box36653_9_gram383_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a36053603260)) = box36653_9_gram383_run8 := by decide +kernel

private theorem box36653_9_gram383_run : box36653_9_gram381_right.bind (run row36653Orientation.signs 15 0x53213250315053a8a3605360326065205320a05460524051658054803180) = box36653_9_gram383_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53213250315053a8a3605360326065205320a05460524051658054803180 box36653_9_gram383_run0_eq (box36653_9_gram383_run8_eq)

def box36653_9_gram383 : Tree 11 := .close 15 0x53213250315053a8a3605360326065205320a05460524051658054803180
private theorem box36653_9_gram383_checked : box36653_9_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram381_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram383_run (by decide +kernel)

def box36653_9_gram381 : Tree 11 := .split 14 0x64a0a083a05232606120a685a285a3846052438065a8408561848150 0 5 (135645544046627) box36653_9_gram382 box36653_9_gram383
private theorem box36653_9_gram381_checked : box36653_9_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram380_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram381_run box36653_9_gram381_left_eq box36653_9_gram381_right_eq box36653_9_gram382_checked box36653_9_gram383_checked

private def box36653_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram380_right.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_9_gram384_run0 : Option (Grid 11) := box36653_9_gram384_run0Rows.map Grid.ofRows
private theorem box36653_9_gram384_run0_eq : (box36653_9_gram380_right.bind (run row36653Orientation.signs 1 0x4251)) = box36653_9_gram384_run0 := by decide +kernel

private theorem box36653_9_gram384_run : box36653_9_gram380_right.bind (run row36653Orientation.signs 1 0x4251) = box36653_9_gram384_run0 :=
  box36653_9_gram384_run0_eq

private def box36653_9_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram384_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram384_left : Option (Grid 11) := box36653_9_gram384_leftRows.map Grid.ofRows
private theorem box36653_9_gram384_left_eq : splitChild? row36653Orientation.signs box36653_9_gram384_run0 0 0 0 5 (135645544046627) false = box36653_9_gram384_left := by decide +kernel

private def box36653_9_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram384_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram384_right : Option (Grid 11) := box36653_9_gram384_rightRows.map Grid.ofRows
private theorem box36653_9_gram384_right_eq : splitChild? row36653Orientation.signs box36653_9_gram384_run0 0 0 0 5 (135645544046627) true = box36653_9_gram384_right := by decide +kernel

private def box36653_9_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram384_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285658282103210a1853180825081502150))).map Grid.toRows)
private def box36653_9_gram385_run0 : Option (Grid 11) := box36653_9_gram385_run0Rows.map Grid.ofRows
private theorem box36653_9_gram385_run0_eq : (box36653_9_gram384_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285658282103210a1853180825081502150)) = box36653_9_gram385_run0 := by decide +kernel

private def box36653_9_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram385_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285))).map Grid.toRows)
private def box36653_9_gram385_run8 : Option (Grid 11) := box36653_9_gram385_run8Rows.map Grid.ofRows
private theorem box36653_9_gram385_run8_eq : (box36653_9_gram385_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285)) = box36653_9_gram385_run8 := by decide +kernel

private def box36653_9_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram385_run8.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231))).map Grid.toRows)
private def box36653_9_gram385_run16 : Option (Grid 11) := box36653_9_gram385_run16Rows.map Grid.ofRows
private theorem box36653_9_gram385_run16_eq : (box36653_9_gram385_run8.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a051a1204286a083a34264314231)) = box36653_9_gram385_run16 := by decide +kernel

private def box36653_9_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram385_run16.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_9_gram385_run24 : Option (Grid 11) := box36653_9_gram385_run24Rows.map Grid.ofRows
private theorem box36653_9_gram385_run24_eq : (box36653_9_gram385_run16.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_9_gram385_run24 := by decide +kernel

private theorem box36653_9_gram385_run : box36653_9_gram384_left.bind (run row36653Orientation.signs 27 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285658282103210a1853180825081502150) = box36653_9_gram385_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285658282103210a1853180825081502150 box36653_9_gram385_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285 box36653_9_gram385_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a085a083a342a051a1204286a083a34264314231 box36653_9_gram385_run16_eq (box36653_9_gram385_run24_eq)))

def box36653_9_gram385 : Tree 11 := .close 27 0x80a5a085a083a342a051a1204286a083a34264314231612042866184a052603264a8a685a285658282103210a1853180825081502150
private theorem box36653_9_gram385_checked : box36653_9_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram384_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram385_run (by decide +kernel)

private def box36653_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram384_right.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a64360325380438053208210321040513180825081502150))).map Grid.toRows)
private def box36653_9_gram386_run0 : Option (Grid 11) := box36653_9_gram386_run0Rows.map Grid.ofRows
private theorem box36653_9_gram386_run0_eq : (box36653_9_gram384_right.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a64360325380438053208210321040513180825081502150)) = box36653_9_gram386_run0 := by decide +kernel

private def box36653_9_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram386_run0.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a643603253804380))).map Grid.toRows)
private def box36653_9_gram386_run8 : Option (Grid 11) := box36653_9_gram386_run8Rows.map Grid.ofRows
private theorem box36653_9_gram386_run8_eq : (box36653_9_gram386_run0.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a643603253804380)) = box36653_9_gram386_run8 := by decide +kernel

private def box36653_9_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram386_run8.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a8))).map Grid.toRows)
private def box36653_9_gram386_run16 : Option (Grid 11) := box36653_9_gram386_run16Rows.map Grid.ofRows
private theorem box36653_9_gram386_run16_eq : (box36653_9_gram386_run8.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a8)) = box36653_9_gram386_run16 := by decide +kernel

private def box36653_9_gram386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram386_run16.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a3426531643142316120))).map Grid.toRows)
private def box36653_9_gram386_run24 : Option (Grid 11) := box36653_9_gram386_run24Rows.map Grid.ofRows
private theorem box36653_9_gram386_run24_eq : (box36653_9_gram386_run16.bind (run row36653Orientation.signs 8 0x85626531825031508530652053a861846052a3426531643142316120)) = box36653_9_gram386_run24 := by decide +kernel

private def box36653_9_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram386_run24.bind (run row36653Orientation.signs 6 0x856265318250315085306520))).map Grid.toRows)
private def box36653_9_gram386_run32 : Option (Grid 11) := box36653_9_gram386_run32Rows.map Grid.ofRows
private theorem box36653_9_gram386_run32_eq : (box36653_9_gram386_run24.bind (run row36653Orientation.signs 6 0x856265318250315085306520)) = box36653_9_gram386_run32 := by decide +kernel

private theorem box36653_9_gram386_run : box36653_9_gram384_right.bind (run row36653Orientation.signs 38 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a64360325380438053208210321040513180825081502150) = box36653_9_gram386_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a64360325380438053208210321040513180825081502150 box36653_9_gram386_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a643603253804380 box36653_9_gram386_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a8 box36653_9_gram386_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x85626531825031508530652053a861846052a3426531643142316120 box36653_9_gram386_run24_eq (box36653_9_gram386_run32_eq))))

def box36653_9_gram386 : Tree 11 := .close 38 0x85626531825031508530652053a861846052a342653164314231612053a8428661846052a3426431612065a84286a28561846483a64360325380438053208210321040513180825081502150
private theorem box36653_9_gram386_checked : box36653_9_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram384_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram386_run (by decide +kernel)

def box36653_9_gram384 : Tree 11 := .split 1 0x4251 0 5 (135645544046627) box36653_9_gram385 box36653_9_gram386
private theorem box36653_9_gram384_checked : box36653_9_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram380_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram384_run box36653_9_gram384_left_eq box36653_9_gram384_right_eq box36653_9_gram385_checked box36653_9_gram386_checked

def box36653_9_gram380 : Tree 11 := .split 1 0x4380 5 8 (-123071375937893) box36653_9_gram381 box36653_9_gram384
private theorem box36653_9_gram380_checked : box36653_9_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram379_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram380_run box36653_9_gram380_left_eq box36653_9_gram380_right_eq box36653_9_gram381_checked box36653_9_gram384_checked

private def box36653_9_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram379_right.bind (run row36653Orientation.signs 8 0xa083a052605265a8a285a384a643438053108210408331808150))).map Grid.toRows)
private def box36653_9_gram387_run0 : Option (Grid 11) := box36653_9_gram387_run0Rows.map Grid.ofRows
private theorem box36653_9_gram387_run0_eq : (box36653_9_gram379_right.bind (run row36653Orientation.signs 8 0xa083a052605265a8a285a384a643438053108210408331808150)) = box36653_9_gram387_run0 := by decide +kernel

private def box36653_9_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram387_run0.bind (run row36653Orientation.signs 5 0xa083a052605265a8a285))).map Grid.toRows)
private def box36653_9_gram387_run8 : Option (Grid 11) := box36653_9_gram387_run8Rows.map Grid.ofRows
private theorem box36653_9_gram387_run8_eq : (box36653_9_gram387_run0.bind (run row36653Orientation.signs 5 0xa083a052605265a8a285)) = box36653_9_gram387_run8 := by decide +kernel

private theorem box36653_9_gram387_run : box36653_9_gram379_right.bind (run row36653Orientation.signs 13 0xa083a052605265a8a285a384a643438053108210408331808150) = box36653_9_gram387_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a052605265a8a285a384a643438053108210408331808150 box36653_9_gram387_run0_eq (box36653_9_gram387_run8_eq)

private def box36653_9_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram387_run8 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram387_left : Option (Grid 11) := box36653_9_gram387_leftRows.map Grid.ofRows
private theorem box36653_9_gram387_left_eq : splitChild? row36653Orientation.signs box36653_9_gram387_run8 0 0 5 8 (-123071375937893) false = box36653_9_gram387_left := by decide +kernel

private def box36653_9_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram387_run8 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram387_right : Option (Grid 11) := box36653_9_gram387_rightRows.map Grid.ofRows
private theorem box36653_9_gram387_right_eq : splitChild? row36653Orientation.signs box36653_9_gram387_run8 0 0 5 8 (-123071375937893) true = box36653_9_gram387_right := by decide +kernel

private def box36653_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram387_left.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a360536064306520541065a853a8a685408560526580))).map Grid.toRows)
private def box36653_9_gram388_run0 : Option (Grid 11) := box36653_9_gram388_run0Rows.map Grid.ofRows
private theorem box36653_9_gram388_run0_eq : (box36653_9_gram387_left.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a360536064306520541065a853a8a685408560526580)) = box36653_9_gram388_run0 := by decide +kernel

private def box36653_9_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram388_run0.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a36053606430))).map Grid.toRows)
private def box36653_9_gram388_run8 : Option (Grid 11) := box36653_9_gram388_run8Rows.map Grid.ofRows
private theorem box36653_9_gram388_run8_eq : (box36653_9_gram388_run0.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a36053606430)) = box36653_9_gram388_run8 := by decide +kernel

private def box36653_9_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram388_run8.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6))).map Grid.toRows)
private def box36653_9_gram388_run16 : Option (Grid 11) := box36653_9_gram388_run16Rows.map Grid.ofRows
private theorem box36653_9_gram388_run16_eq : (box36653_9_gram388_run8.bind (run row36653Orientation.signs 8 0x6543653254a0a460a6506350435065306520541053a840a6)) = box36653_9_gram388_run16 := by decide +kernel

private def box36653_9_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram388_run16.bind (run row36653Orientation.signs 4 0x6543653254a0a460))).map Grid.toRows)
private def box36653_9_gram388_run24 : Option (Grid 11) := box36653_9_gram388_run24Rows.map Grid.ofRows
private theorem box36653_9_gram388_run24_eq : (box36653_9_gram388_run16.bind (run row36653Orientation.signs 4 0x6543653254a0a460)) = box36653_9_gram388_run24 := by decide +kernel

private theorem box36653_9_gram388_run : box36653_9_gram387_left.bind (run row36653Orientation.signs 28 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a360536064306520541065a853a8a685408560526580) = box36653_9_gram388_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a360536064306520541065a853a8a685408560526580 box36653_9_gram388_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a36053606430 box36653_9_gram388_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6543653254a0a460a6506350435065306520541053a840a6 box36653_9_gram388_run16_eq (box36653_9_gram388_run24_eq)))

def box36653_9_gram388 : Tree 11 := .close 28 0x6543653254a0a460a6506350435065306520541053a840a6a685a354a054a0836052a360536064306520541065a853a8a685408560526580
private theorem box36653_9_gram388_checked : box36653_9_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram387_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram388_run (by decide +kernel)

private def box36653_9_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram387_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram389_run0 : Option (Grid 11) := box36653_9_gram389_run0Rows.map Grid.ofRows
private theorem box36653_9_gram389_run0_eq : (box36653_9_gram387_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram389_run0 := by decide +kernel

private theorem box36653_9_gram389_run : box36653_9_gram387_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram389_run0 :=
  box36653_9_gram389_run0_eq

private def box36653_9_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram389_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram389_left : Option (Grid 11) := box36653_9_gram389_leftRows.map Grid.ofRows
private theorem box36653_9_gram389_left_eq : splitChild? row36653Orientation.signs box36653_9_gram389_run0 0 0 0 5 (135645544046627) false = box36653_9_gram389_left := by decide +kernel

private def box36653_9_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram389_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram389_right : Option (Grid 11) := box36653_9_gram389_rightRows.map Grid.ofRows
private theorem box36653_9_gram389_right_eq : splitChild? row36653Orientation.signs box36653_9_gram389_run0 0 0 0 5 (135645544046627) true = box36653_9_gram389_right := by decide +kernel

private def box36653_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram389_left.bind (run row36653Orientation.signs 8 0x853053a8a35454315380318053608150))).map Grid.toRows)
private def box36653_9_gram390_run0 : Option (Grid 11) := box36653_9_gram390_run0Rows.map Grid.ofRows
private theorem box36653_9_gram390_run0_eq : (box36653_9_gram389_left.bind (run row36653Orientation.signs 8 0x853053a8a35454315380318053608150)) = box36653_9_gram390_run0 := by decide +kernel

private theorem box36653_9_gram390_run : box36653_9_gram389_left.bind (run row36653Orientation.signs 8 0x853053a8a35454315380318053608150) = box36653_9_gram390_run0 :=
  box36653_9_gram390_run0_eq

def box36653_9_gram390 : Tree 11 := .close 8 0x853053a8a35454315380318053608150
private theorem box36653_9_gram390_checked : box36653_9_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram389_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram390_run (by decide +kernel)

private def box36653_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram389_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35443804051543154803180536081506520))).map Grid.toRows)
private def box36653_9_gram391_run0 : Option (Grid 11) := box36653_9_gram391_run0Rows.map Grid.ofRows
private theorem box36653_9_gram391_run0_eq : (box36653_9_gram389_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35443804051543154803180536081506520)) = box36653_9_gram391_run0 := by decide +kernel

private def box36653_9_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram391_run0.bind (run row36653Orientation.signs 5 0x53213250315053a8a354))).map Grid.toRows)
private def box36653_9_gram391_run8 : Option (Grid 11) := box36653_9_gram391_run8Rows.map Grid.ofRows
private theorem box36653_9_gram391_run8_eq : (box36653_9_gram391_run0.bind (run row36653Orientation.signs 5 0x53213250315053a8a354)) = box36653_9_gram391_run8 := by decide +kernel

private theorem box36653_9_gram391_run : box36653_9_gram389_right.bind (run row36653Orientation.signs 13 0x53213250315053a8a35443804051543154803180536081506520) = box36653_9_gram391_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53213250315053a8a35443804051543154803180536081506520 box36653_9_gram391_run0_eq (box36653_9_gram391_run8_eq)

def box36653_9_gram391 : Tree 11 := .close 13 0x53213250315053a8a35443804051543154803180536081506520
private theorem box36653_9_gram391_checked : box36653_9_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram389_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram391_run (by decide +kernel)

def box36653_9_gram389 : Tree 11 := .split 1 0x53a8 0 5 (135645544046627) box36653_9_gram390 box36653_9_gram391
private theorem box36653_9_gram389_checked : box36653_9_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram387_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram389_run box36653_9_gram389_left_eq box36653_9_gram389_right_eq box36653_9_gram390_checked box36653_9_gram391_checked

def box36653_9_gram387 : Tree 11 := .split 13 0xa083a052605265a8a285a384a643438053108210408331808150 5 8 (-123071375937893) box36653_9_gram388 box36653_9_gram389
private theorem box36653_9_gram387_checked : box36653_9_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram379_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram387_run box36653_9_gram387_left_eq box36653_9_gram387_right_eq box36653_9_gram388_checked box36653_9_gram389_checked

def box36653_9_gram379 : Tree 11 := .split 2 0x40512150 0 8 (123071375937892) box36653_9_gram380 box36653_9_gram387
private theorem box36653_9_gram379_checked : box36653_9_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram363_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram379_run box36653_9_gram379_left_eq box36653_9_gram379_right_eq box36653_9_gram380_checked box36653_9_gram387_checked

def box36653_9_gram363 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram364 box36653_9_gram379
private theorem box36653_9_gram363_checked : box36653_9_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram353_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram363_run box36653_9_gram363_left_eq box36653_9_gram363_right_eq box36653_9_gram364_checked box36653_9_gram379_checked

def box36653_9_gram353 : Tree 11 := .split 0 0x0 5 8 (-148219712155364) box36653_9_gram354 box36653_9_gram363
private theorem box36653_9_gram353_checked : box36653_9_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram352_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram353_run box36653_9_gram353_left_eq box36653_9_gram353_right_eq box36653_9_gram354_checked box36653_9_gram363_checked

private def box36653_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram352_right.bind (run row36653Orientation.signs 2 0x40838130))).map Grid.toRows)
private def box36653_9_gram392_run0 : Option (Grid 11) := box36653_9_gram392_run0Rows.map Grid.ofRows
private theorem box36653_9_gram392_run0_eq : (box36653_9_gram352_right.bind (run row36653Orientation.signs 2 0x40838130)) = box36653_9_gram392_run0 := by decide +kernel

private theorem box36653_9_gram392_run : box36653_9_gram352_right.bind (run row36653Orientation.signs 2 0x40838130) = box36653_9_gram392_run0 :=
  box36653_9_gram392_run0_eq

private def box36653_9_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram392_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram392_left : Option (Grid 11) := box36653_9_gram392_leftRows.map Grid.ofRows
private theorem box36653_9_gram392_left_eq : splitChild? row36653Orientation.signs box36653_9_gram392_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram392_left := by decide +kernel

private def box36653_9_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram392_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram392_right : Option (Grid 11) := box36653_9_gram392_rightRows.map Grid.ofRows
private theorem box36653_9_gram392_right_eq : splitChild? row36653Orientation.signs box36653_9_gram392_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram392_right := by decide +kernel

private def box36653_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram392_left.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a08682a5a685408553626152605265808150))).map Grid.toRows)
private def box36653_9_gram393_run0 : Option (Grid 11) := box36653_9_gram393_run0Rows.map Grid.ofRows
private theorem box36653_9_gram393_run0_eq : (box36653_9_gram392_left.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a08682a5a685408553626152605265808150)) = box36653_9_gram393_run0 := by decide +kernel

private def box36653_9_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run0.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a086))).map Grid.toRows)
private def box36653_9_gram393_run8 : Option (Grid 11) := box36653_9_gram393_run8Rows.map Grid.ofRows
private theorem box36653_9_gram393_run8_eq : (box36653_9_gram393_run0.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a086)) = box36653_9_gram393_run8 := by decide +kernel

private def box36653_9_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run8.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a28561846052))).map Grid.toRows)
private def box36653_9_gram393_run16 : Option (Grid 11) := box36653_9_gram393_run16Rows.map Grid.ofRows
private theorem box36653_9_gram393_run16_eq : (box36653_9_gram393_run8.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a28561846052)) = box36653_9_gram393_run16 := by decide +kernel

private def box36653_9_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run16.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a342))).map Grid.toRows)
private def box36653_9_gram393_run24 : Option (Grid 11) := box36653_9_gram393_run24Rows.map Grid.ofRows
private theorem box36653_9_gram393_run24_eq : (box36653_9_gram393_run16.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a342)) = box36653_9_gram393_run24 := by decide +kernel

private def box36653_9_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run24.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286))).map Grid.toRows)
private def box36653_9_gram393_run32 : Option (Grid 11) := box36653_9_gram393_run32Rows.map Grid.ofRows
private theorem box36653_9_gram393_run32_eq : (box36653_9_gram393_run24.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286)) = box36653_9_gram393_run32 := by decide +kernel

private def box36653_9_gram393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run32.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a360))).map Grid.toRows)
private def box36653_9_gram393_run40 : Option (Grid 11) := box36653_9_gram393_run40Rows.map Grid.ofRows
private theorem box36653_9_gram393_run40_eq : (box36653_9_gram393_run32.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a360)) = box36653_9_gram393_run40 := by decide +kernel

private def box36653_9_gram393_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run40.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354))).map Grid.toRows)
private def box36653_9_gram393_run48 : Option (Grid 11) := box36653_9_gram393_run48Rows.map Grid.ofRows
private theorem box36653_9_gram393_run48_eq : (box36653_9_gram393_run40.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354)) = box36653_9_gram393_run48 := by decide +kernel

private def box36653_9_gram393_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run48.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230))).map Grid.toRows)
private def box36653_9_gram393_run56 : Option (Grid 11) := box36653_9_gram393_run56Rows.map Grid.ofRows
private theorem box36653_9_gram393_run56_eq : (box36653_9_gram393_run48.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230)) = box36653_9_gram393_run56 := by decide +kernel

private def box36653_9_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run56.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183))).map Grid.toRows)
private def box36653_9_gram393_run64 : Option (Grid 11) := box36653_9_gram393_run64Rows.map Grid.ofRows
private theorem box36653_9_gram393_run64_eq : (box36653_9_gram393_run56.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183)) = box36653_9_gram393_run64 := by decide +kernel

private def box36653_9_gram393_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run64.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8))).map Grid.toRows)
private def box36653_9_gram393_run72 : Option (Grid 11) := box36653_9_gram393_run72Rows.map Grid.ofRows
private theorem box36653_9_gram393_run72_eq : (box36653_9_gram393_run64.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8)) = box36653_9_gram393_run72 := by decide +kernel

private def box36653_9_gram393_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run72.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a351))).map Grid.toRows)
private def box36653_9_gram393_run80 : Option (Grid 11) := box36653_9_gram393_run80Rows.map Grid.ofRows
private theorem box36653_9_gram393_run80_eq : (box36653_9_gram393_run72.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a351)) = box36653_9_gram393_run80 := by decide +kernel

private def box36653_9_gram393_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run80.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184))).map Grid.toRows)
private def box36653_9_gram393_run88 : Option (Grid 11) := box36653_9_gram393_run88Rows.map Grid.ofRows
private theorem box36653_9_gram393_run88_eq : (box36653_9_gram393_run80.bind (run row36653Orientation.signs 8 0x8351853131608130532032a881a531a553a46184)) = box36653_9_gram393_run88 := by decide +kernel

private def box36653_9_gram393_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram393_run88.bind (run row36653Orientation.signs 2 0x83518531))).map Grid.toRows)
private def box36653_9_gram393_run96 : Option (Grid 11) := box36653_9_gram393_run96Rows.map Grid.ofRows
private theorem box36653_9_gram393_run96_eq : (box36653_9_gram393_run88.bind (run row36653Orientation.signs 2 0x83518531)) = box36653_9_gram393_run96 := by decide +kernel

private theorem box36653_9_gram393_run : box36653_9_gram392_left.bind (run row36653Orientation.signs 98 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a08682a5a685408553626152605265808150) = box36653_9_gram393_run96 :=
  run_from_eq row36653Orientation.signs 8 90 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a08682a5a685408553626152605265808150 box36653_9_gram393_run0_eq (run_from_eq row36653Orientation.signs 8 82 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a086 box36653_9_gram393_run8_eq (run_from_eq row36653Orientation.signs 8 74 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a28561846052 box36653_9_gram393_run16_eq (run_from_eq row36653Orientation.signs 8 66 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a342 box36653_9_gram393_run24_eq (run_from_eq row36653Orientation.signs 8 58 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286 box36653_9_gram393_run32_eq (run_from_eq row36653Orientation.signs 8 50 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a360 box36653_9_gram393_run40_eq (run_from_eq row36653Orientation.signs 8 42 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354 box36653_9_gram393_run48_eq (run_from_eq row36653Orientation.signs 8 34 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230 box36653_9_gram393_run56_eq (run_from_eq row36653Orientation.signs 8 26 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183 box36653_9_gram393_run64_eq (run_from_eq row36653Orientation.signs 8 18 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8 box36653_9_gram393_run72_eq (run_from_eq row36653Orientation.signs 8 10 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a351 box36653_9_gram393_run80_eq (run_from_eq row36653Orientation.signs 8 2 0x8351853131608130532032a881a531a553a46184 box36653_9_gram393_run88_eq (box36653_9_gram393_run96_eq))))))))))))

def box36653_9_gram393 : Tree 11 := .close 98 0x8351853131608130532032a881a531a553a46184a154a18350838153a48260526381a3515431803142a031608230532065a832a8428681a5438553a46184a254a154a183a06381536153a0515431a68031608230532032a84286a685438553a46184a354a254a154a183a063815360525431a3608260326031606520532053a832a84286a6856184a354a254a08381526052a34253608260652064104286a285618460524380652061206410541082104210a08682a5a685408553626152605265808150
private theorem box36653_9_gram393_checked : box36653_9_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram392_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram393_run (by decide +kernel)

private theorem box36653_9_gram394_run : box36653_9_gram392_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram392_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram392_right

private def box36653_9_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram392_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram394_left : Option (Grid 11) := box36653_9_gram394_leftRows.map Grid.ofRows
private theorem box36653_9_gram394_left_eq : splitChild? row36653Orientation.signs box36653_9_gram392_right 0 0 0 5 (123071375937892) false = box36653_9_gram394_left := by decide +kernel

private def box36653_9_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram392_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram394_right : Option (Grid 11) := box36653_9_gram394_rightRows.map Grid.ofRows
private theorem box36653_9_gram394_right_eq : splitChild? row36653Orientation.signs box36653_9_gram392_right 0 0 0 5 (123071375937892) true = box36653_9_gram394_right := by decide +kernel

private def box36653_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram394_left.bind (run row36653Orientation.signs 8 0x53603260605265828210815253208210815282102150))).map Grid.toRows)
private def box36653_9_gram395_run0 : Option (Grid 11) := box36653_9_gram395_run0Rows.map Grid.ofRows
private theorem box36653_9_gram395_run0_eq : (box36653_9_gram394_left.bind (run row36653Orientation.signs 8 0x53603260605265828210815253208210815282102150)) = box36653_9_gram395_run0 := by decide +kernel

private def box36653_9_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram395_run0.bind (run row36653Orientation.signs 3 0x536032606052))).map Grid.toRows)
private def box36653_9_gram395_run8 : Option (Grid 11) := box36653_9_gram395_run8Rows.map Grid.ofRows
private theorem box36653_9_gram395_run8_eq : (box36653_9_gram395_run0.bind (run row36653Orientation.signs 3 0x536032606052)) = box36653_9_gram395_run8 := by decide +kernel

private theorem box36653_9_gram395_run : box36653_9_gram394_left.bind (run row36653Orientation.signs 11 0x53603260605265828210815253208210815282102150) = box36653_9_gram395_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53603260605265828210815253208210815282102150 box36653_9_gram395_run0_eq (box36653_9_gram395_run8_eq)

private def box36653_9_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram395_run8 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram395_left : Option (Grid 11) := box36653_9_gram395_leftRows.map Grid.ofRows
private theorem box36653_9_gram395_left_eq : splitChild? row36653Orientation.signs box36653_9_gram395_run8 0 0 0 8 (173368048372834) false = box36653_9_gram395_left := by decide +kernel

private def box36653_9_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram395_run8 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram395_right : Option (Grid 11) := box36653_9_gram395_rightRows.map Grid.ofRows
private theorem box36653_9_gram395_right_eq : splitChild? row36653Orientation.signs box36653_9_gram395_run8 0 0 0 8 (173368048372834) true = box36653_9_gram395_right := by decide +kernel

private def box36653_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram395_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286a2854083658243808210408343808150))).map Grid.toRows)
private def box36653_9_gram396_run0 : Option (Grid 11) := box36653_9_gram396_run0Rows.map Grid.ofRows
private theorem box36653_9_gram396_run0_eq : (box36653_9_gram395_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286a2854083658243808210408343808150)) = box36653_9_gram396_run0 := by decide +kernel

private def box36653_9_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram396_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286))).map Grid.toRows)
private def box36653_9_gram396_run8 : Option (Grid 11) := box36653_9_gram396_run8Rows.map Grid.ofRows
private theorem box36653_9_gram396_run8_eq : (box36653_9_gram396_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286)) = box36653_9_gram396_run8 := by decide +kernel

private def box36653_9_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram396_run8.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052))).map Grid.toRows)
private def box36653_9_gram396_run16 : Option (Grid 11) := box36653_9_gram396_run16Rows.map Grid.ofRows
private theorem box36653_9_gram396_run16_eq : (box36653_9_gram396_run8.bind (run row36653Orientation.signs 8 0x5032325053a832a8a360a685a0836052)) = box36653_9_gram396_run16 := by decide +kernel

private theorem box36653_9_gram396_run : box36653_9_gram395_left.bind (run row36653Orientation.signs 24 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286a2854083658243808210408343808150) = box36653_9_gram396_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286a2854083658243808210408343808150 box36653_9_gram396_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286 box36653_9_gram396_run8_eq (box36653_9_gram396_run16_eq))

def box36653_9_gram396 : Tree 11 := .close 24 0x5032325053a832a8a360a685a0836052653053a8a0526052a342438042104286a2854083658243808210408343808150
private theorem box36653_9_gram396_checked : box36653_9_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram395_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram396_run (by decide +kernel)

private def box36653_9_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram395_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805410421053a84286a28540858210))).map Grid.toRows)
private def box36653_9_gram397_run0 : Option (Grid 11) := box36653_9_gram397_run0Rows.map Grid.ofRows
private theorem box36653_9_gram397_run0_eq : (box36653_9_gram395_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34243805410421053a84286a28540858210)) = box36653_9_gram397_run0 := by decide +kernel

private def box36653_9_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram397_run0.bind (run row36653Orientation.signs 5 0x532053a832a8a354a342))).map Grid.toRows)
private def box36653_9_gram397_run8 : Option (Grid 11) := box36653_9_gram397_run8Rows.map Grid.ofRows
private theorem box36653_9_gram397_run8_eq : (box36653_9_gram397_run0.bind (run row36653Orientation.signs 5 0x532053a832a8a354a342)) = box36653_9_gram397_run8 := by decide +kernel

private theorem box36653_9_gram397_run : box36653_9_gram395_right.bind (run row36653Orientation.signs 13 0x532053a832a8a354a34243805410421053a84286a28540858210) = box36653_9_gram397_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x532053a832a8a354a34243805410421053a84286a28540858210 box36653_9_gram397_run0_eq (box36653_9_gram397_run8_eq)

def box36653_9_gram397 : Tree 11 := .close 13 0x532053a832a8a354a34243805410421053a84286a28540858210
private theorem box36653_9_gram397_checked : box36653_9_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram395_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram397_run (by decide +kernel)

def box36653_9_gram395 : Tree 11 := .split 11 0x53603260605265828210815253208210815282102150 0 8 (173368048372834) box36653_9_gram396 box36653_9_gram397
private theorem box36653_9_gram395_checked : box36653_9_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram394_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram395_run box36653_9_gram395_left_eq box36653_9_gram395_right_eq box36653_9_gram396_checked box36653_9_gram397_checked

private def box36653_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram394_right.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a15481524380536065206120541082104085605240516580815021505320))).map Grid.toRows)
private def box36653_9_gram398_run0 : Option (Grid 11) := box36653_9_gram398_run0Rows.map Grid.ofRows
private theorem box36653_9_gram398_run0_eq : (box36653_9_gram394_right.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a15481524380536065206120541082104085605240516580815021505320)) = box36653_9_gram398_run0 := by decide +kernel

private def box36653_9_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram398_run0.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a154815243805360652061205410))).map Grid.toRows)
private def box36653_9_gram398_run8 : Option (Grid 11) := box36653_9_gram398_run8Rows.map Grid.ofRows
private theorem box36653_9_gram398_run8_eq : (box36653_9_gram398_run0.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a154815243805360652061205410)) = box36653_9_gram398_run8 := by decide +kernel

private def box36653_9_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram398_run8.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430))).map Grid.toRows)
private def box36653_9_gram398_run16 : Option (Grid 11) := box36653_9_gram398_run16Rows.map Grid.ofRows
private theorem box36653_9_gram398_run16_eq : (box36653_9_gram398_run8.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430)) = box36653_9_gram398_run16 := by decide +kernel

private def box36653_9_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram398_run16.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a354))).map Grid.toRows)
private def box36653_9_gram398_run24 : Option (Grid 11) := box36653_9_gram398_run24Rows.map Grid.ofRows
private theorem box36653_9_gram398_run24_eq : (box36653_9_gram398_run16.bind (run row36653Orientation.signs 8 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a354)) = box36653_9_gram398_run24 := by decide +kernel

private def box36653_9_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram398_run24.bind (run row36653Orientation.signs 8 0x64106184408381536153436181603160635065206120))).map Grid.toRows)
private def box36653_9_gram398_run32 : Option (Grid 11) := box36653_9_gram398_run32Rows.map Grid.ofRows
private theorem box36653_9_gram398_run32_eq : (box36653_9_gram398_run24.bind (run row36653Orientation.signs 8 0x64106184408381536153436181603160635065206120)) = box36653_9_gram398_run32 := by decide +kernel

private def box36653_9_gram398_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram398_run32.bind (run row36653Orientation.signs 3 0x641061844083))).map Grid.toRows)
private def box36653_9_gram398_run40 : Option (Grid 11) := box36653_9_gram398_run40Rows.map Grid.ofRows
private theorem box36653_9_gram398_run40_eq : (box36653_9_gram398_run32.bind (run row36653Orientation.signs 3 0x641061844083)) = box36653_9_gram398_run40 := by decide +kernel

private theorem box36653_9_gram398_run : box36653_9_gram394_right.bind (run row36653Orientation.signs 43 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a15481524380536065206120541082104085605240516580815021505320) = box36653_9_gram398_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a15481524380536065206120541082104085605240516580815021505320 box36653_9_gram398_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a154815243805360652061205410 box36653_9_gram398_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430 box36653_9_gram398_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a354 box36653_9_gram398_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x64106184408381536153436181603160635065206120 box36653_9_gram398_run32_eq (box36653_9_gram398_run40_eq)))))

def box36653_9_gram398 : Tree 11 := .close 43 0x6410618440838153615343618160316063506520612061848153215360523150653053a8a35453a8a36553a8a3213160a28561846430a685a15481524380536065206120541082104085605240516580815021505320
private theorem box36653_9_gram398_checked : box36653_9_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram394_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram398_run (by decide +kernel)

def box36653_9_gram394 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram395 box36653_9_gram398
private theorem box36653_9_gram394_checked : box36653_9_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram392_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram394_run box36653_9_gram394_left_eq box36653_9_gram394_right_eq box36653_9_gram395_checked box36653_9_gram398_checked

def box36653_9_gram392 : Tree 11 := .split 2 0x40838130 5 8 (-148219712155364) box36653_9_gram393 box36653_9_gram394
private theorem box36653_9_gram392_checked : box36653_9_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram352_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram392_run box36653_9_gram392_left_eq box36653_9_gram392_right_eq box36653_9_gram393_checked box36653_9_gram394_checked

def box36653_9_gram352 : Tree 11 := .split 1 0x2150 0 8 (148219712155363) box36653_9_gram353 box36653_9_gram392
theorem box36653_9_gram352_checked : box36653_9_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram351_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram352_run box36653_9_gram352_left_eq box36653_9_gram352_right_eq box36653_9_gram353_checked box36653_9_gram392_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
