module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram397_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram398_run0 : Option (Grid 11) := box36653_10_gram398_run0Rows.map Grid.ofRows
private theorem box36653_10_gram398_run0_eq : (box36653_10_gram397_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram398_run0 := by decide +kernel

private theorem box36653_10_gram398_run : box36653_10_gram397_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram398_run0 :=
  box36653_10_gram398_run0_eq

private def box36653_10_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram398_run0 0 0 0 8 (148844954453673) false).map Grid.toRows)
private def box36653_10_gram398_left : Option (Grid 11) := box36653_10_gram398_leftRows.map Grid.ofRows
private theorem box36653_10_gram398_left_eq : splitChild? row36653Orientation.signs box36653_10_gram398_run0 0 0 0 8 (148844954453673) false = box36653_10_gram398_left := by decide +kernel

private def box36653_10_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram398_run0 0 0 0 8 (148844954453673) true).map Grid.toRows)
private def box36653_10_gram398_right : Option (Grid 11) := box36653_10_gram398_rightRows.map Grid.ofRows
private theorem box36653_10_gram398_right_eq : splitChild? row36653Orientation.signs box36653_10_gram398_run0 0 0 0 8 (148844954453673) true = box36653_10_gram398_right := by decide +kernel

private theorem box36653_10_gram399_run : box36653_10_gram398_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram398_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram398_left

private def box36653_10_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram398_left 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram399_left : Option (Grid 11) := box36653_10_gram399_leftRows.map Grid.ofRows
private theorem box36653_10_gram399_left_eq : splitChild? row36653Orientation.signs box36653_10_gram398_left 0 0 5 8 (-148844954453674) false = box36653_10_gram399_left := by decide +kernel

private def box36653_10_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram398_left 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram399_right : Option (Grid 11) := box36653_10_gram399_rightRows.map Grid.ofRows
private theorem box36653_10_gram399_right_eq : splitChild? row36653Orientation.signs box36653_10_gram398_left 0 0 5 8 (-148844954453674) true = box36653_10_gram399_right := by decide +kernel

private def box36653_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram399_left.bind (run row36653Orientation.signs 4 0xa154326054a882a5))).map Grid.toRows)
private def box36653_10_gram400_run0 : Option (Grid 11) := box36653_10_gram400_run0Rows.map Grid.ofRows
private theorem box36653_10_gram400_run0_eq : (box36653_10_gram399_left.bind (run row36653Orientation.signs 4 0xa154326054a882a5)) = box36653_10_gram400_run0 := by decide +kernel

private theorem box36653_10_gram400_run : box36653_10_gram399_left.bind (run row36653Orientation.signs 4 0xa154326054a882a5) = box36653_10_gram400_run0 :=
  box36653_10_gram400_run0_eq

private def box36653_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram400_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram400_left : Option (Grid 11) := box36653_10_gram400_leftRows.map Grid.ofRows
private theorem box36653_10_gram400_left_eq : splitChild? row36653Orientation.signs box36653_10_gram400_run0 0 0 0 5 (123794306852360) false = box36653_10_gram400_left := by decide +kernel

private def box36653_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram400_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram400_right : Option (Grid 11) := box36653_10_gram400_rightRows.map Grid.ofRows
private theorem box36653_10_gram400_right_eq : splitChild? row36653Orientation.signs box36653_10_gram400_run0 0 0 0 5 (123794306852360) true = box36653_10_gram400_right := by decide +kernel

private def box36653_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram400_left.bind (run row36653Orientation.signs 3 0x408581502150))).map Grid.toRows)
private def box36653_10_gram401_run0 : Option (Grid 11) := box36653_10_gram401_run0Rows.map Grid.ofRows
private theorem box36653_10_gram401_run0_eq : (box36653_10_gram400_left.bind (run row36653Orientation.signs 3 0x408581502150)) = box36653_10_gram401_run0 := by decide +kernel

private theorem box36653_10_gram401_run : box36653_10_gram400_left.bind (run row36653Orientation.signs 3 0x408581502150) = box36653_10_gram401_run0 :=
  box36653_10_gram401_run0_eq

private def box36653_10_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram401_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram401_left : Option (Grid 11) := box36653_10_gram401_leftRows.map Grid.ofRows
private theorem box36653_10_gram401_left_eq : splitChild? row36653Orientation.signs box36653_10_gram401_run0 0 0 0 8 (123794306852360) false = box36653_10_gram401_left := by decide +kernel

private def box36653_10_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram401_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram401_right : Option (Grid 11) := box36653_10_gram401_rightRows.map Grid.ofRows
private theorem box36653_10_gram401_right_eq : splitChild? row36653Orientation.signs box36653_10_gram401_run0 0 0 0 8 (123794306852360) true = box36653_10_gram401_right := by decide +kernel

private def box36653_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram401_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_10_gram402_run0 : Option (Grid 11) := box36653_10_gram402_run0Rows.map Grid.ofRows
private theorem box36653_10_gram402_run0_eq : (box36653_10_gram401_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_10_gram402_run0 := by decide +kernel

private theorem box36653_10_gram402_run : box36653_10_gram401_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_10_gram402_run0 :=
  box36653_10_gram402_run0_eq

private def box36653_10_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram402_run0 0 0 5 8 (-173895602054987) false).map Grid.toRows)
private def box36653_10_gram402_left : Option (Grid 11) := box36653_10_gram402_leftRows.map Grid.ofRows
private theorem box36653_10_gram402_left_eq : splitChild? row36653Orientation.signs box36653_10_gram402_run0 0 0 5 8 (-173895602054987) false = box36653_10_gram402_left := by decide +kernel

private def box36653_10_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram402_run0 0 0 5 8 (-173895602054987) true).map Grid.toRows)
private def box36653_10_gram402_right : Option (Grid 11) := box36653_10_gram402_rightRows.map Grid.ofRows
private theorem box36653_10_gram402_right_eq : splitChild? row36653Orientation.signs box36653_10_gram402_run0 0 0 5 8 (-173895602054987) true = box36653_10_gram402_right := by decide +kernel

private def box36653_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram402_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150))).map Grid.toRows)
private def box36653_10_gram403_run0 : Option (Grid 11) := box36653_10_gram403_run0Rows.map Grid.ofRows
private theorem box36653_10_gram403_run0_eq : (box36653_10_gram402_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150)) = box36653_10_gram403_run0 := by decide +kernel

private def box36653_10_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram403_run0.bind (run row36653Orientation.signs 7 0xa054a08354a0a36054a84085a054))).map Grid.toRows)
private def box36653_10_gram403_run8 : Option (Grid 11) := box36653_10_gram403_run8Rows.map Grid.ofRows
private theorem box36653_10_gram403_run8_eq : (box36653_10_gram403_run0.bind (run row36653Orientation.signs 7 0xa054a08354a0a36054a84085a054)) = box36653_10_gram403_run8 := by decide +kernel

private theorem box36653_10_gram403_run : box36653_10_gram402_left.bind (run row36653Orientation.signs 15 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150) = box36653_10_gram403_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150 box36653_10_gram403_run0_eq (box36653_10_gram403_run8_eq)

def box36653_10_gram403 : Tree 11 := .close 15 0xa054a08354a0a36054a84085a054a0836052a32165805480a18031808150
private theorem box36653_10_gram403_checked : box36653_10_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram402_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram403_run (by decide +kernel)

private def box36653_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram402_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285))).map Grid.toRows)
private def box36653_10_gram404_run0 : Option (Grid 11) := box36653_10_gram404_run0Rows.map Grid.ofRows
private theorem box36653_10_gram404_run0_eq : (box36653_10_gram402_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285)) = box36653_10_gram404_run0 := by decide +kernel

private def box36653_10_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram404_run0.bind (run row36653Orientation.signs 2 0xa083a051))).map Grid.toRows)
private def box36653_10_gram404_run8 : Option (Grid 11) := box36653_10_gram404_run8Rows.map Grid.ofRows
private theorem box36653_10_gram404_run8_eq : (box36653_10_gram404_run0.bind (run row36653Orientation.signs 2 0xa083a051)) = box36653_10_gram404_run8 := by decide +kernel

private theorem box36653_10_gram404_run : box36653_10_gram402_right.bind (run row36653Orientation.signs 10 0xa083a051a360a150a120a0836052a32165a8a285) = box36653_10_gram404_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a051a360a150a120a0836052a32165a8a285 box36653_10_gram404_run0_eq (box36653_10_gram404_run8_eq)

def box36653_10_gram404 : Tree 11 := .close 10 0xa083a051a360a150a120a0836052a32165a8a285
private theorem box36653_10_gram404_checked : box36653_10_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram402_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram404_run (by decide +kernel)

def box36653_10_gram402 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-173895602054987) box36653_10_gram403 box36653_10_gram404
private theorem box36653_10_gram402_checked : box36653_10_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram401_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram402_run box36653_10_gram402_left_eq box36653_10_gram402_right_eq box36653_10_gram403_checked box36653_10_gram404_checked

private def box36653_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram401_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a384a054a083a052a342438042104286a685a285408564836052658043808210))).map Grid.toRows)
private def box36653_10_gram405_run0 : Option (Grid 11) := box36653_10_gram405_run0Rows.map Grid.ofRows
private theorem box36653_10_gram405_run0_eq : (box36653_10_gram401_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a384a054a083a052a342438042104286a685a285408564836052658043808210)) = box36653_10_gram405_run0 := by decide +kernel

private def box36653_10_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram405_run0.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a384a054a083a052a342438042104286))).map Grid.toRows)
private def box36653_10_gram405_run8 : Option (Grid 11) := box36653_10_gram405_run8Rows.map Grid.ofRows
private theorem box36653_10_gram405_run8_eq : (box36653_10_gram405_run0.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a384a054a083a052a342438042104286)) = box36653_10_gram405_run8 := by decide +kernel

private def box36653_10_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram405_run8.bind (run row36653Orientation.signs 4 0xa45040a5a083a360))).map Grid.toRows)
private def box36653_10_gram405_run16 : Option (Grid 11) := box36653_10_gram405_run16Rows.map Grid.ofRows
private theorem box36653_10_gram405_run16_eq : (box36653_10_gram405_run8.bind (run row36653Orientation.signs 4 0xa45040a5a083a360)) = box36653_10_gram405_run16 := by decide +kernel

private theorem box36653_10_gram405_run : box36653_10_gram401_right.bind (run row36653Orientation.signs 20 0xa45040a5a083a360a384a054a083a052a342438042104286a685a285408564836052658043808210) = box36653_10_gram405_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa45040a5a083a360a384a054a083a052a342438042104286a685a285408564836052658043808210 box36653_10_gram405_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa45040a5a083a360a384a054a083a052a342438042104286 box36653_10_gram405_run8_eq (box36653_10_gram405_run16_eq))

def box36653_10_gram405 : Tree 11 := .close 20 0xa45040a5a083a360a384a054a083a052a342438042104286a685a285408564836052658043808210
private theorem box36653_10_gram405_checked : box36653_10_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram401_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram405_run (by decide +kernel)

def box36653_10_gram401 : Tree 11 := .split 3 0x408581502150 0 8 (123794306852360) box36653_10_gram402 box36653_10_gram405
private theorem box36653_10_gram401_checked : box36653_10_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram400_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram401_run box36653_10_gram401_left_eq box36653_10_gram401_right_eq box36653_10_gram402_checked box36653_10_gram405_checked

private def box36653_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram400_right.bind (run row36653Orientation.signs 7 0x6430438040856052405165802150))).map Grid.toRows)
private def box36653_10_gram406_run0 : Option (Grid 11) := box36653_10_gram406_run0Rows.map Grid.ofRows
private theorem box36653_10_gram406_run0_eq : (box36653_10_gram400_right.bind (run row36653Orientation.signs 7 0x6430438040856052405165802150)) = box36653_10_gram406_run0 := by decide +kernel

private theorem box36653_10_gram406_run : box36653_10_gram400_right.bind (run row36653Orientation.signs 7 0x6430438040856052405165802150) = box36653_10_gram406_run0 :=
  box36653_10_gram406_run0_eq

private def box36653_10_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram406_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram406_left : Option (Grid 11) := box36653_10_gram406_leftRows.map Grid.ofRows
private theorem box36653_10_gram406_left_eq : splitChild? row36653Orientation.signs box36653_10_gram406_run0 0 0 0 8 (123794306852360) false = box36653_10_gram406_left := by decide +kernel

private def box36653_10_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram406_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram406_right : Option (Grid 11) := box36653_10_gram406_rightRows.map Grid.ofRows
private theorem box36653_10_gram406_right_eq : splitChild? row36653Orientation.signs box36653_10_gram406_run0 0 0 0 8 (123794306852360) true = box36653_10_gram406_right := by decide +kernel

private def box36653_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram406_left.bind (run row36653Orientation.signs 8 0x40866084605265a84086a64364804380))).map Grid.toRows)
private def box36653_10_gram407_run0 : Option (Grid 11) := box36653_10_gram407_run0Rows.map Grid.ofRows
private theorem box36653_10_gram407_run0_eq : (box36653_10_gram406_left.bind (run row36653Orientation.signs 8 0x40866084605265a84086a64364804380)) = box36653_10_gram407_run0 := by decide +kernel

private theorem box36653_10_gram407_run : box36653_10_gram406_left.bind (run row36653Orientation.signs 8 0x40866084605265a84086a64364804380) = box36653_10_gram407_run0 :=
  box36653_10_gram407_run0_eq

def box36653_10_gram407 : Tree 11 := .close 8 0x40866084605265a84086a64364804380
private theorem box36653_10_gram407_checked : box36653_10_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram406_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram407_run (by decide +kernel)

private def box36653_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram406_right.bind (run row36653Orientation.signs 8 0x8460641040866143615260526580438031808150))).map Grid.toRows)
private def box36653_10_gram408_run0 : Option (Grid 11) := box36653_10_gram408_run0Rows.map Grid.ofRows
private theorem box36653_10_gram408_run0_eq : (box36653_10_gram406_right.bind (run row36653Orientation.signs 8 0x8460641040866143615260526580438031808150)) = box36653_10_gram408_run0 := by decide +kernel

private def box36653_10_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram408_run0.bind (run row36653Orientation.signs 2 0x84606410))).map Grid.toRows)
private def box36653_10_gram408_run8 : Option (Grid 11) := box36653_10_gram408_run8Rows.map Grid.ofRows
private theorem box36653_10_gram408_run8_eq : (box36653_10_gram408_run0.bind (run row36653Orientation.signs 2 0x84606410)) = box36653_10_gram408_run8 := by decide +kernel

private theorem box36653_10_gram408_run : box36653_10_gram406_right.bind (run row36653Orientation.signs 10 0x8460641040866143615260526580438031808150) = box36653_10_gram408_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8460641040866143615260526580438031808150 box36653_10_gram408_run0_eq (box36653_10_gram408_run8_eq)

def box36653_10_gram408 : Tree 11 := .close 10 0x8460641040866143615260526580438031808150
private theorem box36653_10_gram408_checked : box36653_10_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram406_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram408_run (by decide +kernel)

def box36653_10_gram406 : Tree 11 := .split 7 0x6430438040856052405165802150 0 8 (123794306852360) box36653_10_gram407 box36653_10_gram408
private theorem box36653_10_gram406_checked : box36653_10_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram400_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram406_run box36653_10_gram406_left_eq box36653_10_gram406_right_eq box36653_10_gram407_checked box36653_10_gram408_checked

def box36653_10_gram400 : Tree 11 := .split 4 0xa154326054a882a5 0 5 (123794306852360) box36653_10_gram401 box36653_10_gram406
private theorem box36653_10_gram400_checked : box36653_10_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram399_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram400_run box36653_10_gram400_left_eq box36653_10_gram400_right_eq box36653_10_gram401_checked box36653_10_gram406_checked

private theorem box36653_10_gram409_run : box36653_10_gram399_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram399_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram399_right

private def box36653_10_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram399_right 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram409_left : Option (Grid 11) := box36653_10_gram409_leftRows.map Grid.ofRows
private theorem box36653_10_gram409_left_eq : splitChild? row36653Orientation.signs box36653_10_gram399_right 0 0 5 8 (-123794306852361) false = box36653_10_gram409_left := by decide +kernel

private def box36653_10_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram399_right 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram409_right : Option (Grid 11) := box36653_10_gram409_rightRows.map Grid.ofRows
private theorem box36653_10_gram409_right_eq : splitChild? row36653Orientation.signs box36653_10_gram399_right 0 0 5 8 (-123794306852361) true = box36653_10_gram409_right := by decide +kernel

private def box36653_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram409_left.bind (run row36653Orientation.signs 3 0x65a854a8a685))).map Grid.toRows)
private def box36653_10_gram410_run0 : Option (Grid 11) := box36653_10_gram410_run0Rows.map Grid.ofRows
private theorem box36653_10_gram410_run0_eq : (box36653_10_gram409_left.bind (run row36653Orientation.signs 3 0x65a854a8a685)) = box36653_10_gram410_run0 := by decide +kernel

private theorem box36653_10_gram410_run : box36653_10_gram409_left.bind (run row36653Orientation.signs 3 0x65a854a8a685) = box36653_10_gram410_run0 :=
  box36653_10_gram410_run0_eq

private def box36653_10_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram410_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram410_left : Option (Grid 11) := box36653_10_gram410_leftRows.map Grid.ofRows
private theorem box36653_10_gram410_left_eq : splitChild? row36653Orientation.signs box36653_10_gram410_run0 0 0 0 5 (123794306852360) false = box36653_10_gram410_left := by decide +kernel

private def box36653_10_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram410_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram410_right : Option (Grid 11) := box36653_10_gram410_rightRows.map Grid.ofRows
private theorem box36653_10_gram410_right_eq : splitChild? row36653Orientation.signs box36653_10_gram410_run0 0 0 0 5 (123794306852360) true = box36653_10_gram410_right := by decide +kernel

private def box36653_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram410_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram411_run0 : Option (Grid 11) := box36653_10_gram411_run0Rows.map Grid.ofRows
private theorem box36653_10_gram411_run0_eq : (box36653_10_gram410_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram411_run0 := by decide +kernel

private theorem box36653_10_gram411_run : box36653_10_gram410_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram411_run0 :=
  box36653_10_gram411_run0_eq

private def box36653_10_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram411_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram411_left : Option (Grid 11) := box36653_10_gram411_leftRows.map Grid.ofRows
private theorem box36653_10_gram411_left_eq : splitChild? row36653Orientation.signs box36653_10_gram411_run0 0 0 0 8 (123794306852360) false = box36653_10_gram411_left := by decide +kernel

private def box36653_10_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram411_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram411_right : Option (Grid 11) := box36653_10_gram411_rightRows.map Grid.ofRows
private theorem box36653_10_gram411_right_eq : splitChild? row36653Orientation.signs box36653_10_gram411_run0 0 0 0 8 (123794306852360) true = box36653_10_gram411_right := by decide +kernel

private def box36653_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram411_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_10_gram412_run0 : Option (Grid 11) := box36653_10_gram412_run0Rows.map Grid.ofRows
private theorem box36653_10_gram412_run0_eq : (box36653_10_gram411_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_10_gram412_run0 := by decide +kernel

private theorem box36653_10_gram412_run : box36653_10_gram411_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_10_gram412_run0 :=
  box36653_10_gram412_run0_eq

private def box36653_10_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram412_run0 0 0 0 5 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram412_left : Option (Grid 11) := box36653_10_gram412_leftRows.map Grid.ofRows
private theorem box36653_10_gram412_left_eq : splitChild? row36653Orientation.signs box36653_10_gram412_run0 0 0 0 5 (111268983051703) false = box36653_10_gram412_left := by decide +kernel

private def box36653_10_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram412_run0 0 0 0 5 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram412_right : Option (Grid 11) := box36653_10_gram412_rightRows.map Grid.ofRows
private theorem box36653_10_gram412_right_eq : splitChild? row36653Orientation.signs box36653_10_gram412_run0 0 0 0 5 (111268983051703) true = box36653_10_gram412_right := by decide +kernel

private def box36653_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram412_left.bind (run row36653Orientation.signs 8 0xa083a321a120a285a085a083318082508150))).map Grid.toRows)
private def box36653_10_gram413_run0 : Option (Grid 11) := box36653_10_gram413_run0Rows.map Grid.ofRows
private theorem box36653_10_gram413_run0_eq : (box36653_10_gram412_left.bind (run row36653Orientation.signs 8 0xa083a321a120a285a085a083318082508150)) = box36653_10_gram413_run0 := by decide +kernel

private def box36653_10_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram413_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram413_run8 : Option (Grid 11) := box36653_10_gram413_run8Rows.map Grid.ofRows
private theorem box36653_10_gram413_run8_eq : (box36653_10_gram413_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram413_run8 := by decide +kernel

private theorem box36653_10_gram413_run : box36653_10_gram412_left.bind (run row36653Orientation.signs 9 0xa083a321a120a285a085a083318082508150) = box36653_10_gram413_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a321a120a285a085a083318082508150 box36653_10_gram413_run0_eq (box36653_10_gram413_run8_eq)

def box36653_10_gram413 : Tree 11 := .close 9 0xa083a321a120a285a085a083318082508150
private theorem box36653_10_gram413_checked : box36653_10_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram412_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram413_run (by decide +kernel)

private def box36653_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram412_right.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a051a321a120a083a321318081502150))).map Grid.toRows)
private def box36653_10_gram414_run0 : Option (Grid 11) := box36653_10_gram414_run0Rows.map Grid.ofRows
private theorem box36653_10_gram414_run0_eq : (box36653_10_gram412_right.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a051a321a120a083a321318081502150)) = box36653_10_gram414_run0 := by decide +kernel

private def box36653_10_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram414_run0.bind (run row36653Orientation.signs 4 0xa85080a5a085a083))).map Grid.toRows)
private def box36653_10_gram414_run8 : Option (Grid 11) := box36653_10_gram414_run8Rows.map Grid.ofRows
private theorem box36653_10_gram414_run8_eq : (box36653_10_gram414_run0.bind (run row36653Orientation.signs 4 0xa85080a5a085a083)) = box36653_10_gram414_run8 := by decide +kernel

private theorem box36653_10_gram414_run : box36653_10_gram412_right.bind (run row36653Orientation.signs 12 0xa85080a5a085a083a051a321a120a083a321318081502150) = box36653_10_gram414_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa85080a5a085a083a051a321a120a083a321318081502150 box36653_10_gram414_run0_eq (box36653_10_gram414_run8_eq)

def box36653_10_gram414 : Tree 11 := .close 12 0xa85080a5a085a083a051a321a120a083a321318081502150
private theorem box36653_10_gram414_checked : box36653_10_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram412_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram414_run (by decide +kernel)

def box36653_10_gram412 : Tree 11 := .split 4 0xa052a28582108150 0 5 (111268983051703) box36653_10_gram413 box36653_10_gram414
private theorem box36653_10_gram412_checked : box36653_10_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram411_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram412_run box36653_10_gram412_left_eq box36653_10_gram412_right_eq box36653_10_gram413_checked box36653_10_gram414_checked

private def box36653_10_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram411_right.bind (run row36653Orientation.signs 8 0x3260a0526052a28565825310821031808150))).map Grid.toRows)
private def box36653_10_gram415_run0 : Option (Grid 11) := box36653_10_gram415_run0Rows.map Grid.ofRows
private theorem box36653_10_gram415_run0_eq : (box36653_10_gram411_right.bind (run row36653Orientation.signs 8 0x3260a0526052a28565825310821031808150)) = box36653_10_gram415_run0 := by decide +kernel

private def box36653_10_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram415_run0.bind (run row36653Orientation.signs 1 0x3260))).map Grid.toRows)
private def box36653_10_gram415_run8 : Option (Grid 11) := box36653_10_gram415_run8Rows.map Grid.ofRows
private theorem box36653_10_gram415_run8_eq : (box36653_10_gram415_run0.bind (run row36653Orientation.signs 1 0x3260)) = box36653_10_gram415_run8 := by decide +kernel

private theorem box36653_10_gram415_run : box36653_10_gram411_right.bind (run row36653Orientation.signs 9 0x3260a0526052a28565825310821031808150) = box36653_10_gram415_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x3260a0526052a28565825310821031808150 box36653_10_gram415_run0_eq (box36653_10_gram415_run8_eq)

private def box36653_10_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram415_run8 0 0 0 5 (111268983051703) false).map Grid.toRows)
private def box36653_10_gram415_left : Option (Grid 11) := box36653_10_gram415_leftRows.map Grid.ofRows
private theorem box36653_10_gram415_left_eq : splitChild? row36653Orientation.signs box36653_10_gram415_run8 0 0 0 5 (111268983051703) false = box36653_10_gram415_left := by decide +kernel

private def box36653_10_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram415_run8 0 0 0 5 (111268983051703) true).map Grid.toRows)
private def box36653_10_gram415_right : Option (Grid 11) := box36653_10_gram415_rightRows.map Grid.ofRows
private theorem box36653_10_gram415_right_eq : splitChild? row36653Orientation.signs box36653_10_gram415_run8 0 0 0 5 (111268983051703) true = box36653_10_gram415_right := by decide +kernel

private def box36653_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram415_left.bind (run row36653Orientation.signs 8 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085a083a321538031805360825081502150))).map Grid.toRows)
private def box36653_10_gram416_run0 : Option (Grid 11) := box36653_10_gram416_run0Rows.map Grid.ofRows
private theorem box36653_10_gram416_run0_eq : (box36653_10_gram415_left.bind (run row36653Orientation.signs 8 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085a083a321538031805360825081502150)) = box36653_10_gram416_run0 := by decide +kernel

private def box36653_10_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram416_run0.bind (run row36653Orientation.signs 8 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085))).map Grid.toRows)
private def box36653_10_gram416_run8 : Option (Grid 11) := box36653_10_gram416_run8Rows.map Grid.ofRows
private theorem box36653_10_gram416_run8_eq : (box36653_10_gram416_run0.bind (run row36653Orientation.signs 8 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085)) = box36653_10_gram416_run8 := by decide +kernel

private def box36653_10_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram416_run8.bind (run row36653Orientation.signs 7 0x8350853053a880a5a085a054a083))).map Grid.toRows)
private def box36653_10_gram416_run16 : Option (Grid 11) := box36653_10_gram416_run16Rows.map Grid.ofRows
private theorem box36653_10_gram416_run16_eq : (box36653_10_gram416_run8.bind (run row36653Orientation.signs 7 0x8350853053a880a5a085a054a083)) = box36653_10_gram416_run16 := by decide +kernel

private theorem box36653_10_gram416_run : box36653_10_gram415_left.bind (run row36653Orientation.signs 23 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085a083a321538031805360825081502150) = box36653_10_gram416_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085a083a321538031805360825081502150 box36653_10_gram416_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085 box36653_10_gram416_run8_eq (box36653_10_gram416_run16_eq))

def box36653_10_gram416 : Tree 11 := .close 23 0x8350853053a880a5a085a054a0835431a32143803150a12053a8a2854085a083a321538031805360825081502150
private theorem box36653_10_gram416_checked : box36653_10_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram415_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram416_run (by decide +kernel)

private def box36653_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram415_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a3216580318081502150))).map Grid.toRows)
private def box36653_10_gram417_run0 : Option (Grid 11) := box36653_10_gram417_run0Rows.map Grid.ofRows
private theorem box36653_10_gram417_run0_eq : (box36653_10_gram415_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a3216580318081502150)) = box36653_10_gram417_run0 := by decide +kernel

private def box36653_10_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram417_run0.bind (run row36653Orientation.signs 4 0x3250532053a832a8))).map Grid.toRows)
private def box36653_10_gram417_run8 : Option (Grid 11) := box36653_10_gram417_run8Rows.map Grid.ofRows
private theorem box36653_10_gram417_run8_eq : (box36653_10_gram417_run0.bind (run row36653Orientation.signs 4 0x3250532053a832a8)) = box36653_10_gram417_run8 := by decide +kernel

private theorem box36653_10_gram417_run : box36653_10_gram415_right.bind (run row36653Orientation.signs 12 0x3250532053a832a8a360a0836052a3216580318081502150) = box36653_10_gram417_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x3250532053a832a8a360a0836052a3216580318081502150 box36653_10_gram417_run0_eq (box36653_10_gram417_run8_eq)

def box36653_10_gram417 : Tree 11 := .close 12 0x3250532053a832a8a360a0836052a3216580318081502150
private theorem box36653_10_gram417_checked : box36653_10_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram415_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram417_run (by decide +kernel)

def box36653_10_gram415 : Tree 11 := .split 9 0x3260a0526052a28565825310821031808150 0 5 (111268983051703) box36653_10_gram416 box36653_10_gram417
private theorem box36653_10_gram415_checked : box36653_10_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram411_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram415_run box36653_10_gram415_left_eq box36653_10_gram415_right_eq box36653_10_gram416_checked box36653_10_gram417_checked

def box36653_10_gram411 : Tree 11 := .split 1 0x2150 0 8 (123794306852360) box36653_10_gram412 box36653_10_gram415
private theorem box36653_10_gram411_checked : box36653_10_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram410_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram411_run box36653_10_gram411_left_eq box36653_10_gram411_right_eq box36653_10_gram412_checked box36653_10_gram415_checked

private def box36653_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram410_right.bind (run row36653Orientation.signs 8 0xa052a285612082104085605240512150))).map Grid.toRows)
private def box36653_10_gram418_run0 : Option (Grid 11) := box36653_10_gram418_run0Rows.map Grid.ofRows
private theorem box36653_10_gram418_run0_eq : (box36653_10_gram410_right.bind (run row36653Orientation.signs 8 0xa052a285612082104085605240512150)) = box36653_10_gram418_run0 := by decide +kernel

private theorem box36653_10_gram418_run : box36653_10_gram410_right.bind (run row36653Orientation.signs 8 0xa052a285612082104085605240512150) = box36653_10_gram418_run0 :=
  box36653_10_gram418_run0_eq

private def box36653_10_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram418_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram418_left : Option (Grid 11) := box36653_10_gram418_leftRows.map Grid.ofRows
private theorem box36653_10_gram418_left_eq : splitChild? row36653Orientation.signs box36653_10_gram418_run0 0 0 0 8 (123794306852360) false = box36653_10_gram418_left := by decide +kernel

private def box36653_10_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram418_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram418_right : Option (Grid 11) := box36653_10_gram418_rightRows.map Grid.ofRows
private theorem box36653_10_gram418_right_eq : splitChild? row36653Orientation.signs box36653_10_gram418_run0 0 0 0 8 (123794306852360) true = box36653_10_gram418_right := by decide +kernel

private def box36653_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram418_left.bind (run row36653Orientation.signs 8 0x64a0a052a285a0838210a384618443808150))).map Grid.toRows)
private def box36653_10_gram419_run0 : Option (Grid 11) := box36653_10_gram419_run0Rows.map Grid.ofRows
private theorem box36653_10_gram419_run0_eq : (box36653_10_gram418_left.bind (run row36653Orientation.signs 8 0x64a0a052a285a0838210a384618443808150)) = box36653_10_gram419_run0 := by decide +kernel

private def box36653_10_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram419_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_10_gram419_run8 : Option (Grid 11) := box36653_10_gram419_run8Rows.map Grid.ofRows
private theorem box36653_10_gram419_run8_eq : (box36653_10_gram419_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_10_gram419_run8 := by decide +kernel

private theorem box36653_10_gram419_run : box36653_10_gram418_left.bind (run row36653Orientation.signs 9 0x64a0a052a285a0838210a384618443808150) = box36653_10_gram419_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a052a285a0838210a384618443808150 box36653_10_gram419_run0_eq (box36653_10_gram419_run8_eq)

private def box36653_10_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram419_run8 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram419_left : Option (Grid 11) := box36653_10_gram419_leftRows.map Grid.ofRows
private theorem box36653_10_gram419_left_eq : splitChild? row36653Orientation.signs box36653_10_gram419_run8 0 0 0 5 (136319630653016) false = box36653_10_gram419_left := by decide +kernel

private def box36653_10_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram419_run8 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram419_right : Option (Grid 11) := box36653_10_gram419_rightRows.map Grid.ofRows
private theorem box36653_10_gram419_right_eq : splitChild? row36653Orientation.signs box36653_10_gram419_run8 0 0 0 5 (136319630653016) true = box36653_10_gram419_right := by decide +kernel

private def box36653_10_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram419_left.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a3425320421032104286a285a05464315480318082508150))).map Grid.toRows)
private def box36653_10_gram420_run0 : Option (Grid 11) := box36653_10_gram420_run0Rows.map Grid.ofRows
private theorem box36653_10_gram420_run0_eq : (box36653_10_gram419_left.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a3425320421032104286a285a05464315480318082508150)) = box36653_10_gram420_run0 := by decide +kernel

private def box36653_10_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram420_run0.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a342532042103210))).map Grid.toRows)
private def box36653_10_gram420_run8 : Option (Grid 11) := box36653_10_gram420_run8Rows.map Grid.ofRows
private theorem box36653_10_gram420_run8_eq : (box36653_10_gram420_run0.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a342532042103210)) = box36653_10_gram420_run8 := by decide +kernel

private def box36653_10_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram420_run8.bind (run row36653Orientation.signs 1 0x5341))).map Grid.toRows)
private def box36653_10_gram420_run16 : Option (Grid 11) := box36653_10_gram420_run16Rows.map Grid.ofRows
private theorem box36653_10_gram420_run16_eq : (box36653_10_gram420_run8.bind (run row36653Orientation.signs 1 0x5341)) = box36653_10_gram420_run16 := by decide +kernel

private theorem box36653_10_gram420_run : box36653_10_gram419_left.bind (run row36653Orientation.signs 17 0x534154a0315053a8a083a3425320421032104286a285a05464315480318082508150) = box36653_10_gram420_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x534154a0315053a8a083a3425320421032104286a285a05464315480318082508150 box36653_10_gram420_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x534154a0315053a8a083a342532042103210 box36653_10_gram420_run8_eq (box36653_10_gram420_run16_eq))

def box36653_10_gram420 : Tree 11 := .close 17 0x534154a0315053a8a083a3425320421032104286a285a05464315480318082508150
private theorem box36653_10_gram420_checked : box36653_10_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram419_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram420_run (by decide +kernel)

private def box36653_10_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram419_right.bind (run row36653Orientation.signs 8 0xa450541040a6a685a054a083a64354804380a3606520a685a054406360524051658054806520))).map Grid.toRows)
private def box36653_10_gram421_run0 : Option (Grid 11) := box36653_10_gram421_run0Rows.map Grid.ofRows
private theorem box36653_10_gram421_run0_eq : (box36653_10_gram419_right.bind (run row36653Orientation.signs 8 0xa450541040a6a685a054a083a64354804380a3606520a685a054406360524051658054806520)) = box36653_10_gram421_run0 := by decide +kernel

private def box36653_10_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram421_run0.bind (run row36653Orientation.signs 8 0xa450541040a6a685a054a083a64354804380a3606520))).map Grid.toRows)
private def box36653_10_gram421_run8 : Option (Grid 11) := box36653_10_gram421_run8Rows.map Grid.ofRows
private theorem box36653_10_gram421_run8_eq : (box36653_10_gram421_run0.bind (run row36653Orientation.signs 8 0xa450541040a6a685a054a083a64354804380a3606520)) = box36653_10_gram421_run8 := by decide +kernel

private def box36653_10_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram421_run8.bind (run row36653Orientation.signs 3 0xa450541040a6))).map Grid.toRows)
private def box36653_10_gram421_run16 : Option (Grid 11) := box36653_10_gram421_run16Rows.map Grid.ofRows
private theorem box36653_10_gram421_run16_eq : (box36653_10_gram421_run8.bind (run row36653Orientation.signs 3 0xa450541040a6)) = box36653_10_gram421_run16 := by decide +kernel

private theorem box36653_10_gram421_run : box36653_10_gram419_right.bind (run row36653Orientation.signs 19 0xa450541040a6a685a054a083a64354804380a3606520a685a054406360524051658054806520) = box36653_10_gram421_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa450541040a6a685a054a083a64354804380a3606520a685a054406360524051658054806520 box36653_10_gram421_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa450541040a6a685a054a083a64354804380a3606520 box36653_10_gram421_run8_eq (box36653_10_gram421_run16_eq))

def box36653_10_gram421 : Tree 11 := .close 19 0xa450541040a6a685a054a083a64354804380a3606520a685a054406360524051658054806520
private theorem box36653_10_gram421_checked : box36653_10_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram419_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram421_run (by decide +kernel)

def box36653_10_gram419 : Tree 11 := .split 9 0x64a0a052a285a0838210a384618443808150 0 5 (136319630653016) box36653_10_gram420 box36653_10_gram421
private theorem box36653_10_gram419_checked : box36653_10_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram418_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram419_run box36653_10_gram419_left_eq box36653_10_gram419_right_eq box36653_10_gram420_checked box36653_10_gram421_checked

private def box36653_10_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram418_right.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085a384a054a08360526580548043803180))).map Grid.toRows)
private def box36653_10_gram422_run0 : Option (Grid 11) := box36653_10_gram422_run0Rows.map Grid.ofRows
private theorem box36653_10_gram422_run0_eq : (box36653_10_gram418_right.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085a384a054a08360526580548043803180)) = box36653_10_gram422_run0 := by decide +kernel

private def box36653_10_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram422_run0.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085))).map Grid.toRows)
private def box36653_10_gram422_run8 : Option (Grid 11) := box36653_10_gram422_run8Rows.map Grid.ofRows
private theorem box36653_10_gram422_run8_eq : (box36653_10_gram422_run0.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085)) = box36653_10_gram422_run8 := by decide +kernel

private def box36653_10_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram422_run8.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a360))).map Grid.toRows)
private def box36653_10_gram422_run16 : Option (Grid 11) := box36653_10_gram422_run16Rows.map Grid.ofRows
private theorem box36653_10_gram422_run16_eq : (box36653_10_gram422_run8.bind (run row36653Orientation.signs 8 0x6543653254a063504350541053a840a5a354a054a083a360)) = box36653_10_gram422_run16 := by decide +kernel

private def box36653_10_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram422_run16.bind (run row36653Orientation.signs 4 0x6543653254a06350))).map Grid.toRows)
private def box36653_10_gram422_run24 : Option (Grid 11) := box36653_10_gram422_run24Rows.map Grid.ofRows
private theorem box36653_10_gram422_run24_eq : (box36653_10_gram422_run16.bind (run row36653Orientation.signs 4 0x6543653254a06350)) = box36653_10_gram422_run24 := by decide +kernel

private theorem box36653_10_gram422_run : box36653_10_gram418_right.bind (run row36653Orientation.signs 28 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085a384a054a08360526580548043803180) = box36653_10_gram422_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085a384a054a08360526580548043803180 box36653_10_gram422_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085 box36653_10_gram422_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6543653254a063504350541053a840a5a354a054a083a360 box36653_10_gram422_run16_eq (box36653_10_gram422_run24_eq)))

def box36653_10_gram422 : Tree 11 := .close 28 0x6543653254a063504350541053a840a5a354a054a083a36053603260a34065205410531053a84085a384a054a08360526580548043803180
private theorem box36653_10_gram422_checked : box36653_10_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram418_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram422_run (by decide +kernel)

def box36653_10_gram418 : Tree 11 := .split 8 0xa052a285612082104085605240512150 0 8 (123794306852360) box36653_10_gram419 box36653_10_gram422
private theorem box36653_10_gram418_checked : box36653_10_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram410_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram418_run box36653_10_gram418_left_eq box36653_10_gram418_right_eq box36653_10_gram419_checked box36653_10_gram422_checked

def box36653_10_gram410 : Tree 11 := .split 3 0x65a854a8a685 0 5 (123794306852360) box36653_10_gram411 box36653_10_gram418
private theorem box36653_10_gram410_checked : box36653_10_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram409_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram410_run box36653_10_gram410_left_eq box36653_10_gram410_right_eq box36653_10_gram411_checked box36653_10_gram418_checked

private theorem box36653_10_gram423_run : box36653_10_gram409_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram409_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram409_right

private def box36653_10_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram409_right 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram423_left : Option (Grid 11) := box36653_10_gram423_leftRows.map Grid.ofRows
private theorem box36653_10_gram423_left_eq : splitChild? row36653Orientation.signs box36653_10_gram409_right 0 0 0 5 (123794306852360) false = box36653_10_gram423_left := by decide +kernel

private def box36653_10_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram409_right 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram423_right : Option (Grid 11) := box36653_10_gram423_rightRows.map Grid.ofRows
private theorem box36653_10_gram423_right_eq : splitChild? row36653Orientation.signs box36653_10_gram409_right 0 0 0 5 (123794306852360) true = box36653_10_gram423_right := by decide +kernel

private def box36653_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram423_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram424_run0 : Option (Grid 11) := box36653_10_gram424_run0Rows.map Grid.ofRows
private theorem box36653_10_gram424_run0_eq : (box36653_10_gram423_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram424_run0 := by decide +kernel

private theorem box36653_10_gram424_run : box36653_10_gram423_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram424_run0 :=
  box36653_10_gram424_run0_eq

private def box36653_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram424_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram424_left : Option (Grid 11) := box36653_10_gram424_leftRows.map Grid.ofRows
private theorem box36653_10_gram424_left_eq : splitChild? row36653Orientation.signs box36653_10_gram424_run0 0 0 0 8 (123794306852360) false = box36653_10_gram424_left := by decide +kernel

private def box36653_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram424_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram424_right : Option (Grid 11) := box36653_10_gram424_rightRows.map Grid.ofRows
private theorem box36653_10_gram424_right_eq : splitChild? row36653Orientation.signs box36653_10_gram424_run0 0 0 0 8 (123794306852360) true = box36653_10_gram424_right := by decide +kernel

private def box36653_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram424_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150))).map Grid.toRows)
private def box36653_10_gram425_run0 : Option (Grid 11) := box36653_10_gram425_run0Rows.map Grid.ofRows
private theorem box36653_10_gram425_run0_eq : (box36653_10_gram424_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150)) = box36653_10_gram425_run0 := by decide +kernel

private theorem box36653_10_gram425_run : box36653_10_gram424_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150) = box36653_10_gram425_run0 :=
  box36653_10_gram425_run0_eq

private def box36653_10_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram425_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram425_left : Option (Grid 11) := box36653_10_gram425_leftRows.map Grid.ofRows
private theorem box36653_10_gram425_left_eq : splitChild? row36653Orientation.signs box36653_10_gram425_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram425_left := by decide +kernel

private def box36653_10_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram425_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram425_right : Option (Grid 11) := box36653_10_gram425_rightRows.map Grid.ofRows
private theorem box36653_10_gram425_right_eq : splitChild? row36653Orientation.signs box36653_10_gram425_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram425_right := by decide +kernel

private def box36653_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram425_left.bind (run row36653Orientation.signs 7 0xa083a321a180a285a08531808150))).map Grid.toRows)
private def box36653_10_gram426_run0 : Option (Grid 11) := box36653_10_gram426_run0Rows.map Grid.ofRows
private theorem box36653_10_gram426_run0_eq : (box36653_10_gram425_left.bind (run row36653Orientation.signs 7 0xa083a321a180a285a08531808150)) = box36653_10_gram426_run0 := by decide +kernel

private theorem box36653_10_gram426_run : box36653_10_gram425_left.bind (run row36653Orientation.signs 7 0xa083a321a180a285a08531808150) = box36653_10_gram426_run0 :=
  box36653_10_gram426_run0_eq

def box36653_10_gram426 : Tree 11 := .close 7 0xa083a321a180a285a08531808150
private theorem box36653_10_gram426_checked : box36653_10_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram426_run (by decide +kernel)

private def box36653_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram425_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a180a285a08531808150))).map Grid.toRows)
private def box36653_10_gram427_run0 : Option (Grid 11) := box36653_10_gram427_run0Rows.map Grid.ofRows
private theorem box36653_10_gram427_run0_eq : (box36653_10_gram425_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a180a285a08531808150)) = box36653_10_gram427_run0 := by decide +kernel

private def box36653_10_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram427_run0.bind (run row36653Orientation.signs 2 0xa13232a1))).map Grid.toRows)
private def box36653_10_gram427_run8 : Option (Grid 11) := box36653_10_gram427_run8Rows.map Grid.ofRows
private theorem box36653_10_gram427_run8_eq : (box36653_10_gram427_run0.bind (run row36653Orientation.signs 2 0xa13232a1)) = box36653_10_gram427_run8 := by decide +kernel

private theorem box36653_10_gram427_run : box36653_10_gram425_right.bind (run row36653Orientation.signs 10 0xa13232a1a23132a0a380a180a285a08531808150) = box36653_10_gram427_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa13232a1a23132a0a380a180a285a08531808150 box36653_10_gram427_run0_eq (box36653_10_gram427_run8_eq)

def box36653_10_gram427 : Tree 11 := .close 10 0xa13232a1a23132a0a380a180a285a08531808150
private theorem box36653_10_gram427_checked : box36653_10_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram427_run (by decide +kernel)

def box36653_10_gram425 : Tree 11 := .split 5 0xa052a2858210a0838150 5 8 (-111268983051704) box36653_10_gram426 box36653_10_gram427
private theorem box36653_10_gram425_checked : box36653_10_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram424_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram425_run box36653_10_gram425_left_eq box36653_10_gram425_right_eq box36653_10_gram426_checked box36653_10_gram427_checked

private def box36653_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram424_right.bind (run row36653Orientation.signs 3 0x821031808150))).map Grid.toRows)
private def box36653_10_gram428_run0 : Option (Grid 11) := box36653_10_gram428_run0Rows.map Grid.ofRows
private theorem box36653_10_gram428_run0_eq : (box36653_10_gram424_right.bind (run row36653Orientation.signs 3 0x821031808150)) = box36653_10_gram428_run0 := by decide +kernel

private theorem box36653_10_gram428_run : box36653_10_gram424_right.bind (run row36653Orientation.signs 3 0x821031808150) = box36653_10_gram428_run0 :=
  box36653_10_gram428_run0_eq

private def box36653_10_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram428_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram428_left : Option (Grid 11) := box36653_10_gram428_leftRows.map Grid.ofRows
private theorem box36653_10_gram428_left_eq : splitChild? row36653Orientation.signs box36653_10_gram428_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram428_left := by decide +kernel

private def box36653_10_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram428_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram428_right : Option (Grid 11) := box36653_10_gram428_rightRows.map Grid.ofRows
private theorem box36653_10_gram428_right_eq : splitChild? row36653Orientation.signs box36653_10_gram428_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram428_right := by decide +kernel

private def box36653_10_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram428_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a3213150a12053a8a083a052a32132605310a285a18531808150))).map Grid.toRows)
private def box36653_10_gram429_run0 : Option (Grid 11) := box36653_10_gram429_run0Rows.map Grid.ofRows
private theorem box36653_10_gram429_run0_eq : (box36653_10_gram428_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a3213150a12053a8a083a052a32132605310a285a18531808150)) = box36653_10_gram429_run0 := by decide +kernel

private def box36653_10_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram429_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a3213150a12053a8a083))).map Grid.toRows)
private def box36653_10_gram429_run8 : Option (Grid 11) := box36653_10_gram429_run8Rows.map Grid.ofRows
private theorem box36653_10_gram429_run8_eq : (box36653_10_gram429_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a3213150a12053a8a083)) = box36653_10_gram429_run8 := by decide +kernel

private def box36653_10_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram429_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_10_gram429_run16 : Option (Grid 11) := box36653_10_gram429_run16Rows.map Grid.ofRows
private theorem box36653_10_gram429_run16_eq : (box36653_10_gram429_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_10_gram429_run16 := by decide +kernel

private theorem box36653_10_gram429_run : box36653_10_gram428_left.bind (run row36653Orientation.signs 17 0x80a5a085a083a051a3213150a12053a8a083a052a32132605310a285a18531808150) = box36653_10_gram429_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a085a083a051a3213150a12053a8a083a052a32132605310a285a18531808150 box36653_10_gram429_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a051a3213150a12053a8a083 box36653_10_gram429_run8_eq (box36653_10_gram429_run16_eq))

def box36653_10_gram429 : Tree 11 := .close 17 0x80a5a085a083a051a3213150a12053a8a083a052a32132605310a285a18531808150
private theorem box36653_10_gram429_checked : box36653_10_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram428_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram429_run (by decide +kernel)

private def box36653_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram428_right.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a083a052a321a285a1858150))).map Grid.toRows)
private def box36653_10_gram430_run0 : Option (Grid 11) := box36653_10_gram430_run0Rows.map Grid.ofRows
private theorem box36653_10_gram430_run0_eq : (box36653_10_gram428_right.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a083a052a321a285a1858150)) = box36653_10_gram430_run0 := by decide +kernel

private def box36653_10_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram430_run0.bind (run row36653Orientation.signs 3 0xa085a083a051))).map Grid.toRows)
private def box36653_10_gram430_run8 : Option (Grid 11) := box36653_10_gram430_run8Rows.map Grid.ofRows
private theorem box36653_10_gram430_run8_eq : (box36653_10_gram430_run0.bind (run row36653Orientation.signs 3 0xa085a083a051)) = box36653_10_gram430_run8 := by decide +kernel

private theorem box36653_10_gram430_run : box36653_10_gram428_right.bind (run row36653Orientation.signs 11 0xa085a083a051a321a120a083a052a321a285a1858150) = box36653_10_gram430_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a083a051a321a120a083a052a321a285a1858150 box36653_10_gram430_run0_eq (box36653_10_gram430_run8_eq)

def box36653_10_gram430 : Tree 11 := .close 11 0xa085a083a051a321a120a083a052a321a285a1858150
private theorem box36653_10_gram430_checked : box36653_10_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram428_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram430_run (by decide +kernel)

def box36653_10_gram428 : Tree 11 := .split 3 0x821031808150 5 8 (-111268983051704) box36653_10_gram429 box36653_10_gram430
private theorem box36653_10_gram428_checked : box36653_10_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram424_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram428_run box36653_10_gram428_left_eq box36653_10_gram428_right_eq box36653_10_gram429_checked box36653_10_gram430_checked

def box36653_10_gram424 : Tree 11 := .split 1 0x2150 0 8 (123794306852360) box36653_10_gram425 box36653_10_gram428
private theorem box36653_10_gram424_checked : box36653_10_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram424_run box36653_10_gram424_left_eq box36653_10_gram424_right_eq box36653_10_gram425_checked box36653_10_gram428_checked

private def box36653_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram423_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_10_gram431_run0 : Option (Grid 11) := box36653_10_gram431_run0Rows.map Grid.ofRows
private theorem box36653_10_gram431_run0_eq : (box36653_10_gram423_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_10_gram431_run0 := by decide +kernel

private theorem box36653_10_gram431_run : box36653_10_gram423_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_10_gram431_run0 :=
  box36653_10_gram431_run0_eq

private def box36653_10_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram431_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram431_left : Option (Grid 11) := box36653_10_gram431_leftRows.map Grid.ofRows
private theorem box36653_10_gram431_left_eq : splitChild? row36653Orientation.signs box36653_10_gram431_run0 0 0 0 8 (123794306852360) false = box36653_10_gram431_left := by decide +kernel

private def box36653_10_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram431_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram431_right : Option (Grid 11) := box36653_10_gram431_rightRows.map Grid.ofRows
private theorem box36653_10_gram431_right_eq : splitChild? row36653Orientation.signs box36653_10_gram431_run0 0 0 0 8 (123794306852360) true = box36653_10_gram431_right := by decide +kernel

private def box36653_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram431_left.bind (run row36653Orientation.signs 5 0x3210a384438031808150))).map Grid.toRows)
private def box36653_10_gram432_run0 : Option (Grid 11) := box36653_10_gram432_run0Rows.map Grid.ofRows
private theorem box36653_10_gram432_run0_eq : (box36653_10_gram431_left.bind (run row36653Orientation.signs 5 0x3210a384438031808150)) = box36653_10_gram432_run0 := by decide +kernel

private theorem box36653_10_gram432_run : box36653_10_gram431_left.bind (run row36653Orientation.signs 5 0x3210a384438031808150) = box36653_10_gram432_run0 :=
  box36653_10_gram432_run0_eq

private def box36653_10_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram432_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram432_left : Option (Grid 11) := box36653_10_gram432_leftRows.map Grid.ofRows
private theorem box36653_10_gram432_left_eq : splitChild? row36653Orientation.signs box36653_10_gram432_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram432_left := by decide +kernel

private def box36653_10_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram432_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram432_right : Option (Grid 11) := box36653_10_gram432_rightRows.map Grid.ofRows
private theorem box36653_10_gram432_right_eq : splitChild? row36653Orientation.signs box36653_10_gram432_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram432_right := by decide +kernel

private def box36653_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram432_left.bind (run row36653Orientation.signs 5 0xa285a0528210a285a185))).map Grid.toRows)
private def box36653_10_gram433_run0 : Option (Grid 11) := box36653_10_gram433_run0Rows.map Grid.ofRows
private theorem box36653_10_gram433_run0_eq : (box36653_10_gram432_left.bind (run row36653Orientation.signs 5 0xa285a0528210a285a185)) = box36653_10_gram433_run0 := by decide +kernel

private theorem box36653_10_gram433_run : box36653_10_gram432_left.bind (run row36653Orientation.signs 5 0xa285a0528210a285a185) = box36653_10_gram433_run0 :=
  box36653_10_gram433_run0_eq

private def box36653_10_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram433_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram433_left : Option (Grid 11) := box36653_10_gram433_leftRows.map Grid.ofRows
private theorem box36653_10_gram433_left_eq : splitChild? row36653Orientation.signs box36653_10_gram433_run0 0 0 0 5 (136319630653016) false = box36653_10_gram433_left := by decide +kernel

private def box36653_10_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram433_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram433_right : Option (Grid 11) := box36653_10_gram433_rightRows.map Grid.ofRows
private theorem box36653_10_gram433_right_eq : splitChild? row36653Orientation.signs box36653_10_gram433_run0 0 0 0 5 (136319630653016) true = box36653_10_gram433_right := by decide +kernel

private def box36653_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram433_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a3213180825081502150))).map Grid.toRows)
private def box36653_10_gram434_run0 : Option (Grid 11) := box36653_10_gram434_run0Rows.map Grid.ofRows
private theorem box36653_10_gram434_run0_eq : (box36653_10_gram433_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a3213180825081502150)) = box36653_10_gram434_run0 := by decide +kernel

private def box36653_10_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram434_run0.bind (run row36653Orientation.signs 5 0xa085a083a051a321a120))).map Grid.toRows)
private def box36653_10_gram434_run8 : Option (Grid 11) := box36653_10_gram434_run8Rows.map Grid.ofRows
private theorem box36653_10_gram434_run8_eq : (box36653_10_gram434_run0.bind (run row36653Orientation.signs 5 0xa085a083a051a321a120)) = box36653_10_gram434_run8 := by decide +kernel

private theorem box36653_10_gram434_run : box36653_10_gram433_left.bind (run row36653Orientation.signs 13 0xa085a083a051a321a120a285a185a083a3213180825081502150) = box36653_10_gram434_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a083a051a321a120a285a185a083a3213180825081502150 box36653_10_gram434_run0_eq (box36653_10_gram434_run8_eq)

def box36653_10_gram434 : Tree 11 := .close 13 0xa085a083a051a321a120a285a185a083a3213180825081502150
private theorem box36653_10_gram434_checked : box36653_10_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram433_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram434_run (by decide +kernel)

private def box36653_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram433_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285a185a083a32154803180825081502150))).map Grid.toRows)
private def box36653_10_gram435_run0 : Option (Grid 11) := box36653_10_gram435_run0Rows.map Grid.ofRows
private theorem box36653_10_gram435_run0_eq : (box36653_10_gram433_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285a185a083a32154803180825081502150)) = box36653_10_gram435_run0 := by decide +kernel

private def box36653_10_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram435_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285))).map Grid.toRows)
private def box36653_10_gram435_run8 : Option (Grid 11) := box36653_10_gram435_run8Rows.map Grid.ofRows
private theorem box36653_10_gram435_run8_eq : (box36653_10_gram435_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285)) = box36653_10_gram435_run8 := by decide +kernel

private def box36653_10_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram435_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a051))).map Grid.toRows)
private def box36653_10_gram435_run16 : Option (Grid 11) := box36653_10_gram435_run16Rows.map Grid.ofRows
private theorem box36653_10_gram435_run16_eq : (box36653_10_gram435_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a051)) = box36653_10_gram435_run16 := by decide +kernel

private theorem box36653_10_gram435_run : box36653_10_gram433_right.bind (run row36653Orientation.signs 21 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285a185a083a32154803180825081502150) = box36653_10_gram435_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285a185a083a32154803180825081502150 box36653_10_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285 box36653_10_gram435_run8_eq (box36653_10_gram435_run16_eq))

def box36653_10_gram435 : Tree 11 := .close 21 0x80a5a085a054a083a0515431a3215320a1203120321053a8a285a185a083a32154803180825081502150
private theorem box36653_10_gram435_checked : box36653_10_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram433_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram435_run (by decide +kernel)

def box36653_10_gram433 : Tree 11 := .split 5 0xa285a0528210a285a185 0 5 (136319630653016) box36653_10_gram434 box36653_10_gram435
private theorem box36653_10_gram433_checked : box36653_10_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram432_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram433_run box36653_10_gram433_left_eq box36653_10_gram433_right_eq box36653_10_gram434_checked box36653_10_gram435_checked

private def box36653_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram432_right.bind (run row36653Orientation.signs 6 0x3260a085a05253a8a2858250))).map Grid.toRows)
private def box36653_10_gram436_run0 : Option (Grid 11) := box36653_10_gram436_run0Rows.map Grid.ofRows
private theorem box36653_10_gram436_run0_eq : (box36653_10_gram432_right.bind (run row36653Orientation.signs 6 0x3260a085a05253a8a2858250)) = box36653_10_gram436_run0 := by decide +kernel

private theorem box36653_10_gram436_run : box36653_10_gram432_right.bind (run row36653Orientation.signs 6 0x3260a085a05253a8a2858250) = box36653_10_gram436_run0 :=
  box36653_10_gram436_run0_eq

private def box36653_10_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram436_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram436_left : Option (Grid 11) := box36653_10_gram436_leftRows.map Grid.ofRows
private theorem box36653_10_gram436_left_eq : splitChild? row36653Orientation.signs box36653_10_gram436_run0 0 0 0 5 (136319630653016) false = box36653_10_gram436_left := by decide +kernel

private def box36653_10_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram436_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram436_right : Option (Grid 11) := box36653_10_gram436_rightRows.map Grid.ofRows
private theorem box36653_10_gram436_right_eq : splitChild? row36653Orientation.signs box36653_10_gram436_run0 0 0 0 5 (136319630653016) true = box36653_10_gram436_right := by decide +kernel

private def box36653_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram436_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a083a3215380a1803180815021505320))).map Grid.toRows)
private def box36653_10_gram437_run0 : Option (Grid 11) := box36653_10_gram437_run0Rows.map Grid.ofRows
private theorem box36653_10_gram437_run0_eq : (box36653_10_gram436_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a083a3215380a1803180815021505320)) = box36653_10_gram437_run0 := by decide +kernel

private def box36653_10_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram437_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085))).map Grid.toRows)
private def box36653_10_gram437_run8 : Option (Grid 11) := box36653_10_gram437_run8Rows.map Grid.ofRows
private theorem box36653_10_gram437_run8_eq : (box36653_10_gram437_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085)) = box36653_10_gram437_run8 := by decide +kernel

private theorem box36653_10_gram437_run : box36653_10_gram436_left.bind (run row36653Orientation.signs 11 0x30a5a385a085a083a3215380a1803180815021505320) = box36653_10_gram437_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x30a5a385a085a083a3215380a1803180815021505320 box36653_10_gram437_run0_eq (box36653_10_gram437_run8_eq)

def box36653_10_gram437 : Tree 11 := .close 11 0x30a5a385a085a083a3215380a1803180815021505320
private theorem box36653_10_gram437_checked : box36653_10_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram436_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram437_run (by decide +kernel)

private def box36653_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram436_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083a321a180318081502150))).map Grid.toRows)
private def box36653_10_gram438_run0 : Option (Grid 11) := box36653_10_gram438_run0Rows.map Grid.ofRows
private theorem box36653_10_gram438_run0_eq : (box36653_10_gram436_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083a321a180318081502150)) = box36653_10_gram438_run0 := by decide +kernel

private def box36653_10_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram438_run0.bind (run row36653Orientation.signs 2 0x83a0a380))).map Grid.toRows)
private def box36653_10_gram438_run8 : Option (Grid 11) := box36653_10_gram438_run8Rows.map Grid.ofRows
private theorem box36653_10_gram438_run8_eq : (box36653_10_gram438_run0.bind (run row36653Orientation.signs 2 0x83a0a380)) = box36653_10_gram438_run8 := by decide +kernel

private theorem box36653_10_gram438_run : box36653_10_gram436_right.bind (run row36653Orientation.signs 10 0x83a0a380a340a085a083a321a180318081502150) = box36653_10_gram438_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x83a0a380a340a085a083a321a180318081502150 box36653_10_gram438_run0_eq (box36653_10_gram438_run8_eq)

def box36653_10_gram438 : Tree 11 := .close 10 0x83a0a380a340a085a083a321a180318081502150
private theorem box36653_10_gram438_checked : box36653_10_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram436_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram438_run (by decide +kernel)

def box36653_10_gram436 : Tree 11 := .split 6 0x3260a085a05253a8a2858250 0 5 (136319630653016) box36653_10_gram437 box36653_10_gram438
private theorem box36653_10_gram436_checked : box36653_10_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram432_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram436_run box36653_10_gram436_left_eq box36653_10_gram436_right_eq box36653_10_gram437_checked box36653_10_gram438_checked

def box36653_10_gram432 : Tree 11 := .split 5 0x3210a384438031808150 5 8 (-111268983051704) box36653_10_gram433 box36653_10_gram436
private theorem box36653_10_gram432_checked : box36653_10_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram432_run box36653_10_gram432_left_eq box36653_10_gram432_right_eq box36653_10_gram433_checked box36653_10_gram436_checked

private def box36653_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram431_right.bind (run row36653Orientation.signs 8 0xa38443805320321040836052658031808150))).map Grid.toRows)
private def box36653_10_gram439_run0 : Option (Grid 11) := box36653_10_gram439_run0Rows.map Grid.ofRows
private theorem box36653_10_gram439_run0_eq : (box36653_10_gram431_right.bind (run row36653Orientation.signs 8 0xa38443805320321040836052658031808150)) = box36653_10_gram439_run0 := by decide +kernel

private def box36653_10_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram439_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_10_gram439_run8 : Option (Grid 11) := box36653_10_gram439_run8Rows.map Grid.ofRows
private theorem box36653_10_gram439_run8_eq : (box36653_10_gram439_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_10_gram439_run8 := by decide +kernel

private theorem box36653_10_gram439_run : box36653_10_gram431_right.bind (run row36653Orientation.signs 9 0xa38443805320321040836052658031808150) = box36653_10_gram439_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38443805320321040836052658031808150 box36653_10_gram439_run0_eq (box36653_10_gram439_run8_eq)

private def box36653_10_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram439_run8 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram439_left : Option (Grid 11) := box36653_10_gram439_leftRows.map Grid.ofRows
private theorem box36653_10_gram439_left_eq : splitChild? row36653Orientation.signs box36653_10_gram439_run8 0 0 5 8 (-111268983051704) false = box36653_10_gram439_left := by decide +kernel

private def box36653_10_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram439_run8 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram439_right : Option (Grid 11) := box36653_10_gram439_rightRows.map Grid.ofRows
private theorem box36653_10_gram439_right_eq : splitChild? row36653Orientation.signs box36653_10_gram439_run8 0 0 5 8 (-111268983051704) true = box36653_10_gram439_right := by decide +kernel

private def box36653_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram439_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380536053a840856052658031808150))).map Grid.toRows)
private def box36653_10_gram440_run0 : Option (Grid 11) := box36653_10_gram440_run0Rows.map Grid.ofRows
private theorem box36653_10_gram440_run0_eq : (box36653_10_gram439_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380536053a840856052658031808150)) = box36653_10_gram440_run0 := by decide +kernel

private def box36653_10_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram440_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a3545431))).map Grid.toRows)
private def box36653_10_gram440_run8 : Option (Grid 11) := box36653_10_gram440_run8Rows.map Grid.ofRows
private theorem box36653_10_gram440_run8_eq : (box36653_10_gram440_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a3545431)) = box36653_10_gram440_run8 := by decide +kernel

private theorem box36653_10_gram440_run : box36653_10_gram439_left.bind (run row36653Orientation.signs 14 0x53213250315053a8a35454314380536053a840856052658031808150) = box36653_10_gram440_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53213250315053a8a35454314380536053a840856052658031808150 box36653_10_gram440_run0_eq (box36653_10_gram440_run8_eq)

def box36653_10_gram440 : Tree 11 := .close 14 0x53213250315053a8a35454314380536053a840856052658031808150
private theorem box36653_10_gram440_checked : box36653_10_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram439_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram440_run (by decide +kernel)

private def box36653_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram439_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram441_run0 : Option (Grid 11) := box36653_10_gram441_run0Rows.map Grid.ofRows
private theorem box36653_10_gram441_run0_eq : (box36653_10_gram439_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram441_run0 := by decide +kernel

private theorem box36653_10_gram441_run : box36653_10_gram439_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram441_run0 :=
  box36653_10_gram441_run0_eq

private def box36653_10_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram441_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram441_left : Option (Grid 11) := box36653_10_gram441_leftRows.map Grid.ofRows
private theorem box36653_10_gram441_left_eq : splitChild? row36653Orientation.signs box36653_10_gram441_run0 0 0 0 5 (136319630653016) false = box36653_10_gram441_left := by decide +kernel

private def box36653_10_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram441_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram441_right : Option (Grid 11) := box36653_10_gram441_rightRows.map Grid.ofRows
private theorem box36653_10_gram441_right_eq : splitChild? row36653Orientation.signs box36653_10_gram441_run0 0 0 0 5 (136319630653016) true = box36653_10_gram441_right := by decide +kernel

private def box36653_10_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram441_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380318053608150))).map Grid.toRows)
private def box36653_10_gram442_run0 : Option (Grid 11) := box36653_10_gram442_run0Rows.map Grid.ofRows
private theorem box36653_10_gram442_run0_eq : (box36653_10_gram441_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380318053608150)) = box36653_10_gram442_run0 := by decide +kernel

private theorem box36653_10_gram442_run : box36653_10_gram441_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380318053608150) = box36653_10_gram442_run0 :=
  box36653_10_gram442_run0_eq

def box36653_10_gram442 : Tree 11 := .close 8 0x83a5a385a35454315380318053608150
private theorem box36653_10_gram442_checked : box36653_10_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram441_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram442_run (by decide +kernel)

private def box36653_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram441_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150))).map Grid.toRows)
private def box36653_10_gram443_run0 : Option (Grid 11) := box36653_10_gram443_run0Rows.map Grid.ofRows
private theorem box36653_10_gram443_run0_eq : (box36653_10_gram441_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150)) = box36653_10_gram443_run0 := by decide +kernel

private def box36653_10_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram443_run0.bind (run row36653Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36653_10_gram443_run8 : Option (Grid 11) := box36653_10_gram443_run8Rows.map Grid.ofRows
private theorem box36653_10_gram443_run8_eq : (box36653_10_gram443_run0.bind (run row36653Orientation.signs 1 0x5321)) = box36653_10_gram443_run8 := by decide +kernel

private theorem box36653_10_gram443_run : box36653_10_gram441_right.bind (run row36653Orientation.signs 9 0x53213250315053a8a3545431318053608150) = box36653_10_gram443_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53213250315053a8a3545431318053608150 box36653_10_gram443_run0_eq (box36653_10_gram443_run8_eq)

def box36653_10_gram443 : Tree 11 := .close 9 0x53213250315053a8a3545431318053608150
private theorem box36653_10_gram443_checked : box36653_10_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram441_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram443_run (by decide +kernel)

def box36653_10_gram441 : Tree 11 := .split 1 0x53a8 0 5 (136319630653016) box36653_10_gram442 box36653_10_gram443
private theorem box36653_10_gram441_checked : box36653_10_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram439_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram441_run box36653_10_gram441_left_eq box36653_10_gram441_right_eq box36653_10_gram442_checked box36653_10_gram443_checked

def box36653_10_gram439 : Tree 11 := .split 9 0xa38443805320321040836052658031808150 5 8 (-111268983051704) box36653_10_gram440 box36653_10_gram441
private theorem box36653_10_gram439_checked : box36653_10_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram431_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram439_run box36653_10_gram439_left_eq box36653_10_gram439_right_eq box36653_10_gram440_checked box36653_10_gram441_checked

def box36653_10_gram431 : Tree 11 := .split 2 0x40512150 0 8 (123794306852360) box36653_10_gram432 box36653_10_gram439
private theorem box36653_10_gram431_checked : box36653_10_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram423_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram431_run box36653_10_gram431_left_eq box36653_10_gram431_right_eq box36653_10_gram432_checked box36653_10_gram439_checked

def box36653_10_gram423 : Tree 11 := .split 0 0x0 0 5 (123794306852360) box36653_10_gram424 box36653_10_gram431
private theorem box36653_10_gram423_checked : box36653_10_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram409_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram423_run box36653_10_gram423_left_eq box36653_10_gram423_right_eq box36653_10_gram424_checked box36653_10_gram431_checked

def box36653_10_gram409 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram410 box36653_10_gram423
private theorem box36653_10_gram409_checked : box36653_10_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram399_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram409_run box36653_10_gram409_left_eq box36653_10_gram409_right_eq box36653_10_gram410_checked box36653_10_gram423_checked

def box36653_10_gram399 : Tree 11 := .split 0 0x0 5 8 (-148844954453674) box36653_10_gram400 box36653_10_gram409
private theorem box36653_10_gram399_checked : box36653_10_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram398_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram399_run box36653_10_gram399_left_eq box36653_10_gram399_right_eq box36653_10_gram400_checked box36653_10_gram409_checked

private def box36653_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram398_right.bind (run row36653Orientation.signs 4 0x4083815281308210))).map Grid.toRows)
private def box36653_10_gram444_run0 : Option (Grid 11) := box36653_10_gram444_run0Rows.map Grid.ofRows
private theorem box36653_10_gram444_run0_eq : (box36653_10_gram398_right.bind (run row36653Orientation.signs 4 0x4083815281308210)) = box36653_10_gram444_run0 := by decide +kernel

private theorem box36653_10_gram444_run : box36653_10_gram398_right.bind (run row36653Orientation.signs 4 0x4083815281308210) = box36653_10_gram444_run0 :=
  box36653_10_gram444_run0_eq

private def box36653_10_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram444_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram444_left : Option (Grid 11) := box36653_10_gram444_leftRows.map Grid.ofRows
private theorem box36653_10_gram444_left_eq : splitChild? row36653Orientation.signs box36653_10_gram444_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram444_left := by decide +kernel

private def box36653_10_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram444_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram444_right : Option (Grid 11) := box36653_10_gram444_rightRows.map Grid.ofRows
private theorem box36653_10_gram444_right_eq : splitChild? row36653Orientation.signs box36653_10_gram444_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram444_right := by decide +kernel

private def box36653_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram444_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210421082a5a68540855362615260526580))).map Grid.toRows)
private def box36653_10_gram445_run0 : Option (Grid 11) := box36653_10_gram445_run0Rows.map Grid.ofRows
private theorem box36653_10_gram445_run0_eq : (box36653_10_gram444_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210421082a5a68540855362615260526580)) = box36653_10_gram445_run0 := by decide +kernel

private def box36653_10_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210))).map Grid.toRows)
private def box36653_10_gram445_run8 : Option (Grid 11) := box36653_10_gram445_run8Rows.map Grid.ofRows
private theorem box36653_10_gram445_run8_eq : (box36653_10_gram445_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210)) = box36653_10_gram445_run8 := by decide +kernel

private def box36653_10_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a364))).map Grid.toRows)
private def box36653_10_gram445_run16 : Option (Grid 11) := box36653_10_gram445_run16Rows.map Grid.ofRows
private theorem box36653_10_gram445_run16_eq : (box36653_10_gram445_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a364)) = box36653_10_gram445_run16 := by decide +kernel

private def box36653_10_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354))).map Grid.toRows)
private def box36653_10_gram445_run24 : Option (Grid 11) := box36653_10_gram445_run24Rows.map Grid.ofRows
private theorem box36653_10_gram445_run24_eq : (box36653_10_gram445_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354)) = box36653_10_gram445_run24 := by decide +kernel

private def box36653_10_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a1838153543132603160))).map Grid.toRows)
private def box36653_10_gram445_run32 : Option (Grid 11) := box36653_10_gram445_run32Rows.map Grid.ofRows
private theorem box36653_10_gram445_run32_eq : (box36653_10_gram445_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a1838153543132603160)) = box36653_10_gram445_run32 := by decide +kernel

private def box36653_10_gram445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184))).map Grid.toRows)
private def box36653_10_gram445_run40 : Option (Grid 11) := box36653_10_gram445_run40Rows.map Grid.ofRows
private theorem box36653_10_gram445_run40_eq : (box36653_10_gram445_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184)) = box36653_10_gram445_run40 := by decide +kernel

private def box36653_10_gram445_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a0515431))).map Grid.toRows)
private def box36653_10_gram445_run48 : Option (Grid 11) := box36653_10_gram445_run48Rows.map Grid.ofRows
private theorem box36653_10_gram445_run48_eq : (box36653_10_gram445_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a0515431)) = box36653_10_gram445_run48 := by decide +kernel

private def box36653_10_gram445_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run48.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354))).map Grid.toRows)
private def box36653_10_gram445_run56 : Option (Grid 11) := box36653_10_gram445_run56Rows.map Grid.ofRows
private theorem box36653_10_gram445_run56_eq : (box36653_10_gram445_run48.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354)) = box36653_10_gram445_run56 := by decide +kernel

private def box36653_10_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run56.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320))).map Grid.toRows)
private def box36653_10_gram445_run64 : Option (Grid 11) := box36653_10_gram445_run64Rows.map Grid.ofRows
private theorem box36653_10_gram445_run64_eq : (box36653_10_gram445_run56.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a4825431803142a031605320)) = box36653_10_gram445_run64 := by decide +kernel

private def box36653_10_gram445_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram445_run64.bind (run row36653Orientation.signs 5 0x813081a531a553a4a154))).map Grid.toRows)
private def box36653_10_gram445_run72 : Option (Grid 11) := box36653_10_gram445_run72Rows.map Grid.ofRows
private theorem box36653_10_gram445_run72_eq : (box36653_10_gram445_run64.bind (run row36653Orientation.signs 5 0x813081a531a553a4a154)) = box36653_10_gram445_run72 := by decide +kernel

private theorem box36653_10_gram445_run : box36653_10_gram444_left.bind (run row36653Orientation.signs 77 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210421082a5a68540855362615260526580) = box36653_10_gram445_run72 :=
  run_from_eq row36653Orientation.signs 8 69 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210421082a5a68540855362615260526580 box36653_10_gram445_run0_eq (run_from_eq row36653Orientation.signs 8 61 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210 box36653_10_gram445_run8_eq (run_from_eq row36653Orientation.signs 8 53 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a364 box36653_10_gram445_run16_eq (run_from_eq row36653Orientation.signs 8 45 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354 box36653_10_gram445_run24_eq (run_from_eq row36653Orientation.signs 8 37 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a1838153543132603160 box36653_10_gram445_run32_eq (run_from_eq row36653Orientation.signs 8 29 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184 box36653_10_gram445_run40_eq (run_from_eq row36653Orientation.signs 8 21 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a0515431 box36653_10_gram445_run48_eq (run_from_eq row36653Orientation.signs 8 13 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354 box36653_10_gram445_run56_eq (run_from_eq row36653Orientation.signs 8 5 0x813081a531a553a4a154a1838153a4825431803142a031605320 box36653_10_gram445_run64_eq (box36653_10_gram445_run72_eq)))))))))

def box36653_10_gram445 : Tree 11 := .close 77 0x813081a531a553a4a154a1838153a4825431803142a031605320821032a8428643a5438553a46184a354a2545083a063815321536052a051543131608230532032a8a685438553a46184a354a254a154a18381535431326031606520532032a84286438553a46184a354a254815253608260641053a84286a36460526431438031606520612054108210421082a5a68540855362615260526580
private theorem box36653_10_gram445_checked : box36653_10_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram444_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram445_run (by decide +kernel)

private theorem box36653_10_gram446_run : box36653_10_gram444_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram444_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram444_right

private def box36653_10_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram444_right 0 0 0 8 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram446_left : Option (Grid 11) := box36653_10_gram446_leftRows.map Grid.ofRows
private theorem box36653_10_gram446_left_eq : splitChild? row36653Orientation.signs box36653_10_gram444_right 0 0 0 8 (173895602054986) false = box36653_10_gram446_left := by decide +kernel

private def box36653_10_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram444_right 0 0 0 8 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram446_right : Option (Grid 11) := box36653_10_gram446_rightRows.map Grid.ofRows
private theorem box36653_10_gram446_right_eq : splitChild? row36653Orientation.signs box36653_10_gram444_right 0 0 0 8 (173895602054986) true = box36653_10_gram446_right := by decide +kernel

private def box36653_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram446_left.bind (run row36653Orientation.signs 6 0xa083a3844380408343803180))).map Grid.toRows)
private def box36653_10_gram447_run0 : Option (Grid 11) := box36653_10_gram447_run0Rows.map Grid.ofRows
private theorem box36653_10_gram447_run0_eq : (box36653_10_gram446_left.bind (run row36653Orientation.signs 6 0xa083a3844380408343803180)) = box36653_10_gram447_run0 := by decide +kernel

private theorem box36653_10_gram447_run : box36653_10_gram446_left.bind (run row36653Orientation.signs 6 0xa083a3844380408343803180) = box36653_10_gram447_run0 :=
  box36653_10_gram447_run0_eq

private def box36653_10_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram447_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram447_left : Option (Grid 11) := box36653_10_gram447_leftRows.map Grid.ofRows
private theorem box36653_10_gram447_left_eq : splitChild? row36653Orientation.signs box36653_10_gram447_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram447_left := by decide +kernel

private def box36653_10_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram447_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram447_right : Option (Grid 11) := box36653_10_gram447_rightRows.map Grid.ofRows
private theorem box36653_10_gram447_right_eq : splitChild? row36653Orientation.signs box36653_10_gram447_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram447_right := by decide +kernel

private def box36653_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram447_left.bind (run row36653Orientation.signs 8 0x5032326032505063506260526530532053a832a8a285a3608210a086a685605265808150))).map Grid.toRows)
private def box36653_10_gram448_run0 : Option (Grid 11) := box36653_10_gram448_run0Rows.map Grid.ofRows
private theorem box36653_10_gram448_run0_eq : (box36653_10_gram447_left.bind (run row36653Orientation.signs 8 0x5032326032505063506260526530532053a832a8a285a3608210a086a685605265808150)) = box36653_10_gram448_run0 := by decide +kernel

private def box36653_10_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram448_run0.bind (run row36653Orientation.signs 8 0x5032326032505063506260526530532053a832a8))).map Grid.toRows)
private def box36653_10_gram448_run8 : Option (Grid 11) := box36653_10_gram448_run8Rows.map Grid.ofRows
private theorem box36653_10_gram448_run8_eq : (box36653_10_gram448_run0.bind (run row36653Orientation.signs 8 0x5032326032505063506260526530532053a832a8)) = box36653_10_gram448_run8 := by decide +kernel

private def box36653_10_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram448_run8.bind (run row36653Orientation.signs 2 0x50323260))).map Grid.toRows)
private def box36653_10_gram448_run16 : Option (Grid 11) := box36653_10_gram448_run16Rows.map Grid.ofRows
private theorem box36653_10_gram448_run16_eq : (box36653_10_gram448_run8.bind (run row36653Orientation.signs 2 0x50323260)) = box36653_10_gram448_run16 := by decide +kernel

private theorem box36653_10_gram448_run : box36653_10_gram447_left.bind (run row36653Orientation.signs 18 0x5032326032505063506260526530532053a832a8a285a3608210a086a685605265808150) = box36653_10_gram448_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5032326032505063506260526530532053a832a8a285a3608210a086a685605265808150 box36653_10_gram448_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5032326032505063506260526530532053a832a8 box36653_10_gram448_run8_eq (box36653_10_gram448_run16_eq))

def box36653_10_gram448 : Tree 11 := .close 18 0x5032326032505063506260526530532053a832a8a285a3608210a086a685605265808150
private theorem box36653_10_gram448_checked : box36653_10_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram447_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram448_run (by decide +kernel)

private def box36653_10_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram447_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram449_run0 : Option (Grid 11) := box36653_10_gram449_run0Rows.map Grid.ofRows
private theorem box36653_10_gram449_run0_eq : (box36653_10_gram447_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram449_run0 := by decide +kernel

private theorem box36653_10_gram449_run : box36653_10_gram447_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram449_run0 :=
  box36653_10_gram449_run0_eq

private def box36653_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram449_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram449_left : Option (Grid 11) := box36653_10_gram449_leftRows.map Grid.ofRows
private theorem box36653_10_gram449_left_eq : splitChild? row36653Orientation.signs box36653_10_gram449_run0 0 0 0 5 (123794306852360) false = box36653_10_gram449_left := by decide +kernel

private def box36653_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram449_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram449_right : Option (Grid 11) := box36653_10_gram449_rightRows.map Grid.ofRows
private theorem box36653_10_gram449_right_eq : splitChild? row36653Orientation.signs box36653_10_gram449_run0 0 0 0 5 (123794306852360) true = box36653_10_gram449_right := by decide +kernel

private def box36653_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram449_left.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543131204286a2853285536082104210605265808150215054105310))).map Grid.toRows)
private def box36653_10_gram450_run0 : Option (Grid 11) := box36653_10_gram450_run0Rows.map Grid.ofRows
private theorem box36653_10_gram450_run0_eq : (box36653_10_gram449_left.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543131204286a2853285536082104210605265808150215054105310)) = box36653_10_gram450_run0 := by decide +kernel

private def box36653_10_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram450_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543131204286a28532855360))).map Grid.toRows)
private def box36653_10_gram450_run8 : Option (Grid 11) := box36653_10_gram450_run8Rows.map Grid.ofRows
private theorem box36653_10_gram450_run8_eq : (box36653_10_gram450_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543131204286a28532855360)) = box36653_10_gram450_run8 := by decide +kernel

private def box36653_10_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram450_run8.bind (run row36653Orientation.signs 3 0x532053a832a8))).map Grid.toRows)
private def box36653_10_gram450_run16 : Option (Grid 11) := box36653_10_gram450_run16Rows.map Grid.ofRows
private theorem box36653_10_gram450_run16_eq : (box36653_10_gram450_run8.bind (run row36653Orientation.signs 3 0x532053a832a8)) = box36653_10_gram450_run16 := by decide +kernel

private theorem box36653_10_gram450_run : box36653_10_gram449_left.bind (run row36653Orientation.signs 19 0x532053a832a8a354a342543131204286a2853285536082104210605265808150215054105310) = box36653_10_gram450_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x532053a832a8a354a342543131204286a2853285536082104210605265808150215054105310 box36653_10_gram450_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a832a8a354a342543131204286a28532855360 box36653_10_gram450_run8_eq (box36653_10_gram450_run16_eq))

def box36653_10_gram450 : Tree 11 := .close 19 0x532053a832a8a354a342543131204286a2853285536082104210605265808150215054105310
private theorem box36653_10_gram450_checked : box36653_10_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram449_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram450_run (by decide +kernel)

private def box36653_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram449_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a3544380a3605360541053108210a6854085605265808150))).map Grid.toRows)
private def box36653_10_gram451_run0 : Option (Grid 11) := box36653_10_gram451_run0Rows.map Grid.ofRows
private theorem box36653_10_gram451_run0_eq : (box36653_10_gram449_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a3544380a3605360541053108210a6854085605265808150)) = box36653_10_gram451_run0 := by decide +kernel

private def box36653_10_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram451_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a3544380a3605360))).map Grid.toRows)
private def box36653_10_gram451_run8 : Option (Grid 11) := box36653_10_gram451_run8Rows.map Grid.ofRows
private theorem box36653_10_gram451_run8_eq : (box36653_10_gram451_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a3544380a3605360)) = box36653_10_gram451_run8 := by decide +kernel

private def box36653_10_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram451_run8.bind (run row36653Orientation.signs 1 0x5032))).map Grid.toRows)
private def box36653_10_gram451_run16 : Option (Grid 11) := box36653_10_gram451_run16Rows.map Grid.ofRows
private theorem box36653_10_gram451_run16_eq : (box36653_10_gram451_run8.bind (run row36653Orientation.signs 1 0x5032)) = box36653_10_gram451_run16 := by decide +kernel

private theorem box36653_10_gram451_run : box36653_10_gram449_right.bind (run row36653Orientation.signs 17 0x5032325053a832a8a285a3544380a3605360541053108210a6854085605265808150) = box36653_10_gram451_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5032325053a832a8a285a3544380a3605360541053108210a6854085605265808150 box36653_10_gram451_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x5032325053a832a8a285a3544380a3605360 box36653_10_gram451_run8_eq (box36653_10_gram451_run16_eq))

def box36653_10_gram451 : Tree 11 := .close 17 0x5032325053a832a8a285a3544380a3605360541053108210a6854085605265808150
private theorem box36653_10_gram451_checked : box36653_10_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram449_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram451_run (by decide +kernel)

def box36653_10_gram449 : Tree 11 := .split 1 0x53a8 0 5 (123794306852360) box36653_10_gram450 box36653_10_gram451
private theorem box36653_10_gram449_checked : box36653_10_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram447_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram449_run box36653_10_gram449_left_eq box36653_10_gram449_right_eq box36653_10_gram450_checked box36653_10_gram451_checked

def box36653_10_gram447 : Tree 11 := .split 6 0xa083a3844380408343803180 5 8 (-123794306852361) box36653_10_gram448 box36653_10_gram449
private theorem box36653_10_gram447_checked : box36653_10_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram446_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram447_run box36653_10_gram447_left_eq box36653_10_gram447_right_eq box36653_10_gram448_checked box36653_10_gram449_checked

private def box36653_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram446_right.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a285408553628152615260526580438081308210))).map Grid.toRows)
private def box36653_10_gram452_run0 : Option (Grid 11) := box36653_10_gram452_run0Rows.map Grid.ofRows
private theorem box36653_10_gram452_run0_eq : (box36653_10_gram446_right.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a285408553628152615260526580438081308210)) = box36653_10_gram452_run0 := by decide +kernel

private def box36653_10_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram452_run0.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a2854085))).map Grid.toRows)
private def box36653_10_gram452_run8 : Option (Grid 11) := box36653_10_gram452_run8Rows.map Grid.ofRows
private theorem box36653_10_gram452_run8_eq : (box36653_10_gram452_run0.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a2854085)) = box36653_10_gram452_run8 := by decide +kernel

private def box36653_10_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram452_run8.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360))).map Grid.toRows)
private def box36653_10_gram452_run16 : Option (Grid 11) := box36653_10_gram452_run16Rows.map Grid.ofRows
private theorem box36653_10_gram452_run16_eq : (box36653_10_gram452_run8.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360)) = box36653_10_gram452_run16 := by decide +kernel

private def box36653_10_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram452_run16.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a8))).map Grid.toRows)
private def box36653_10_gram452_run24 : Option (Grid 11) := box36653_10_gram452_run24Rows.map Grid.ofRows
private theorem box36653_10_gram452_run24_eq : (box36653_10_gram452_run16.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a8)) = box36653_10_gram452_run24 := by decide +kernel

private def box36653_10_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram452_run24.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a285))).map Grid.toRows)
private def box36653_10_gram452_run32 : Option (Grid 11) := box36653_10_gram452_run32Rows.map Grid.ofRows
private theorem box36653_10_gram452_run32_eq : (box36653_10_gram452_run24.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a285)) = box36653_10_gram452_run32 := by decide +kernel

private def box36653_10_gram452_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram452_run32.bind (run row36653Orientation.signs 1 0x2053))).map Grid.toRows)
private def box36653_10_gram452_run40 : Option (Grid 11) := box36653_10_gram452_run40Rows.map Grid.ofRows
private theorem box36653_10_gram452_run40_eq : (box36653_10_gram452_run32.bind (run row36653Orientation.signs 1 0x2053)) = box36653_10_gram452_run40 := by decide +kernel

private theorem box36653_10_gram452_run : box36653_10_gram446_right.bind (run row36653Orientation.signs 41 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a285408553628152615260526580438081308210) = box36653_10_gram452_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a285408553628152615260526580438081308210 box36653_10_gram452_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a2854085 box36653_10_gram452_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360 box36653_10_gram452_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a8 box36653_10_gram452_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x20535062503265313160532053a832a8a285 box36653_10_gram452_run32_eq (box36653_10_gram452_run40_eq)))))

def box36653_10_gram452 : Tree 11 := .close 41 0x20535062503265313160532053a832a8a2856184a3546453815354313160823053a832a8a2856184a3426431438031805360326064306120821042104286a285408553628152615260526580438081308210
private theorem box36653_10_gram452_checked : box36653_10_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram446_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram452_run (by decide +kernel)

def box36653_10_gram446 : Tree 11 := .split 0 0x0 0 8 (173895602054986) box36653_10_gram447 box36653_10_gram452
private theorem box36653_10_gram446_checked : box36653_10_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram444_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram446_run box36653_10_gram446_left_eq box36653_10_gram446_right_eq box36653_10_gram447_checked box36653_10_gram452_checked

def box36653_10_gram444 : Tree 11 := .split 4 0x4083815281308210 5 8 (-148844954453674) box36653_10_gram445 box36653_10_gram446
private theorem box36653_10_gram444_checked : box36653_10_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram398_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram444_run box36653_10_gram444_left_eq box36653_10_gram444_right_eq box36653_10_gram445_checked box36653_10_gram446_checked

def box36653_10_gram398 : Tree 11 := .split 1 0x2150 0 8 (148844954453673) box36653_10_gram399 box36653_10_gram444
theorem box36653_10_gram398_checked : box36653_10_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram397_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram398_run box36653_10_gram398_left_eq box36653_10_gram398_right_eq box36653_10_gram399_checked box36653_10_gram444_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
