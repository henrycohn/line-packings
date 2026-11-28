module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram461_run : box36653_13_gram460_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram460_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram460_left

private def box36653_13_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram460_left 0 0 0 5 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram461_left : Option (Grid 11) := box36653_13_gram461_leftRows.map Grid.ofRows
private theorem box36653_13_gram461_left_eq : splitChild? row36653Orientation.signs box36653_13_gram460_left 0 0 0 5 (150724620255937) false = box36653_13_gram461_left := by decide +kernel

private def box36653_13_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram460_left 0 0 0 5 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram461_right : Option (Grid 11) := box36653_13_gram461_rightRows.map Grid.ofRows
private theorem box36653_13_gram461_right_eq : splitChild? row36653Orientation.signs box36653_13_gram460_left 0 0 0 5 (150724620255937) true = box36653_13_gram461_right := by decide +kernel

private def box36653_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram461_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram462_run0 : Option (Grid 11) := box36653_13_gram462_run0Rows.map Grid.ofRows
private theorem box36653_13_gram462_run0_eq : (box36653_13_gram461_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram462_run0 := by decide +kernel

private theorem box36653_13_gram462_run : box36653_13_gram461_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram462_run0 :=
  box36653_13_gram462_run0_eq

private def box36653_13_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram462_run0 0 0 0 8 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram462_left : Option (Grid 11) := box36653_13_gram462_leftRows.map Grid.ofRows
private theorem box36653_13_gram462_left_eq : splitChild? row36653Orientation.signs box36653_13_gram462_run0 0 0 0 8 (150724620255937) false = box36653_13_gram462_left := by decide +kernel

private def box36653_13_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram462_run0 0 0 0 8 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram462_right : Option (Grid 11) := box36653_13_gram462_rightRows.map Grid.ofRows
private theorem box36653_13_gram462_right_eq : splitChild? row36653Orientation.signs box36653_13_gram462_run0 0 0 0 8 (150724620255937) true = box36653_13_gram462_right := by decide +kernel

private def box36653_13_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram462_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram463_run0 : Option (Grid 11) := box36653_13_gram463_run0Rows.map Grid.ofRows
private theorem box36653_13_gram463_run0_eq : (box36653_13_gram462_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram463_run0 := by decide +kernel

private theorem box36653_13_gram463_run : box36653_13_gram462_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram463_run0 :=
  box36653_13_gram463_run0_eq

private def box36653_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram463_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram463_left : Option (Grid 11) := box36653_13_gram463_leftRows.map Grid.ofRows
private theorem box36653_13_gram463_left_eq : splitChild? row36653Orientation.signs box36653_13_gram463_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram463_left := by decide +kernel

private def box36653_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram463_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram463_right : Option (Grid 11) := box36653_13_gram463_rightRows.map Grid.ofRows
private theorem box36653_13_gram463_right_eq : splitChild? row36653Orientation.signs box36653_13_gram463_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram463_right := by decide +kernel

private def box36653_13_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram463_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a54085))).map Grid.toRows)
private def box36653_13_gram464_run0 : Option (Grid 11) := box36653_13_gram464_run0Rows.map Grid.ofRows
private theorem box36653_13_gram464_run0_eq : (box36653_13_gram463_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a54085)) = box36653_13_gram464_run0 := by decide +kernel

private theorem box36653_13_gram464_run : box36653_13_gram463_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a54085) = box36653_13_gram464_run0 :=
  box36653_13_gram464_run0_eq

private def box36653_13_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram464_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram464_left : Option (Grid 11) := box36653_13_gram464_leftRows.map Grid.ofRows
private theorem box36653_13_gram464_left_eq : splitChild? row36653Orientation.signs box36653_13_gram464_run0 0 0 0 5 (125969007956762) false = box36653_13_gram464_left := by decide +kernel

private def box36653_13_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram464_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram464_right : Option (Grid 11) := box36653_13_gram464_rightRows.map Grid.ofRows
private theorem box36653_13_gram464_right_eq : splitChild? row36653Orientation.signs box36653_13_gram464_run0 0 0 0 5 (125969007956762) true = box36653_13_gram464_right := by decide +kernel

private def box36653_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram464_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_13_gram465_run0 : Option (Grid 11) := box36653_13_gram465_run0Rows.map Grid.ofRows
private theorem box36653_13_gram465_run0_eq : (box36653_13_gram464_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_13_gram465_run0 := by decide +kernel

private theorem box36653_13_gram465_run : box36653_13_gram464_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_13_gram465_run0 :=
  box36653_13_gram465_run0_eq

private def box36653_13_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram465_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram465_left : Option (Grid 11) := box36653_13_gram465_leftRows.map Grid.ofRows
private theorem box36653_13_gram465_left_eq : splitChild? row36653Orientation.signs box36653_13_gram465_run0 0 0 0 8 (125969007956762) false = box36653_13_gram465_left := by decide +kernel

private def box36653_13_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram465_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram465_right : Option (Grid 11) := box36653_13_gram465_rightRows.map Grid.ofRows
private theorem box36653_13_gram465_right_eq : splitChild? row36653Orientation.signs box36653_13_gram465_run0 0 0 0 8 (125969007956762) true = box36653_13_gram465_right := by decide +kernel

private def box36653_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram465_left.bind (run row36653Orientation.signs 8 0xa054a05282103210a285318081508210))).map Grid.toRows)
private def box36653_13_gram466_run0 : Option (Grid 11) := box36653_13_gram466_run0Rows.map Grid.ofRows
private theorem box36653_13_gram466_run0_eq : (box36653_13_gram465_left.bind (run row36653Orientation.signs 8 0xa054a05282103210a285318081508210)) = box36653_13_gram466_run0 := by decide +kernel

private theorem box36653_13_gram466_run : box36653_13_gram465_left.bind (run row36653Orientation.signs 8 0xa054a05282103210a285318081508210) = box36653_13_gram466_run0 :=
  box36653_13_gram466_run0_eq

private def box36653_13_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram466_run0 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram466_left : Option (Grid 11) := box36653_13_gram466_leftRows.map Grid.ofRows
private theorem box36653_13_gram466_left_eq : splitChild? row36653Orientation.signs box36653_13_gram466_run0 0 0 5 8 (-175480232555113) false = box36653_13_gram466_left := by decide +kernel

private def box36653_13_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram466_run0 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram466_right : Option (Grid 11) := box36653_13_gram466_rightRows.map Grid.ofRows
private theorem box36653_13_gram466_right_eq : splitChild? row36653Orientation.signs box36653_13_gram466_run0 0 0 5 8 (-175480232555113) true = box36653_13_gram466_right := by decide +kernel

private def box36653_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram466_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a36054a882a5a68560526580))).map Grid.toRows)
private def box36653_13_gram467_run0 : Option (Grid 11) := box36653_13_gram467_run0Rows.map Grid.ofRows
private theorem box36653_13_gram467_run0_eq : (box36653_13_gram466_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a36054a882a5a68560526580)) = box36653_13_gram467_run0 := by decide +kernel

private def box36653_13_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram467_run0.bind (run row36653Orientation.signs 5 0xa520a210a28550a4a154))).map Grid.toRows)
private def box36653_13_gram467_run8 : Option (Grid 11) := box36653_13_gram467_run8Rows.map Grid.ofRows
private theorem box36653_13_gram467_run8_eq : (box36653_13_gram467_run0.bind (run row36653Orientation.signs 5 0xa520a210a28550a4a154)) = box36653_13_gram467_run8 := by decide +kernel

private theorem box36653_13_gram467_run : box36653_13_gram466_left.bind (run row36653Orientation.signs 13 0xa520a210a28550a4a154a054a083a36054a882a5a68560526580) = box36653_13_gram467_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa520a210a28550a4a154a054a083a36054a882a5a68560526580 box36653_13_gram467_run0_eq (box36653_13_gram467_run8_eq)

def box36653_13_gram467 : Tree 11 := .close 13 0xa520a210a28550a4a154a054a083a36054a882a5a68560526580
private theorem box36653_13_gram467_checked : box36653_13_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram466_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram467_run (by decide +kernel)

private def box36653_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram466_right.bind (run row36653Orientation.signs 8 0xa15050a4a154a083a051a380a360a120541040a5a0836052a32165a8a285))).map Grid.toRows)
private def box36653_13_gram468_run0 : Option (Grid 11) := box36653_13_gram468_run0Rows.map Grid.ofRows
private theorem box36653_13_gram468_run0_eq : (box36653_13_gram466_right.bind (run row36653Orientation.signs 8 0xa15050a4a154a083a051a380a360a120541040a5a0836052a32165a8a285)) = box36653_13_gram468_run0 := by decide +kernel

private def box36653_13_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram468_run0.bind (run row36653Orientation.signs 7 0xa15050a4a154a083a051a380a360))).map Grid.toRows)
private def box36653_13_gram468_run8 : Option (Grid 11) := box36653_13_gram468_run8Rows.map Grid.ofRows
private theorem box36653_13_gram468_run8_eq : (box36653_13_gram468_run0.bind (run row36653Orientation.signs 7 0xa15050a4a154a083a051a380a360)) = box36653_13_gram468_run8 := by decide +kernel

private theorem box36653_13_gram468_run : box36653_13_gram466_right.bind (run row36653Orientation.signs 15 0xa15050a4a154a083a051a380a360a120541040a5a0836052a32165a8a285) = box36653_13_gram468_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa15050a4a154a083a051a380a360a120541040a5a0836052a32165a8a285 box36653_13_gram468_run0_eq (box36653_13_gram468_run8_eq)

def box36653_13_gram468 : Tree 11 := .close 15 0xa15050a4a154a083a051a380a360a120541040a5a0836052a32165a8a285
private theorem box36653_13_gram468_checked : box36653_13_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram466_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram468_run (by decide +kernel)

def box36653_13_gram466 : Tree 11 := .split 8 0xa054a05282103210a285318081508210 5 8 (-175480232555113) box36653_13_gram467 box36653_13_gram468
private theorem box36653_13_gram466_checked : box36653_13_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram465_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram466_run box36653_13_gram466_left_eq box36653_13_gram466_right_eq box36653_13_gram467_checked box36653_13_gram468_checked

private def box36653_13_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram465_right.bind (run row36653Orientation.signs 8 0xa450a083a360a054a083a052a342438054104210a685a2854085605265808210))).map Grid.toRows)
private def box36653_13_gram469_run0 : Option (Grid 11) := box36653_13_gram469_run0Rows.map Grid.ofRows
private theorem box36653_13_gram469_run0_eq : (box36653_13_gram465_right.bind (run row36653Orientation.signs 8 0xa450a083a360a054a083a052a342438054104210a685a2854085605265808210)) = box36653_13_gram469_run0 := by decide +kernel

private def box36653_13_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram469_run0.bind (run row36653Orientation.signs 8 0xa450a083a360a054a083a052a3424380))).map Grid.toRows)
private def box36653_13_gram469_run8 : Option (Grid 11) := box36653_13_gram469_run8Rows.map Grid.ofRows
private theorem box36653_13_gram469_run8_eq : (box36653_13_gram469_run0.bind (run row36653Orientation.signs 8 0xa450a083a360a054a083a052a3424380)) = box36653_13_gram469_run8 := by decide +kernel

private theorem box36653_13_gram469_run : box36653_13_gram465_right.bind (run row36653Orientation.signs 16 0xa450a083a360a054a083a052a342438054104210a685a2854085605265808210) = box36653_13_gram469_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa450a083a360a054a083a052a342438054104210a685a2854085605265808210 box36653_13_gram469_run0_eq (box36653_13_gram469_run8_eq)

def box36653_13_gram469 : Tree 11 := .close 16 0xa450a083a360a054a083a052a342438054104210a685a2854085605265808210
private theorem box36653_13_gram469_checked : box36653_13_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram465_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram469_run (by decide +kernel)

def box36653_13_gram465 : Tree 11 := .split 2 0x81502150 0 8 (125969007956762) box36653_13_gram466 box36653_13_gram469
private theorem box36653_13_gram465_checked : box36653_13_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram464_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram465_run box36653_13_gram465_left_eq box36653_13_gram465_right_eq box36653_13_gram466_checked box36653_13_gram469_checked

private def box36653_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram464_right.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360a685a054652054104085605240516580))).map Grid.toRows)
private def box36653_13_gram470_run0 : Option (Grid 11) := box36653_13_gram470_run0Rows.map Grid.ofRows
private theorem box36653_13_gram470_run0_eq : (box36653_13_gram464_right.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360a685a054652054104085605240516580)) = box36653_13_gram470_run0 := by decide +kernel

private def box36653_13_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram470_run0.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360))).map Grid.toRows)
private def box36653_13_gram470_run8 : Option (Grid 11) := box36653_13_gram470_run8Rows.map Grid.ofRows
private theorem box36653_13_gram470_run8_eq : (box36653_13_gram470_run0.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360)) = box36653_13_gram470_run8 := by decide +kernel

private def box36653_13_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram470_run8.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a0))).map Grid.toRows)
private def box36653_13_gram470_run16 : Option (Grid 11) := box36653_13_gram470_run16Rows.map Grid.ofRows
private theorem box36653_13_gram470_run16_eq : (box36653_13_gram470_run8.bind (run row36653Orientation.signs 8 0x615061406520408680a550a46154a054a083605265a064a0)) = box36653_13_gram470_run16 := by decide +kernel

private def box36653_13_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram470_run16.bind (run row36653Orientation.signs 4 0x6150614065204086))).map Grid.toRows)
private def box36653_13_gram470_run24 : Option (Grid 11) := box36653_13_gram470_run24Rows.map Grid.ofRows
private theorem box36653_13_gram470_run24_eq : (box36653_13_gram470_run16.bind (run row36653Orientation.signs 4 0x6150614065204086)) = box36653_13_gram470_run24 := by decide +kernel

private theorem box36653_13_gram470_run : box36653_13_gram464_right.bind (run row36653Orientation.signs 28 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360a685a054652054104085605240516580) = box36653_13_gram470_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360a685a054652054104085605240516580 box36653_13_gram470_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360 box36653_13_gram470_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x615061406520408680a550a46154a054a083605265a064a0 box36653_13_gram470_run16_eq (box36653_13_gram470_run24_eq)))

def box36653_13_gram470 : Tree 11 := .close 28 0x615061406520408680a550a46154a054a083605265a064a054a0a360a450a640541040a5a083a360a685a054652054104085605240516580
private theorem box36653_13_gram470_checked : box36653_13_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram464_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram470_run (by decide +kernel)

def box36653_13_gram464 : Tree 11 := .split 7 0xa052a285a154821054a882a54085 0 5 (125969007956762) box36653_13_gram465 box36653_13_gram470
private theorem box36653_13_gram464_checked : box36653_13_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram463_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram464_run box36653_13_gram464_left_eq box36653_13_gram464_right_eq box36653_13_gram465_checked box36653_13_gram470_checked

private theorem box36653_13_gram471_run : box36653_13_gram463_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram463_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram463_right

private def box36653_13_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram463_right 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram471_left : Option (Grid 11) := box36653_13_gram471_leftRows.map Grid.ofRows
private theorem box36653_13_gram471_left_eq : splitChild? row36653Orientation.signs box36653_13_gram463_right 0 0 0 5 (125969007956762) false = box36653_13_gram471_left := by decide +kernel

private def box36653_13_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram463_right 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram471_right : Option (Grid 11) := box36653_13_gram471_rightRows.map Grid.ofRows
private theorem box36653_13_gram471_right_eq : splitChild? row36653Orientation.signs box36653_13_gram463_right 0 0 0 5 (125969007956762) true = box36653_13_gram471_right := by decide +kernel

private def box36653_13_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram471_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram472_run0 : Option (Grid 11) := box36653_13_gram472_run0Rows.map Grid.ofRows
private theorem box36653_13_gram472_run0_eq : (box36653_13_gram471_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram472_run0 := by decide +kernel

private theorem box36653_13_gram472_run : box36653_13_gram471_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram472_run0 :=
  box36653_13_gram472_run0_eq

private def box36653_13_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram472_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram472_left : Option (Grid 11) := box36653_13_gram472_leftRows.map Grid.ofRows
private theorem box36653_13_gram472_left_eq : splitChild? row36653Orientation.signs box36653_13_gram472_run0 0 0 0 8 (125969007956762) false = box36653_13_gram472_left := by decide +kernel

private def box36653_13_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram472_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram472_right : Option (Grid 11) := box36653_13_gram472_rightRows.map Grid.ofRows
private theorem box36653_13_gram472_right_eq : splitChild? row36653Orientation.signs box36653_13_gram472_run0 0 0 0 8 (125969007956762) true = box36653_13_gram472_right := by decide +kernel

private def box36653_13_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram472_left.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_13_gram473_run0 : Option (Grid 11) := box36653_13_gram473_run0Rows.map Grid.ofRows
private theorem box36653_13_gram473_run0_eq : (box36653_13_gram472_left.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_13_gram473_run0 := by decide +kernel

private theorem box36653_13_gram473_run : box36653_13_gram472_left.bind (run row36653Orientation.signs 2 0x82108150) = box36653_13_gram473_run0 :=
  box36653_13_gram473_run0_eq

private def box36653_13_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram473_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram473_left : Option (Grid 11) := box36653_13_gram473_leftRows.map Grid.ofRows
private theorem box36653_13_gram473_left_eq : splitChild? row36653Orientation.signs box36653_13_gram473_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram473_left := by decide +kernel

private def box36653_13_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram473_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram473_right : Option (Grid 11) := box36653_13_gram473_rightRows.map Grid.ofRows
private theorem box36653_13_gram473_right_eq : splitChild? row36653Orientation.signs box36653_13_gram473_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram473_right := by decide +kernel

private def box36653_13_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram473_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150))).map Grid.toRows)
private def box36653_13_gram474_run0 : Option (Grid 11) := box36653_13_gram474_run0Rows.map Grid.ofRows
private theorem box36653_13_gram474_run0_eq : (box36653_13_gram473_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150)) = box36653_13_gram474_run0 := by decide +kernel

private theorem box36653_13_gram474_run : box36653_13_gram473_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150) = box36653_13_gram474_run0 :=
  box36653_13_gram474_run0_eq

private def box36653_13_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram474_run0 0 0 0 5 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram474_left : Option (Grid 11) := box36653_13_gram474_leftRows.map Grid.ofRows
private theorem box36653_13_gram474_left_eq : splitChild? row36653Orientation.signs box36653_13_gram474_run0 0 0 0 5 (113591201807175) false = box36653_13_gram474_left := by decide +kernel

private def box36653_13_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram474_run0 0 0 0 5 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram474_right : Option (Grid 11) := box36653_13_gram474_rightRows.map Grid.ofRows
private theorem box36653_13_gram474_right_eq : splitChild? row36653Orientation.signs box36653_13_gram474_run0 0 0 0 5 (113591201807175) true = box36653_13_gram474_right := by decide +kernel

private def box36653_13_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram474_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150))).map Grid.toRows)
private def box36653_13_gram475_run0 : Option (Grid 11) := box36653_13_gram475_run0Rows.map Grid.ofRows
private theorem box36653_13_gram475_run0_eq : (box36653_13_gram474_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150)) = box36653_13_gram475_run0 := by decide +kernel

private theorem box36653_13_gram475_run : box36653_13_gram474_left.bind (run row36653Orientation.signs 8 0xa083a321a120a085a052318081502150) = box36653_13_gram475_run0 :=
  box36653_13_gram475_run0_eq

def box36653_13_gram475 : Tree 11 := .close 8 0xa083a321a120a085a052318081502150
private theorem box36653_13_gram475_checked : box36653_13_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram474_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram475_run (by decide +kernel)

private def box36653_13_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram474_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a08360524051a32165803180825081502150))).map Grid.toRows)
private def box36653_13_gram476_run0 : Option (Grid 11) := box36653_13_gram476_run0Rows.map Grid.ofRows
private theorem box36653_13_gram476_run0_eq : (box36653_13_gram474_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a08360524051a32165803180825081502150)) = box36653_13_gram476_run0 := by decide +kernel

private def box36653_13_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram476_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a083))).map Grid.toRows)
private def box36653_13_gram476_run8 : Option (Grid 11) := box36653_13_gram476_run8Rows.map Grid.ofRows
private theorem box36653_13_gram476_run8_eq : (box36653_13_gram476_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a083)) = box36653_13_gram476_run8 := by decide +kernel

private def box36653_13_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram476_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a3215480))).map Grid.toRows)
private def box36653_13_gram476_run16 : Option (Grid 11) := box36653_13_gram476_run16Rows.map Grid.ofRows
private theorem box36653_13_gram476_run16_eq : (box36653_13_gram476_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a3215480)) = box36653_13_gram476_run16 := by decide +kernel

private def box36653_13_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram476_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a0))).map Grid.toRows)
private def box36653_13_gram476_run24 : Option (Grid 11) := box36653_13_gram476_run24Rows.map Grid.ofRows
private theorem box36653_13_gram476_run24_eq : (box36653_13_gram476_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a0)) = box36653_13_gram476_run24 := by decide +kernel

private def box36653_13_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram476_run24.bind (run row36653Orientation.signs 7 0xa450541040a5a08340a25431a321))).map Grid.toRows)
private def box36653_13_gram476_run32 : Option (Grid 11) := box36653_13_gram476_run32Rows.map Grid.ofRows
private theorem box36653_13_gram476_run32_eq : (box36653_13_gram476_run24.bind (run row36653Orientation.signs 7 0xa450541040a5a08340a25431a321)) = box36653_13_gram476_run32 := by decide +kernel

private theorem box36653_13_gram476_run : box36653_13_gram474_right.bind (run row36653Orientation.signs 39 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a08360524051a32165803180825081502150) = box36653_13_gram476_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a08360524051a32165803180825081502150 box36653_13_gram476_run0_eq (run_from_eq row36653Orientation.signs 8 23 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a083 box36653_13_gram476_run8_eq (run_from_eq row36653Orientation.signs 8 15 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a3215480 box36653_13_gram476_run16_eq (run_from_eq row36653Orientation.signs 8 7 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a0 box36653_13_gram476_run24_eq (box36653_13_gram476_run32_eq))))

def box36653_13_gram476 : Tree 11 := .close 39 0xa450541040a5a08340a25431a3213150a120421053a84286a083a32164a05320a120a685a285a154a083a321548043803260a12082103210a2854085a08360524051a32165803180825081502150
private theorem box36653_13_gram476_checked : box36653_13_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram474_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram476_run (by decide +kernel)

def box36653_13_gram474 : Tree 11 := .split 6 0xa052a285a154821054a88150 0 5 (113591201807175) box36653_13_gram475 box36653_13_gram476
private theorem box36653_13_gram474_checked : box36653_13_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram473_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram474_run box36653_13_gram474_left_eq box36653_13_gram474_right_eq box36653_13_gram475_checked box36653_13_gram476_checked

private def box36653_13_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram473_right.bind (run row36653Orientation.signs 3 0xa052a2853180))).map Grid.toRows)
private def box36653_13_gram477_run0 : Option (Grid 11) := box36653_13_gram477_run0Rows.map Grid.ofRows
private theorem box36653_13_gram477_run0_eq : (box36653_13_gram473_right.bind (run row36653Orientation.signs 3 0xa052a2853180)) = box36653_13_gram477_run0 := by decide +kernel

private theorem box36653_13_gram477_run : box36653_13_gram473_right.bind (run row36653Orientation.signs 3 0xa052a2853180) = box36653_13_gram477_run0 :=
  box36653_13_gram477_run0_eq

private def box36653_13_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram477_run0 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram477_left : Option (Grid 11) := box36653_13_gram477_leftRows.map Grid.ofRows
private theorem box36653_13_gram477_left_eq : splitChild? row36653Orientation.signs box36653_13_gram477_run0 0 0 5 8 (-113591201807177) false = box36653_13_gram477_left := by decide +kernel

private def box36653_13_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram477_run0 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram477_right : Option (Grid 11) := box36653_13_gram477_rightRows.map Grid.ofRows
private theorem box36653_13_gram477_right_eq : splitChild? row36653Orientation.signs box36653_13_gram477_run0 0 0 5 8 (-113591201807177) true = box36653_13_gram477_right := by decide +kernel

private def box36653_13_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram477_left.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a083a052a3218210a285a185318082508150))).map Grid.toRows)
private def box36653_13_gram478_run0 : Option (Grid 11) := box36653_13_gram478_run0Rows.map Grid.ofRows
private theorem box36653_13_gram478_run0_eq : (box36653_13_gram477_left.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a083a052a3218210a285a185318082508150)) = box36653_13_gram478_run0 := by decide +kernel

private def box36653_13_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram478_run0.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a083))).map Grid.toRows)
private def box36653_13_gram478_run8 : Option (Grid 11) := box36653_13_gram478_run8Rows.map Grid.ofRows
private theorem box36653_13_gram478_run8_eq : (box36653_13_gram478_run0.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a083)) = box36653_13_gram478_run8 := by decide +kernel

private def box36653_13_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram478_run8.bind (run row36653Orientation.signs 3 0xa083a321a180))).map Grid.toRows)
private def box36653_13_gram478_run16 : Option (Grid 11) := box36653_13_gram478_run16Rows.map Grid.ofRows
private theorem box36653_13_gram478_run16_eq : (box36653_13_gram478_run8.bind (run row36653Orientation.signs 3 0xa083a321a180)) = box36653_13_gram478_run16 := by decide +kernel

private theorem box36653_13_gram478_run : box36653_13_gram477_left.bind (run row36653Orientation.signs 19 0xa083a321a180318081502150a12050a8a285a085a083a052a3218210a285a185318082508150) = box36653_13_gram478_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa083a321a180318081502150a12050a8a285a085a083a052a3218210a285a185318082508150 box36653_13_gram478_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa083a321a180318081502150a12050a8a285a085a083 box36653_13_gram478_run8_eq (box36653_13_gram478_run16_eq))

def box36653_13_gram478 : Tree 11 := .close 19 0xa083a321a180318081502150a12050a8a285a085a083a052a3218210a285a185318082508150
private theorem box36653_13_gram478_checked : box36653_13_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram477_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram478_run (by decide +kernel)

private def box36653_13_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram477_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a285a0858150))).map Grid.toRows)
private def box36653_13_gram479_run0 : Option (Grid 11) := box36653_13_gram479_run0Rows.map Grid.ofRows
private theorem box36653_13_gram479_run0_eq : (box36653_13_gram477_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a285a0858150)) = box36653_13_gram479_run0 := by decide +kernel

private theorem box36653_13_gram479_run : box36653_13_gram477_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a285a0858150) = box36653_13_gram479_run0 :=
  box36653_13_gram479_run0_eq

def box36653_13_gram479 : Tree 11 := .close 7 0x80a5a083a321a180a285a0858150
private theorem box36653_13_gram479_checked : box36653_13_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram477_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram479_run (by decide +kernel)

def box36653_13_gram477 : Tree 11 := .split 3 0xa052a2853180 5 8 (-113591201807177) box36653_13_gram478 box36653_13_gram479
private theorem box36653_13_gram477_checked : box36653_13_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram473_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram477_run box36653_13_gram477_left_eq box36653_13_gram477_right_eq box36653_13_gram478_checked box36653_13_gram479_checked

def box36653_13_gram473 : Tree 11 := .split 2 0x82108150 5 8 (-125969007956764) box36653_13_gram474 box36653_13_gram477
private theorem box36653_13_gram473_checked : box36653_13_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram472_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram473_run box36653_13_gram473_left_eq box36653_13_gram473_right_eq box36653_13_gram474_checked box36653_13_gram477_checked

private def box36653_13_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram472_right.bind (run row36653Orientation.signs 2 0x42104083))).map Grid.toRows)
private def box36653_13_gram480_run0 : Option (Grid 11) := box36653_13_gram480_run0Rows.map Grid.ofRows
private theorem box36653_13_gram480_run0_eq : (box36653_13_gram472_right.bind (run row36653Orientation.signs 2 0x42104083)) = box36653_13_gram480_run0 := by decide +kernel

private theorem box36653_13_gram480_run : box36653_13_gram472_right.bind (run row36653Orientation.signs 2 0x42104083) = box36653_13_gram480_run0 :=
  box36653_13_gram480_run0_eq

private def box36653_13_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram480_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram480_left : Option (Grid 11) := box36653_13_gram480_leftRows.map Grid.ofRows
private theorem box36653_13_gram480_left_eq : splitChild? row36653Orientation.signs box36653_13_gram480_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram480_left := by decide +kernel

private def box36653_13_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram480_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram480_right : Option (Grid 11) := box36653_13_gram480_rightRows.map Grid.ofRows
private theorem box36653_13_gram480_right_eq : splitChild? row36653Orientation.signs box36653_13_gram480_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram480_right := by decide +kernel

private def box36653_13_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram480_left.bind (run row36653Orientation.signs 8 0x3260a05260524286a285821065808150))).map Grid.toRows)
private def box36653_13_gram481_run0 : Option (Grid 11) := box36653_13_gram481_run0Rows.map Grid.ofRows
private theorem box36653_13_gram481_run0_eq : (box36653_13_gram480_left.bind (run row36653Orientation.signs 8 0x3260a05260524286a285821065808150)) = box36653_13_gram481_run0 := by decide +kernel

private theorem box36653_13_gram481_run : box36653_13_gram480_left.bind (run row36653Orientation.signs 8 0x3260a05260524286a285821065808150) = box36653_13_gram481_run0 :=
  box36653_13_gram481_run0_eq

private def box36653_13_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram481_run0 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram481_left : Option (Grid 11) := box36653_13_gram481_leftRows.map Grid.ofRows
private theorem box36653_13_gram481_left_eq : splitChild? row36653Orientation.signs box36653_13_gram481_run0 0 0 0 8 (138346814106349) false = box36653_13_gram481_left := by decide +kernel

private def box36653_13_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram481_run0 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram481_right : Option (Grid 11) := box36653_13_gram481_rightRows.map Grid.ofRows
private theorem box36653_13_gram481_right_eq : splitChild? row36653Orientation.signs box36653_13_gram481_run0 0 0 0 8 (138346814106349) true = box36653_13_gram481_right := by decide +kernel

private def box36653_13_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram481_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a3424286a685a2856483658243808210))).map Grid.toRows)
private def box36653_13_gram482_run0 : Option (Grid 11) := box36653_13_gram482_run0Rows.map Grid.ofRows
private theorem box36653_13_gram482_run0_eq : (box36653_13_gram481_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a3424286a685a2856483658243808210)) = box36653_13_gram482_run0 := by decide +kernel

private def box36653_13_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram482_run0.bind (run row36653Orientation.signs 7 0x3250532053a832a8a360a0836052))).map Grid.toRows)
private def box36653_13_gram482_run8 : Option (Grid 11) := box36653_13_gram482_run8Rows.map Grid.ofRows
private theorem box36653_13_gram482_run8_eq : (box36653_13_gram482_run0.bind (run row36653Orientation.signs 7 0x3250532053a832a8a360a0836052)) = box36653_13_gram482_run8 := by decide +kernel

private theorem box36653_13_gram482_run : box36653_13_gram481_left.bind (run row36653Orientation.signs 15 0x3250532053a832a8a360a0836052a3424286a685a2856483658243808210) = box36653_13_gram482_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x3250532053a832a8a360a0836052a3424286a685a2856483658243808210 box36653_13_gram482_run0_eq (box36653_13_gram482_run8_eq)

def box36653_13_gram482 : Tree 11 := .close 15 0x3250532053a832a8a360a0836052a3424286a685a2856483658243808210
private theorem box36653_13_gram482_checked : box36653_13_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram481_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram482_run (by decide +kernel)

private def box36653_13_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram481_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a34265804380))).map Grid.toRows)
private def box36653_13_gram483_run0 : Option (Grid 11) := box36653_13_gram483_run0Rows.map Grid.ofRows
private theorem box36653_13_gram483_run0_eq : (box36653_13_gram481_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a34265804380)) = box36653_13_gram483_run0 := by decide +kernel

private def box36653_13_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram483_run0.bind (run row36653Orientation.signs 3 0x3250532053a8))).map Grid.toRows)
private def box36653_13_gram483_run8 : Option (Grid 11) := box36653_13_gram483_run8Rows.map Grid.ofRows
private theorem box36653_13_gram483_run8_eq : (box36653_13_gram483_run0.bind (run row36653Orientation.signs 3 0x3250532053a8)) = box36653_13_gram483_run8 := by decide +kernel

private theorem box36653_13_gram483_run : box36653_13_gram481_right.bind (run row36653Orientation.signs 11 0x3250532053a832a8a360a685a0836052a34265804380) = box36653_13_gram483_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x3250532053a832a8a360a685a0836052a34265804380 box36653_13_gram483_run0_eq (box36653_13_gram483_run8_eq)

def box36653_13_gram483 : Tree 11 := .close 11 0x3250532053a832a8a360a685a0836052a34265804380
private theorem box36653_13_gram483_checked : box36653_13_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram481_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram483_run (by decide +kernel)

def box36653_13_gram481 : Tree 11 := .split 8 0x3260a05260524286a285821065808150 0 8 (138346814106349) box36653_13_gram482 box36653_13_gram483
private theorem box36653_13_gram481_checked : box36653_13_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram480_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram481_run box36653_13_gram481_left_eq box36653_13_gram481_right_eq box36653_13_gram482_checked box36653_13_gram483_checked

private def box36653_13_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram480_right.bind (run row36653Orientation.signs 1 0x8150))).map Grid.toRows)
private def box36653_13_gram484_run0 : Option (Grid 11) := box36653_13_gram484_run0Rows.map Grid.ofRows
private theorem box36653_13_gram484_run0_eq : (box36653_13_gram480_right.bind (run row36653Orientation.signs 1 0x8150)) = box36653_13_gram484_run0 := by decide +kernel

private theorem box36653_13_gram484_run : box36653_13_gram480_right.bind (run row36653Orientation.signs 1 0x8150) = box36653_13_gram484_run0 :=
  box36653_13_gram484_run0_eq

private def box36653_13_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram484_run0 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram484_left : Option (Grid 11) := box36653_13_gram484_leftRows.map Grid.ofRows
private theorem box36653_13_gram484_left_eq : splitChild? row36653Orientation.signs box36653_13_gram484_run0 0 0 0 8 (138346814106349) false = box36653_13_gram484_left := by decide +kernel

private def box36653_13_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram484_run0 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram484_right : Option (Grid 11) := box36653_13_gram484_rightRows.map Grid.ofRows
private theorem box36653_13_gram484_right_eq : splitChild? row36653Orientation.signs box36653_13_gram484_run0 0 0 0 8 (138346814106349) true = box36653_13_gram484_right := by decide +kernel

private def box36653_13_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram484_left.bind (run row36653Orientation.signs 8 0x8350853053a8a342538053104286a2856483438031808210))).map Grid.toRows)
private def box36653_13_gram485_run0 : Option (Grid 11) := box36653_13_gram485_run0Rows.map Grid.ofRows
private theorem box36653_13_gram485_run0_eq : (box36653_13_gram484_left.bind (run row36653Orientation.signs 8 0x8350853053a8a342538053104286a2856483438031808210)) = box36653_13_gram485_run0 := by decide +kernel

private def box36653_13_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram485_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342))).map Grid.toRows)
private def box36653_13_gram485_run8 : Option (Grid 11) := box36653_13_gram485_run8Rows.map Grid.ofRows
private theorem box36653_13_gram485_run8_eq : (box36653_13_gram485_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342)) = box36653_13_gram485_run8 := by decide +kernel

private theorem box36653_13_gram485_run : box36653_13_gram484_left.bind (run row36653Orientation.signs 12 0x8350853053a8a342538053104286a2856483438031808210) = box36653_13_gram485_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a342538053104286a2856483438031808210 box36653_13_gram485_run0_eq (box36653_13_gram485_run8_eq)

def box36653_13_gram485 : Tree 11 := .close 12 0x8350853053a8a342538053104286a2856483438031808210
private theorem box36653_13_gram485_checked : box36653_13_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram484_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram485_run (by decide +kernel)

private def box36653_13_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram484_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380536053104286a2856483408360526580438031808210))).map Grid.toRows)
private def box36653_13_gram486_run0 : Option (Grid 11) := box36653_13_gram486_run0Rows.map Grid.ofRows
private theorem box36653_13_gram486_run0_eq : (box36653_13_gram484_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380536053104286a2856483408360526580438031808210)) = box36653_13_gram486_run0 := by decide +kernel

private def box36653_13_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram486_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380536053104286))).map Grid.toRows)
private def box36653_13_gram486_run8 : Option (Grid 11) := box36653_13_gram486_run8Rows.map Grid.ofRows
private theorem box36653_13_gram486_run8_eq : (box36653_13_gram486_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380536053104286)) = box36653_13_gram486_run8 := by decide +kernel

private def box36653_13_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram486_run8.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_13_gram486_run16 : Option (Grid 11) := box36653_13_gram486_run16Rows.map Grid.ofRows
private theorem box36653_13_gram486_run16_eq : (box36653_13_gram486_run8.bind (run row36653Orientation.signs 1 0x8350)) = box36653_13_gram486_run16 := by decide +kernel

private theorem box36653_13_gram486_run : box36653_13_gram484_right.bind (run row36653Orientation.signs 17 0x8350853053a8a34253804380536053104286a2856483408360526580438031808210) = box36653_13_gram486_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8350853053a8a34253804380536053104286a2856483408360526580438031808210 box36653_13_gram486_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a34253804380536053104286 box36653_13_gram486_run8_eq (box36653_13_gram486_run16_eq))

def box36653_13_gram486 : Tree 11 := .close 17 0x8350853053a8a34253804380536053104286a2856483408360526580438031808210
private theorem box36653_13_gram486_checked : box36653_13_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram484_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram486_run (by decide +kernel)

def box36653_13_gram484 : Tree 11 := .split 1 0x8150 0 8 (138346814106349) box36653_13_gram485 box36653_13_gram486
private theorem box36653_13_gram484_checked : box36653_13_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram480_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram484_run box36653_13_gram484_left_eq box36653_13_gram484_right_eq box36653_13_gram485_checked box36653_13_gram486_checked

def box36653_13_gram480 : Tree 11 := .split 2 0x42104083 5 8 (-125969007956764) box36653_13_gram481 box36653_13_gram484
private theorem box36653_13_gram480_checked : box36653_13_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram472_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram480_run box36653_13_gram480_left_eq box36653_13_gram480_right_eq box36653_13_gram481_checked box36653_13_gram484_checked

def box36653_13_gram472 : Tree 11 := .split 1 0x2150 0 8 (125969007956762) box36653_13_gram473 box36653_13_gram480
private theorem box36653_13_gram472_checked : box36653_13_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram471_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram472_run box36653_13_gram472_left_eq box36653_13_gram472_right_eq box36653_13_gram473_checked box36653_13_gram480_checked

private def box36653_13_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram471_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram487_run0 : Option (Grid 11) := box36653_13_gram487_run0Rows.map Grid.ofRows
private theorem box36653_13_gram487_run0_eq : (box36653_13_gram471_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram487_run0 := by decide +kernel

private theorem box36653_13_gram487_run : box36653_13_gram471_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram487_run0 :=
  box36653_13_gram487_run0_eq

private def box36653_13_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram487_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram487_left : Option (Grid 11) := box36653_13_gram487_leftRows.map Grid.ofRows
private theorem box36653_13_gram487_left_eq : splitChild? row36653Orientation.signs box36653_13_gram487_run0 0 0 0 8 (125969007956762) false = box36653_13_gram487_left := by decide +kernel

private def box36653_13_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram487_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram487_right : Option (Grid 11) := box36653_13_gram487_rightRows.map Grid.ofRows
private theorem box36653_13_gram487_right_eq : splitChild? row36653Orientation.signs box36653_13_gram487_run0 0 0 0 8 (125969007956762) true = box36653_13_gram487_right := by decide +kernel

private def box36653_13_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram487_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram488_run0 : Option (Grid 11) := box36653_13_gram488_run0Rows.map Grid.ofRows
private theorem box36653_13_gram488_run0_eq : (box36653_13_gram487_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram488_run0 := by decide +kernel

private theorem box36653_13_gram488_run : box36653_13_gram487_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram488_run0 :=
  box36653_13_gram488_run0_eq

private def box36653_13_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram488_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram488_left : Option (Grid 11) := box36653_13_gram488_leftRows.map Grid.ofRows
private theorem box36653_13_gram488_left_eq : splitChild? row36653Orientation.signs box36653_13_gram488_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram488_left := by decide +kernel

private def box36653_13_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram488_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram488_right : Option (Grid 11) := box36653_13_gram488_rightRows.map Grid.ofRows
private theorem box36653_13_gram488_right_eq : splitChild? row36653Orientation.signs box36653_13_gram488_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram488_right := by decide +kernel

private def box36653_13_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram488_left.bind (run row36653Orientation.signs 8 0xa285a384a05243808210a285408560526580))).map Grid.toRows)
private def box36653_13_gram489_run0 : Option (Grid 11) := box36653_13_gram489_run0Rows.map Grid.ofRows
private theorem box36653_13_gram489_run0_eq : (box36653_13_gram488_left.bind (run row36653Orientation.signs 8 0xa285a384a05243808210a285408560526580)) = box36653_13_gram489_run0 := by decide +kernel

private def box36653_13_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram489_run0.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_13_gram489_run8 : Option (Grid 11) := box36653_13_gram489_run8Rows.map Grid.ofRows
private theorem box36653_13_gram489_run8_eq : (box36653_13_gram489_run0.bind (run row36653Orientation.signs 1 0xa285)) = box36653_13_gram489_run8 := by decide +kernel

private theorem box36653_13_gram489_run : box36653_13_gram488_left.bind (run row36653Orientation.signs 9 0xa285a384a05243808210a285408560526580) = box36653_13_gram489_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa285a384a05243808210a285408560526580 box36653_13_gram489_run0_eq (box36653_13_gram489_run8_eq)

private def box36653_13_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram489_run8 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram489_left : Option (Grid 11) := box36653_13_gram489_leftRows.map Grid.ofRows
private theorem box36653_13_gram489_left_eq : splitChild? row36653Orientation.signs box36653_13_gram489_run8 0 0 0 5 (138346814106349) false = box36653_13_gram489_left := by decide +kernel

private def box36653_13_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram489_run8 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram489_right : Option (Grid 11) := box36653_13_gram489_rightRows.map Grid.ofRows
private theorem box36653_13_gram489_right_eq : splitChild? row36653Orientation.signs box36653_13_gram489_run8 0 0 0 5 (138346814106349) true = box36653_13_gram489_right := by decide +kernel

private def box36653_13_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram489_left.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a360a340a685a054a083a052548053606520))).map Grid.toRows)
private def box36653_13_gram490_run0 : Option (Grid 11) := box36653_13_gram490_run0Rows.map Grid.ofRows
private theorem box36653_13_gram490_run0_eq : (box36653_13_gram489_left.bind (run row36653Orientation.signs 8 0x534154a0315053a8a083a360a340a685a054a083a052548053606520)) = box36653_13_gram490_run0 := by decide +kernel

private def box36653_13_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram490_run0.bind (run row36653Orientation.signs 6 0x534154a0315053a8a083a360))).map Grid.toRows)
private def box36653_13_gram490_run8 : Option (Grid 11) := box36653_13_gram490_run8Rows.map Grid.ofRows
private theorem box36653_13_gram490_run8_eq : (box36653_13_gram490_run0.bind (run row36653Orientation.signs 6 0x534154a0315053a8a083a360)) = box36653_13_gram490_run8 := by decide +kernel

private theorem box36653_13_gram490_run : box36653_13_gram489_left.bind (run row36653Orientation.signs 14 0x534154a0315053a8a083a360a340a685a054a083a052548053606520) = box36653_13_gram490_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x534154a0315053a8a083a360a340a685a054a083a052548053606520 box36653_13_gram490_run0_eq (box36653_13_gram490_run8_eq)

def box36653_13_gram490 : Tree 11 := .close 14 0x534154a0315053a8a083a360a340a685a054a083a052548053606520
private theorem box36653_13_gram490_checked : box36653_13_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram489_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram490_run (by decide +kernel)

private def box36653_13_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram489_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a3605410a6854085a054a0836052405165805480))).map Grid.toRows)
private def box36653_13_gram491_run0 : Option (Grid 11) := box36653_13_gram491_run0Rows.map Grid.ofRows
private theorem box36653_13_gram491_run0_eq : (box36653_13_gram489_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a3605410a6854085a054a0836052405165805480)) = box36653_13_gram491_run0 := by decide +kernel

private def box36653_13_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram491_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a3605410))).map Grid.toRows)
private def box36653_13_gram491_run8 : Option (Grid 11) := box36653_13_gram491_run8Rows.map Grid.ofRows
private theorem box36653_13_gram491_run8_eq : (box36653_13_gram491_run0.bind (run row36653Orientation.signs 6 0xa450541040a5a083a3605410)) = box36653_13_gram491_run8 := by decide +kernel

private theorem box36653_13_gram491_run : box36653_13_gram489_right.bind (run row36653Orientation.signs 14 0xa450541040a5a083a3605410a6854085a054a0836052405165805480) = box36653_13_gram491_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa450541040a5a083a3605410a6854085a054a0836052405165805480 box36653_13_gram491_run0_eq (box36653_13_gram491_run8_eq)

def box36653_13_gram491 : Tree 11 := .close 14 0xa450541040a5a083a3605410a6854085a054a0836052405165805480
private theorem box36653_13_gram491_checked : box36653_13_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram489_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram491_run (by decide +kernel)

def box36653_13_gram489 : Tree 11 := .split 9 0xa285a384a05243808210a285408560526580 0 5 (138346814106349) box36653_13_gram490 box36653_13_gram491
private theorem box36653_13_gram489_checked : box36653_13_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram488_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram489_run box36653_13_gram489_left_eq box36653_13_gram489_right_eq box36653_13_gram490_checked box36653_13_gram491_checked

private theorem box36653_13_gram492_run : box36653_13_gram488_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram488_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram488_right

private def box36653_13_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram488_right 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram492_left : Option (Grid 11) := box36653_13_gram492_leftRows.map Grid.ofRows
private theorem box36653_13_gram492_left_eq : splitChild? row36653Orientation.signs box36653_13_gram488_right 0 0 0 5 (138346814106349) false = box36653_13_gram492_left := by decide +kernel

private def box36653_13_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram488_right 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram492_right : Option (Grid 11) := box36653_13_gram492_rightRows.map Grid.ofRows
private theorem box36653_13_gram492_right_eq : splitChild? row36653Orientation.signs box36653_13_gram488_right 0 0 0 5 (138346814106349) true = box36653_13_gram492_right := by decide +kernel

private def box36653_13_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram492_left.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18581502150))).map Grid.toRows)
private def box36653_13_gram493_run0 : Option (Grid 11) := box36653_13_gram493_run0Rows.map Grid.ofRows
private theorem box36653_13_gram493_run0_eq : (box36653_13_gram492_left.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18581502150)) = box36653_13_gram493_run0 := by decide +kernel

private theorem box36653_13_gram493_run : box36653_13_gram492_left.bind (run row36653Orientation.signs 7 0xa285a0528210a285a18581502150) = box36653_13_gram493_run0 :=
  box36653_13_gram493_run0_eq

private def box36653_13_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram493_run0 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram493_left : Option (Grid 11) := box36653_13_gram493_leftRows.map Grid.ofRows
private theorem box36653_13_gram493_left_eq : splitChild? row36653Orientation.signs box36653_13_gram493_run0 0 0 5 8 (-113591201807177) false = box36653_13_gram493_left := by decide +kernel

private def box36653_13_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram493_run0 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram493_right : Option (Grid 11) := box36653_13_gram493_rightRows.map Grid.ofRows
private theorem box36653_13_gram493_right_eq : splitChild? row36653Orientation.signs box36653_13_gram493_run0 0 0 5 8 (-113591201807177) true = box36653_13_gram493_right := by decide +kernel

private def box36653_13_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram493_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a32131808150))).map Grid.toRows)
private def box36653_13_gram494_run0 : Option (Grid 11) := box36653_13_gram494_run0Rows.map Grid.ofRows
private theorem box36653_13_gram494_run0_eq : (box36653_13_gram493_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a32131808150)) = box36653_13_gram494_run0 := by decide +kernel

private def box36653_13_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram494_run0.bind (run row36653Orientation.signs 3 0xa085a083a051))).map Grid.toRows)
private def box36653_13_gram494_run8 : Option (Grid 11) := box36653_13_gram494_run8Rows.map Grid.ofRows
private theorem box36653_13_gram494_run8_eq : (box36653_13_gram494_run0.bind (run row36653Orientation.signs 3 0xa085a083a051)) = box36653_13_gram494_run8 := by decide +kernel

private theorem box36653_13_gram494_run : box36653_13_gram493_left.bind (run row36653Orientation.signs 11 0xa085a083a051a321a120a285a185a083a32131808150) = box36653_13_gram494_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a083a051a321a120a285a185a083a32131808150 box36653_13_gram494_run0_eq (box36653_13_gram494_run8_eq)

def box36653_13_gram494 : Tree 11 := .close 11 0xa085a083a051a321a120a285a185a083a32131808150
private theorem box36653_13_gram494_checked : box36653_13_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram493_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram494_run (by decide +kernel)

private def box36653_13_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram493_right.bind (run row36653Orientation.signs 8 0xa085a083a052a321a285a18531808150))).map Grid.toRows)
private def box36653_13_gram495_run0 : Option (Grid 11) := box36653_13_gram495_run0Rows.map Grid.ofRows
private theorem box36653_13_gram495_run0_eq : (box36653_13_gram493_right.bind (run row36653Orientation.signs 8 0xa085a083a052a321a285a18531808150)) = box36653_13_gram495_run0 := by decide +kernel

private theorem box36653_13_gram495_run : box36653_13_gram493_right.bind (run row36653Orientation.signs 8 0xa085a083a052a321a285a18531808150) = box36653_13_gram495_run0 :=
  box36653_13_gram495_run0_eq

def box36653_13_gram495 : Tree 11 := .close 8 0xa085a083a052a321a285a18531808150
private theorem box36653_13_gram495_checked : box36653_13_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram493_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram495_run (by decide +kernel)

def box36653_13_gram493 : Tree 11 := .split 7 0xa285a0528210a285a18581502150 5 8 (-113591201807177) box36653_13_gram494 box36653_13_gram495
private theorem box36653_13_gram493_checked : box36653_13_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram492_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram493_run box36653_13_gram493_left_eq box36653_13_gram493_right_eq box36653_13_gram494_checked box36653_13_gram495_checked

private def box36653_13_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram492_right.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a28561846483613243803260612031208210421032106052405165803180825081502150))).map Grid.toRows)
private def box36653_13_gram496_run0 : Option (Grid 11) := box36653_13_gram496_run0Rows.map Grid.ofRows
private theorem box36653_13_gram496_run0_eq : (box36653_13_gram492_right.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a28561846483613243803260612031208210421032106052405165803180825081502150)) = box36653_13_gram496_run0 := by decide +kernel

private def box36653_13_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram496_run0.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a285618464836132438032606120312082104210))).map Grid.toRows)
private def box36653_13_gram496_run8 : Option (Grid 11) := box36653_13_gram496_run8Rows.map Grid.ofRows
private theorem box36653_13_gram496_run8_eq : (box36653_13_gram496_run0.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a285618464836132438032606120312082104210)) = box36653_13_gram496_run8 := by decide +kernel

private def box36653_13_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram496_run8.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a2856184))).map Grid.toRows)
private def box36653_13_gram496_run16 : Option (Grid 11) := box36653_13_gram496_run16Rows.map Grid.ofRows
private theorem box36653_13_gram496_run16_eq : (box36653_13_gram496_run8.bind (run row36653Orientation.signs 8 0x2053325153803150532053a8a34232614286618464314231a2856184)) = box36653_13_gram496_run16 := by decide +kernel

private def box36653_13_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram496_run16.bind (run row36653Orientation.signs 6 0x2053325153803150532053a8))).map Grid.toRows)
private def box36653_13_gram496_run24 : Option (Grid 11) := box36653_13_gram496_run24Rows.map Grid.ofRows
private theorem box36653_13_gram496_run24_eq : (box36653_13_gram496_run16.bind (run row36653Orientation.signs 6 0x2053325153803150532053a8)) = box36653_13_gram496_run24 := by decide +kernel

private theorem box36653_13_gram496_run : box36653_13_gram492_right.bind (run row36653Orientation.signs 30 0x2053325153803150532053a8a34232614286618464314231a28561846483613243803260612031208210421032106052405165803180825081502150) = box36653_13_gram496_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x2053325153803150532053a8a34232614286618464314231a28561846483613243803260612031208210421032106052405165803180825081502150 box36653_13_gram496_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x2053325153803150532053a8a34232614286618464314231a285618464836132438032606120312082104210 box36653_13_gram496_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x2053325153803150532053a8a34232614286618464314231a2856184 box36653_13_gram496_run16_eq (box36653_13_gram496_run24_eq)))

def box36653_13_gram496 : Tree 11 := .close 30 0x2053325153803150532053a8a34232614286618464314231a28561846483613243803260612031208210421032106052405165803180825081502150
private theorem box36653_13_gram496_checked : box36653_13_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram492_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram496_run (by decide +kernel)

def box36653_13_gram492 : Tree 11 := .split 0 0x0 0 5 (138346814106349) box36653_13_gram493 box36653_13_gram496
private theorem box36653_13_gram492_checked : box36653_13_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram488_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram492_run box36653_13_gram492_left_eq box36653_13_gram492_right_eq box36653_13_gram493_checked box36653_13_gram496_checked

def box36653_13_gram488 : Tree 11 := .split 3 0x531031808150 5 8 (-125969007956764) box36653_13_gram489 box36653_13_gram492
private theorem box36653_13_gram488_checked : box36653_13_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram487_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram488_run box36653_13_gram488_left_eq box36653_13_gram488_right_eq box36653_13_gram489_checked box36653_13_gram492_checked

private def box36653_13_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram487_right.bind (run row36653Orientation.signs 8 0xa083a052605265a8a285a384a643438053108210408531808150))).map Grid.toRows)
private def box36653_13_gram497_run0 : Option (Grid 11) := box36653_13_gram497_run0Rows.map Grid.ofRows
private theorem box36653_13_gram497_run0_eq : (box36653_13_gram487_right.bind (run row36653Orientation.signs 8 0xa083a052605265a8a285a384a643438053108210408531808150)) = box36653_13_gram497_run0 := by decide +kernel

private def box36653_13_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram497_run0.bind (run row36653Orientation.signs 5 0xa083a052605265a8a285))).map Grid.toRows)
private def box36653_13_gram497_run8 : Option (Grid 11) := box36653_13_gram497_run8Rows.map Grid.ofRows
private theorem box36653_13_gram497_run8_eq : (box36653_13_gram497_run0.bind (run row36653Orientation.signs 5 0xa083a052605265a8a285)) = box36653_13_gram497_run8 := by decide +kernel

private theorem box36653_13_gram497_run : box36653_13_gram487_right.bind (run row36653Orientation.signs 13 0xa083a052605265a8a285a384a643438053108210408531808150) = box36653_13_gram497_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a052605265a8a285a384a643438053108210408531808150 box36653_13_gram497_run0_eq (box36653_13_gram497_run8_eq)

private def box36653_13_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram497_run8 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram497_left : Option (Grid 11) := box36653_13_gram497_leftRows.map Grid.ofRows
private theorem box36653_13_gram497_left_eq : splitChild? row36653Orientation.signs box36653_13_gram497_run8 0 0 5 8 (-125969007956764) false = box36653_13_gram497_left := by decide +kernel

private def box36653_13_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram497_run8 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram497_right : Option (Grid 11) := box36653_13_gram497_rightRows.map Grid.ofRows
private theorem box36653_13_gram497_right_eq : splitChild? row36653Orientation.signs box36653_13_gram497_run8 0 0 5 8 (-125969007956764) true = box36653_13_gram497_right := by decide +kernel

private def box36653_13_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram497_left.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a3605360326065205410a6854085a054605265805480))).map Grid.toRows)
private def box36653_13_gram498_run0 : Option (Grid 11) := box36653_13_gram498_run0Rows.map Grid.ofRows
private theorem box36653_13_gram498_run0_eq : (box36653_13_gram497_left.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a3605360326065205410a6854085a054605265805480)) = box36653_13_gram498_run0 := by decide +kernel

private def box36653_13_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram498_run0.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a36053603260))).map Grid.toRows)
private def box36653_13_gram498_run8 : Option (Grid 11) := box36653_13_gram498_run8Rows.map Grid.ofRows
private theorem box36653_13_gram498_run8_eq : (box36653_13_gram498_run0.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a36053603260)) = box36653_13_gram498_run8 := by decide +kernel

private def box36653_13_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram498_run8.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a6405410))).map Grid.toRows)
private def box36653_13_gram498_run16 : Option (Grid 11) := box36653_13_gram498_run16Rows.map Grid.ofRows
private theorem box36653_13_gram498_run16_eq : (box36653_13_gram498_run8.bind (run row36653Orientation.signs 8 0x60545463506365436052653265a064a054a0a45063504350a6405410)) = box36653_13_gram498_run16 := by decide +kernel

private def box36653_13_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram498_run16.bind (run row36653Orientation.signs 6 0x605454635063654360526532))).map Grid.toRows)
private def box36653_13_gram498_run24 : Option (Grid 11) := box36653_13_gram498_run24Rows.map Grid.ofRows
private theorem box36653_13_gram498_run24_eq : (box36653_13_gram498_run16.bind (run row36653Orientation.signs 6 0x605454635063654360526532)) = box36653_13_gram498_run24 := by decide +kernel

private theorem box36653_13_gram498_run : box36653_13_gram497_left.bind (run row36653Orientation.signs 30 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a3605360326065205410a6854085a054605265805480) = box36653_13_gram498_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a3605360326065205410a6854085a054605265805480 box36653_13_gram498_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a36053603260 box36653_13_gram498_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x60545463506365436052653265a064a054a0a45063504350a6405410 box36653_13_gram498_run16_eq (box36653_13_gram498_run24_eq)))

def box36653_13_gram498 : Tree 11 := .close 30 0x60545463506365436052653265a064a054a0a45063504350a640541053a840a5a685a054a083a3605360326065205410a6854085a054605265805480
private theorem box36653_13_gram498_checked : box36653_13_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram497_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram498_run (by decide +kernel)

private def box36653_13_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram497_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram499_run0 : Option (Grid 11) := box36653_13_gram499_run0Rows.map Grid.ofRows
private theorem box36653_13_gram499_run0_eq : (box36653_13_gram497_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram499_run0 := by decide +kernel

private theorem box36653_13_gram499_run : box36653_13_gram497_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram499_run0 :=
  box36653_13_gram499_run0_eq

private def box36653_13_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram499_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram499_left : Option (Grid 11) := box36653_13_gram499_leftRows.map Grid.ofRows
private theorem box36653_13_gram499_left_eq : splitChild? row36653Orientation.signs box36653_13_gram499_run0 0 0 0 5 (138346814106349) false = box36653_13_gram499_left := by decide +kernel

private def box36653_13_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram499_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram499_right : Option (Grid 11) := box36653_13_gram499_rightRows.map Grid.ofRows
private theorem box36653_13_gram499_right_eq : splitChild? row36653Orientation.signs box36653_13_gram499_run0 0 0 0 5 (138346814106349) true = box36653_13_gram499_right := by decide +kernel

private def box36653_13_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram499_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a340a685a054a0525431548031805360815021506520))).map Grid.toRows)
private def box36653_13_gram500_run0 : Option (Grid 11) := box36653_13_gram500_run0Rows.map Grid.ofRows
private theorem box36653_13_gram500_run0_eq : (box36653_13_gram499_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a340a685a054a0525431548031805360815021506520)) = box36653_13_gram500_run0 := by decide +kernel

private def box36653_13_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram500_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a340a685a054))).map Grid.toRows)
private def box36653_13_gram500_run8 : Option (Grid 11) := box36653_13_gram500_run8Rows.map Grid.ofRows
private theorem box36653_13_gram500_run8_eq : (box36653_13_gram500_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a340a685a054)) = box36653_13_gram500_run8 := by decide +kernel

private theorem box36653_13_gram500_run : box36653_13_gram499_left.bind (run row36653Orientation.signs 16 0x53213250315053a8a360a340a685a054a0525431548031805360815021506520) = box36653_13_gram500_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53213250315053a8a360a340a685a054a0525431548031805360815021506520 box36653_13_gram500_run0_eq (box36653_13_gram500_run8_eq)

def box36653_13_gram500 : Tree 11 := .close 16 0x53213250315053a8a360a340a685a054a0525431548031805360815021506520
private theorem box36653_13_gram500_checked : box36653_13_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram499_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram500_run (by decide +kernel)

private def box36653_13_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram499_right.bind (run row36653Orientation.signs 8 0x325053a832a8a285a35454313180a3605360652082106052658081502150))).map Grid.toRows)
private def box36653_13_gram501_run0 : Option (Grid 11) := box36653_13_gram501_run0Rows.map Grid.ofRows
private theorem box36653_13_gram501_run0_eq : (box36653_13_gram499_right.bind (run row36653Orientation.signs 8 0x325053a832a8a285a35454313180a3605360652082106052658081502150)) = box36653_13_gram501_run0 := by decide +kernel

private def box36653_13_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram501_run0.bind (run row36653Orientation.signs 7 0x325053a832a8a285a35454313180))).map Grid.toRows)
private def box36653_13_gram501_run8 : Option (Grid 11) := box36653_13_gram501_run8Rows.map Grid.ofRows
private theorem box36653_13_gram501_run8_eq : (box36653_13_gram501_run0.bind (run row36653Orientation.signs 7 0x325053a832a8a285a35454313180)) = box36653_13_gram501_run8 := by decide +kernel

private theorem box36653_13_gram501_run : box36653_13_gram499_right.bind (run row36653Orientation.signs 15 0x325053a832a8a285a35454313180a3605360652082106052658081502150) = box36653_13_gram501_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x325053a832a8a285a35454313180a3605360652082106052658081502150 box36653_13_gram501_run0_eq (box36653_13_gram501_run8_eq)

def box36653_13_gram501 : Tree 11 := .close 15 0x325053a832a8a285a35454313180a3605360652082106052658081502150
private theorem box36653_13_gram501_checked : box36653_13_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram499_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram501_run (by decide +kernel)

def box36653_13_gram499 : Tree 11 := .split 1 0x53a8 0 5 (138346814106349) box36653_13_gram500 box36653_13_gram501
private theorem box36653_13_gram499_checked : box36653_13_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram497_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram499_run box36653_13_gram499_left_eq box36653_13_gram499_right_eq box36653_13_gram500_checked box36653_13_gram501_checked

def box36653_13_gram497 : Tree 11 := .split 13 0xa083a052605265a8a285a384a643438053108210408531808150 5 8 (-125969007956764) box36653_13_gram498 box36653_13_gram499
private theorem box36653_13_gram497_checked : box36653_13_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram487_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram497_run box36653_13_gram497_left_eq box36653_13_gram497_right_eq box36653_13_gram498_checked box36653_13_gram499_checked

def box36653_13_gram487 : Tree 11 := .split 1 0x4051 0 8 (125969007956762) box36653_13_gram488 box36653_13_gram497
private theorem box36653_13_gram487_checked : box36653_13_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram471_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram487_run box36653_13_gram487_left_eq box36653_13_gram487_right_eq box36653_13_gram488_checked box36653_13_gram497_checked

def box36653_13_gram471 : Tree 11 := .split 0 0x0 0 5 (125969007956762) box36653_13_gram472 box36653_13_gram487
private theorem box36653_13_gram471_checked : box36653_13_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram463_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram471_run box36653_13_gram471_left_eq box36653_13_gram471_right_eq box36653_13_gram472_checked box36653_13_gram487_checked

def box36653_13_gram463 : Tree 11 := .split 1 0xa083 5 8 (-150724620255938) box36653_13_gram464 box36653_13_gram471
private theorem box36653_13_gram463_checked : box36653_13_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram462_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram463_run box36653_13_gram463_left_eq box36653_13_gram463_right_eq box36653_13_gram464_checked box36653_13_gram471_checked

private def box36653_13_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram462_right.bind (run row36653Orientation.signs 8 0x815282108152821081526052658081308210))).map Grid.toRows)
private def box36653_13_gram502_run0 : Option (Grid 11) := box36653_13_gram502_run0Rows.map Grid.ofRows
private theorem box36653_13_gram502_run0_eq : (box36653_13_gram462_right.bind (run row36653Orientation.signs 8 0x815282108152821081526052658081308210)) = box36653_13_gram502_run0 := by decide +kernel

private def box36653_13_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram502_run0.bind (run row36653Orientation.signs 1 0x8152))).map Grid.toRows)
private def box36653_13_gram502_run8 : Option (Grid 11) := box36653_13_gram502_run8Rows.map Grid.ofRows
private theorem box36653_13_gram502_run8_eq : (box36653_13_gram502_run0.bind (run row36653Orientation.signs 1 0x8152)) = box36653_13_gram502_run8 := by decide +kernel

private theorem box36653_13_gram502_run : box36653_13_gram462_right.bind (run row36653Orientation.signs 9 0x815282108152821081526052658081308210) = box36653_13_gram502_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x815282108152821081526052658081308210 box36653_13_gram502_run0_eq (box36653_13_gram502_run8_eq)

private def box36653_13_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram502_run8 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram502_left : Option (Grid 11) := box36653_13_gram502_leftRows.map Grid.ofRows
private theorem box36653_13_gram502_left_eq : splitChild? row36653Orientation.signs box36653_13_gram502_run8 0 0 5 8 (-150724620255938) false = box36653_13_gram502_left := by decide +kernel

private def box36653_13_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram502_run8 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram502_right : Option (Grid 11) := box36653_13_gram502_rightRows.map Grid.ofRows
private theorem box36653_13_gram502_right_eq : splitChild? row36653Orientation.signs box36653_13_gram502_run8 0 0 5 8 (-150724620255938) true = box36653_13_gram502_right := by decide +kernel

private def box36653_13_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram502_left.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a34243805360326054108210421082a5a285408553625062605265808150))).map Grid.toRows)
private def box36653_13_gram503_run0 : Option (Grid 11) := box36653_13_gram503_run0Rows.map Grid.ofRows
private theorem box36653_13_gram503_run0_eq : (box36653_13_gram502_left.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a34243805360326054108210421082a5a285408553625062605265808150)) = box36653_13_gram503_run0 := by decide +kernel

private def box36653_13_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram503_run0.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a342438053603260541082104210))).map Grid.toRows)
private def box36653_13_gram503_run8 : Option (Grid 11) := box36653_13_gram503_run8Rows.map Grid.ofRows
private theorem box36653_13_gram503_run8_eq : (box36653_13_gram503_run0.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a342438053603260541082104210)) = box36653_13_gram503_run8 := by decide +kernel

private def box36653_13_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram503_run8.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a083))).map Grid.toRows)
private def box36653_13_gram503_run16 : Option (Grid 11) := box36653_13_gram503_run16Rows.map Grid.ofRows
private theorem box36653_13_gram503_run16_eq : (box36653_13_gram503_run8.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a083)) = box36653_13_gram503_run16 := by decide +kernel

private def box36653_13_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram503_run16.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520))).map Grid.toRows)
private def box36653_13_gram503_run24 : Option (Grid 11) := box36653_13_gram503_run24Rows.map Grid.ofRows
private theorem box36653_13_gram503_run24_eq : (box36653_13_gram503_run16.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520)) = box36653_13_gram503_run24 := by decide +kernel

private def box36653_13_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram503_run24.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685))).map Grid.toRows)
private def box36653_13_gram503_run32 : Option (Grid 11) := box36653_13_gram503_run32Rows.map Grid.ofRows
private theorem box36653_13_gram503_run32_eq : (box36653_13_gram503_run24.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453532043a5a685)) = box36653_13_gram503_run32 := by decide +kernel

private def box36653_13_gram503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram503_run32.bind (run row36653Orientation.signs 1 0x1085))).map Grid.toRows)
private def box36653_13_gram503_run40 : Option (Grid 11) := box36653_13_gram503_run40Rows.map Grid.ofRows
private theorem box36653_13_gram503_run40_eq : (box36653_13_gram503_run32.bind (run row36653Orientation.signs 1 0x1085)) = box36653_13_gram503_run40 := by decide +kernel

private theorem box36653_13_gram503_run : box36653_13_gram502_left.bind (run row36653Orientation.signs 41 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a34243805360326054108210421082a5a285408553625062605265808150) = box36653_13_gram503_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a34243805360326054108210421082a5a285408553625062605265808150 box36653_13_gram503_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a342438053603260541082104210 box36653_13_gram503_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a083 box36653_13_gram503_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520 box36653_13_gram503_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x108550a454a3a063a653a453532043a5a685 box36653_13_gram503_run32_eq (box36653_13_gram503_run40_eq)))))

def box36653_13_gram503 : Tree 11 := .close 41 0x108550a454a3a063a653a453532043a5a685438553a4a354a6434380856032506520532032a853a4a354a254a0548054a0836052a34243805360326054108210421082a5a285408553625062605265808150
private theorem box36653_13_gram503_checked : box36653_13_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram502_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram503_run (by decide +kernel)

private theorem box36653_13_gram504_run : box36653_13_gram502_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram502_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram502_right

private def box36653_13_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram502_right 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram504_left : Option (Grid 11) := box36653_13_gram504_leftRows.map Grid.ofRows
private theorem box36653_13_gram504_left_eq : splitChild? row36653Orientation.signs box36653_13_gram502_right 0 0 0 8 (175480232555112) false = box36653_13_gram504_left := by decide +kernel

private def box36653_13_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram502_right 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram504_right : Option (Grid 11) := box36653_13_gram504_rightRows.map Grid.ofRows
private theorem box36653_13_gram504_right_eq : splitChild? row36653Orientation.signs box36653_13_gram502_right 0 0 0 8 (175480232555112) true = box36653_13_gram504_right := by decide +kernel

private def box36653_13_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram504_left.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180))).map Grid.toRows)
private def box36653_13_gram505_run0 : Option (Grid 11) := box36653_13_gram505_run0Rows.map Grid.ofRows
private theorem box36653_13_gram505_run0_eq : (box36653_13_gram504_left.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180)) = box36653_13_gram505_run0 := by decide +kernel

private theorem box36653_13_gram505_run : box36653_13_gram504_left.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180) = box36653_13_gram505_run0 :=
  box36653_13_gram505_run0_eq

private def box36653_13_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram505_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram505_left : Option (Grid 11) := box36653_13_gram505_leftRows.map Grid.ofRows
private theorem box36653_13_gram505_left_eq : splitChild? row36653Orientation.signs box36653_13_gram505_run0 0 0 0 5 (125969007956762) false = box36653_13_gram505_left := by decide +kernel

private def box36653_13_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram505_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram505_right : Option (Grid 11) := box36653_13_gram505_rightRows.map Grid.ofRows
private theorem box36653_13_gram505_right_eq : splitChild? row36653Orientation.signs box36653_13_gram505_run0 0 0 0 5 (125969007956762) true = box36653_13_gram505_right := by decide +kernel

private def box36653_13_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram505_left.bind (run row36653Orientation.signs 8 0x53a8a3425360326060524286a28565828210421081502150))).map Grid.toRows)
private def box36653_13_gram506_run0 : Option (Grid 11) := box36653_13_gram506_run0Rows.map Grid.ofRows
private theorem box36653_13_gram506_run0_eq : (box36653_13_gram505_left.bind (run row36653Orientation.signs 8 0x53a8a3425360326060524286a28565828210421081502150)) = box36653_13_gram506_run0 := by decide +kernel

private def box36653_13_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram506_run0.bind (run row36653Orientation.signs 4 0x53a8a34253603260))).map Grid.toRows)
private def box36653_13_gram506_run8 : Option (Grid 11) := box36653_13_gram506_run8Rows.map Grid.ofRows
private theorem box36653_13_gram506_run8_eq : (box36653_13_gram506_run0.bind (run row36653Orientation.signs 4 0x53a8a34253603260)) = box36653_13_gram506_run8 := by decide +kernel

private theorem box36653_13_gram506_run : box36653_13_gram505_left.bind (run row36653Orientation.signs 12 0x53a8a3425360326060524286a28565828210421081502150) = box36653_13_gram506_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3425360326060524286a28565828210421081502150 box36653_13_gram506_run0_eq (box36653_13_gram506_run8_eq)

private def box36653_13_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram506_run8 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram506_left : Option (Grid 11) := box36653_13_gram506_leftRows.map Grid.ofRows
private theorem box36653_13_gram506_left_eq : splitChild? row36653Orientation.signs box36653_13_gram506_run8 0 0 5 8 (-125969007956764) false = box36653_13_gram506_left := by decide +kernel

private def box36653_13_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram506_run8 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram506_right : Option (Grid 11) := box36653_13_gram506_rightRows.map Grid.ofRows
private theorem box36653_13_gram506_right_eq : splitChild? row36653Orientation.signs box36653_13_gram506_run8 0 0 5 8 (-125969007956764) true = box36653_13_gram506_right := by decide +kernel

private def box36653_13_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram506_left.bind (run row36653Orientation.signs 7 0x532053a832a8a285a35454104085))).map Grid.toRows)
private def box36653_13_gram507_run0 : Option (Grid 11) := box36653_13_gram507_run0Rows.map Grid.ofRows
private theorem box36653_13_gram507_run0_eq : (box36653_13_gram506_left.bind (run row36653Orientation.signs 7 0x532053a832a8a285a35454104085)) = box36653_13_gram507_run0 := by decide +kernel

private theorem box36653_13_gram507_run : box36653_13_gram506_left.bind (run row36653Orientation.signs 7 0x532053a832a8a285a35454104085) = box36653_13_gram507_run0 :=
  box36653_13_gram507_run0_eq

def box36653_13_gram507 : Tree 11 := .close 7 0x532053a832a8a285a35454104085
private theorem box36653_13_gram507_checked : box36653_13_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram506_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram507_run (by decide +kernel)

private def box36653_13_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram506_right.bind (run row36653Orientation.signs 8 0x532053a832a8a35454313150312053a8a2853285))).map Grid.toRows)
private def box36653_13_gram508_run0 : Option (Grid 11) := box36653_13_gram508_run0Rows.map Grid.ofRows
private theorem box36653_13_gram508_run0_eq : (box36653_13_gram506_right.bind (run row36653Orientation.signs 8 0x532053a832a8a35454313150312053a8a2853285)) = box36653_13_gram508_run0 := by decide +kernel

private def box36653_13_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram508_run0.bind (run row36653Orientation.signs 2 0x532053a8))).map Grid.toRows)
private def box36653_13_gram508_run8 : Option (Grid 11) := box36653_13_gram508_run8Rows.map Grid.ofRows
private theorem box36653_13_gram508_run8_eq : (box36653_13_gram508_run0.bind (run row36653Orientation.signs 2 0x532053a8)) = box36653_13_gram508_run8 := by decide +kernel

private theorem box36653_13_gram508_run : box36653_13_gram506_right.bind (run row36653Orientation.signs 10 0x532053a832a8a35454313150312053a8a2853285) = box36653_13_gram508_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x532053a832a8a35454313150312053a8a2853285 box36653_13_gram508_run0_eq (box36653_13_gram508_run8_eq)

def box36653_13_gram508 : Tree 11 := .close 10 0x532053a832a8a35454313150312053a8a2853285
private theorem box36653_13_gram508_checked : box36653_13_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram506_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram508_run (by decide +kernel)

def box36653_13_gram506 : Tree 11 := .split 12 0x53a8a3425360326060524286a28565828210421081502150 5 8 (-125969007956764) box36653_13_gram507 box36653_13_gram508
private theorem box36653_13_gram506_checked : box36653_13_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram505_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram506_run box36653_13_gram506_left_eq box36653_13_gram506_right_eq box36653_13_gram507_checked box36653_13_gram508_checked

private def box36653_13_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram505_right.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a3546143643143805360326031606520541040856184615260524051658081506520))).map Grid.toRows)
private def box36653_13_gram509_run0 : Option (Grid 11) := box36653_13_gram509_run0Rows.map Grid.ofRows
private theorem box36653_13_gram509_run0_eq : (box36653_13_gram505_right.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a3546143643143805360326031606520541040856184615260524051658081506520)) = box36653_13_gram509_run0 := by decide +kernel

private def box36653_13_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram509_run0.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a35461436431438053603260316065205410))).map Grid.toRows)
private def box36653_13_gram509_run8 : Option (Grid 11) := box36653_13_gram509_run8Rows.map Grid.ofRows
private theorem box36653_13_gram509_run8_eq : (box36653_13_gram509_run0.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a35461436431438053603260316065205410)) = box36653_13_gram509_run8 := by decide +kernel

private def box36653_13_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram509_run8.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a354))).map Grid.toRows)
private def box36653_13_gram509_run16 : Option (Grid 11) := box36653_13_gram509_run16Rows.map Grid.ofRows
private theorem box36653_13_gram509_run16_eq : (box36653_13_gram509_run8.bind (run row36653Orientation.signs 8 0x604161204086406364532153614360526531316053a8a354)) = box36653_13_gram509_run16 := by decide +kernel

private def box36653_13_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram509_run16.bind (run row36653Orientation.signs 4 0x6041612040864063))).map Grid.toRows)
private def box36653_13_gram509_run24 : Option (Grid 11) := box36653_13_gram509_run24Rows.map Grid.ofRows
private theorem box36653_13_gram509_run24_eq : (box36653_13_gram509_run16.bind (run row36653Orientation.signs 4 0x6041612040864063)) = box36653_13_gram509_run24 := by decide +kernel

private theorem box36653_13_gram509_run : box36653_13_gram505_right.bind (run row36653Orientation.signs 28 0x604161204086406364532153614360526531316053a8a3546143643143805360326031606520541040856184615260524051658081506520) = box36653_13_gram509_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x604161204086406364532153614360526531316053a8a3546143643143805360326031606520541040856184615260524051658081506520 box36653_13_gram509_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x604161204086406364532153614360526531316053a8a35461436431438053603260316065205410 box36653_13_gram509_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x604161204086406364532153614360526531316053a8a354 box36653_13_gram509_run16_eq (box36653_13_gram509_run24_eq)))

def box36653_13_gram509 : Tree 11 := .close 28 0x604161204086406364532153614360526531316053a8a3546143643143805360326031606520541040856184615260524051658081506520
private theorem box36653_13_gram509_checked : box36653_13_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram505_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram509_run (by decide +kernel)

def box36653_13_gram505 : Tree 11 := .split 7 0x53a8a38464834380531040833180 0 5 (125969007956762) box36653_13_gram506 box36653_13_gram509
private theorem box36653_13_gram505_checked : box36653_13_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram504_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram505_run box36653_13_gram505_left_eq box36653_13_gram505_right_eq box36653_13_gram506_checked box36653_13_gram509_checked

private def box36653_13_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram504_right.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086a685a285408581526052658081308210))).map Grid.toRows)
private def box36653_13_gram510_run0 : Option (Grid 11) := box36653_13_gram510_run0Rows.map Grid.ofRows
private theorem box36653_13_gram510_run0_eq : (box36653_13_gram504_right.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086a685a285408581526052658081308210)) = box36653_13_gram510_run0 := by decide +kernel

private def box36653_13_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram510_run0.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086))).map Grid.toRows)
private def box36653_13_gram510_run8 : Option (Grid 11) := box36653_13_gram510_run8Rows.map Grid.ofRows
private theorem box36653_13_gram510_run8_eq : (box36653_13_gram510_run0.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086)) = box36653_13_gram510_run8 := by decide +kernel

private def box36653_13_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram510_run8.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285))).map Grid.toRows)
private def box36653_13_gram510_run16 : Option (Grid 11) := box36653_13_gram510_run16Rows.map Grid.ofRows
private theorem box36653_13_gram510_run16_eq : (box36653_13_gram510_run8.bind (run row36653Orientation.signs 8 0x823032a882a5a285a283a3828230a32032a8a285)) = box36653_13_gram510_run16 := by decide +kernel

private def box36653_13_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram510_run16.bind (run row36653Orientation.signs 2 0x823032a8))).map Grid.toRows)
private def box36653_13_gram510_run24 : Option (Grid 11) := box36653_13_gram510_run24Rows.map Grid.ofRows
private theorem box36653_13_gram510_run24_eq : (box36653_13_gram510_run16.bind (run row36653Orientation.signs 2 0x823032a8)) = box36653_13_gram510_run24 := by decide +kernel

private theorem box36653_13_gram510_run : box36653_13_gram504_right.bind (run row36653Orientation.signs 26 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086a685a285408581526052658081308210) = box36653_13_gram510_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086a685a285408581526052658081308210 box36653_13_gram510_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086 box36653_13_gram510_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x823032a882a5a285a283a3828230a32032a8a285 box36653_13_gram510_run16_eq (box36653_13_gram510_run24_eq)))

def box36653_13_gram510 : Tree 11 := .close 26 0x823032a882a5a285a283a3828230a32032a8a285a083a34243803260821042104286a086a685a285408581526052658081308210
private theorem box36653_13_gram510_checked : box36653_13_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram504_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram510_run (by decide +kernel)

def box36653_13_gram504 : Tree 11 := .split 0 0x0 0 8 (175480232555112) box36653_13_gram505 box36653_13_gram510
private theorem box36653_13_gram504_checked : box36653_13_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram502_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram504_run box36653_13_gram504_left_eq box36653_13_gram504_right_eq box36653_13_gram505_checked box36653_13_gram510_checked

def box36653_13_gram502 : Tree 11 := .split 9 0x815282108152821081526052658081308210 5 8 (-150724620255938) box36653_13_gram503 box36653_13_gram504
private theorem box36653_13_gram502_checked : box36653_13_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram462_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram502_run box36653_13_gram502_left_eq box36653_13_gram502_right_eq box36653_13_gram503_checked box36653_13_gram504_checked

def box36653_13_gram462 : Tree 11 := .split 1 0x2150 0 8 (150724620255937) box36653_13_gram463 box36653_13_gram502
private theorem box36653_13_gram462_checked : box36653_13_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram461_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram462_run box36653_13_gram462_left_eq box36653_13_gram462_right_eq box36653_13_gram463_checked box36653_13_gram502_checked

private def box36653_13_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram461_right.bind (run row36653Orientation.signs 2 0x40854051))).map Grid.toRows)
private def box36653_13_gram511_run0 : Option (Grid 11) := box36653_13_gram511_run0Rows.map Grid.ofRows
private theorem box36653_13_gram511_run0_eq : (box36653_13_gram461_right.bind (run row36653Orientation.signs 2 0x40854051)) = box36653_13_gram511_run0 := by decide +kernel

private theorem box36653_13_gram511_run : box36653_13_gram461_right.bind (run row36653Orientation.signs 2 0x40854051) = box36653_13_gram511_run0 :=
  box36653_13_gram511_run0_eq

private def box36653_13_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram511_run0 0 0 0 8 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram511_left : Option (Grid 11) := box36653_13_gram511_leftRows.map Grid.ofRows
private theorem box36653_13_gram511_left_eq : splitChild? row36653Orientation.signs box36653_13_gram511_run0 0 0 0 8 (150724620255937) false = box36653_13_gram511_left := by decide +kernel

private def box36653_13_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram511_run0 0 0 0 8 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram511_right : Option (Grid 11) := box36653_13_gram511_rightRows.map Grid.ofRows
private theorem box36653_13_gram511_right_eq : splitChild? row36653Orientation.signs box36653_13_gram511_run0 0 0 0 8 (150724620255937) true = box36653_13_gram511_right := by decide +kernel

private theorem box36653_13_gram512_run : box36653_13_gram511_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram511_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram511_left

private def box36653_13_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram511_left 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram512_left : Option (Grid 11) := box36653_13_gram512_leftRows.map Grid.ofRows
private theorem box36653_13_gram512_left_eq : splitChild? row36653Orientation.signs box36653_13_gram511_left 0 0 5 8 (-150724620255938) false = box36653_13_gram512_left := by decide +kernel

private def box36653_13_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram511_left 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram512_right : Option (Grid 11) := box36653_13_gram512_rightRows.map Grid.ofRows
private theorem box36653_13_gram512_right_eq : splitChild? row36653Orientation.signs box36653_13_gram511_left 0 0 5 8 (-150724620255938) true = box36653_13_gram512_right := by decide +kernel

private def box36653_13_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram512_left.bind (run row36653Orientation.signs 8 0x60848054605240515041643065205410408560526580))).map Grid.toRows)
private def box36653_13_gram513_run0 : Option (Grid 11) := box36653_13_gram513_run0Rows.map Grid.ofRows
private theorem box36653_13_gram513_run0_eq : (box36653_13_gram512_left.bind (run row36653Orientation.signs 8 0x60848054605240515041643065205410408560526580)) = box36653_13_gram513_run0 := by decide +kernel

private def box36653_13_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram513_run0.bind (run row36653Orientation.signs 3 0x608480546052))).map Grid.toRows)
private def box36653_13_gram513_run8 : Option (Grid 11) := box36653_13_gram513_run8Rows.map Grid.ofRows
private theorem box36653_13_gram513_run8_eq : (box36653_13_gram513_run0.bind (run row36653Orientation.signs 3 0x608480546052)) = box36653_13_gram513_run8 := by decide +kernel

private theorem box36653_13_gram513_run : box36653_13_gram512_left.bind (run row36653Orientation.signs 11 0x60848054605240515041643065205410408560526580) = box36653_13_gram513_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60848054605240515041643065205410408560526580 box36653_13_gram513_run0_eq (box36653_13_gram513_run8_eq)

def box36653_13_gram513 : Tree 11 := .close 11 0x60848054605240515041643065205410408560526580
private theorem box36653_13_gram513_checked : box36653_13_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram512_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram513_run (by decide +kernel)

private theorem box36653_13_gram514_run : box36653_13_gram512_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram512_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram512_right

private def box36653_13_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram512_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram514_left : Option (Grid 11) := box36653_13_gram514_leftRows.map Grid.ofRows
private theorem box36653_13_gram514_left_eq : splitChild? row36653Orientation.signs box36653_13_gram512_right 0 0 0 5 (175480232555112) false = box36653_13_gram514_left := by decide +kernel

private def box36653_13_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram512_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram514_right : Option (Grid 11) := box36653_13_gram514_rightRows.map Grid.ofRows
private theorem box36653_13_gram514_right_eq : splitChild? row36653Orientation.signs box36653_13_gram512_right 0 0 0 5 (175480232555112) true = box36653_13_gram514_right := by decide +kernel

private theorem box36653_13_gram515_run : box36653_13_gram514_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram514_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram514_left

private def box36653_13_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram514_left 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram515_left : Option (Grid 11) := box36653_13_gram515_leftRows.map Grid.ofRows
private theorem box36653_13_gram515_left_eq : splitChild? row36653Orientation.signs box36653_13_gram514_left 0 0 0 8 (125969007956762) false = box36653_13_gram515_left := by decide +kernel

private def box36653_13_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram514_left 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram515_right : Option (Grid 11) := box36653_13_gram515_rightRows.map Grid.ofRows
private theorem box36653_13_gram515_right_eq : splitChild? row36653Orientation.signs box36653_13_gram514_left 0 0 0 8 (125969007956762) true = box36653_13_gram515_right := by decide +kernel

private def box36653_13_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram515_left.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a6436052438065a8a384a643405154804380))).map Grid.toRows)
private def box36653_13_gram516_run0 : Option (Grid 11) := box36653_13_gram516_run0Rows.map Grid.ofRows
private theorem box36653_13_gram516_run0_eq : (box36653_13_gram515_left.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a6436052438065a8a384a643405154804380)) = box36653_13_gram516_run0 := by decide +kernel

private def box36653_13_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run0.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a643))).map Grid.toRows)
private def box36653_13_gram516_run8 : Option (Grid 11) := box36653_13_gram516_run8Rows.map Grid.ofRows
private theorem box36653_13_gram516_run8_eq : (box36653_13_gram516_run0.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a643)) = box36653_13_gram516_run8 := by decide +kernel

private def box36653_13_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run8.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a64360524380))).map Grid.toRows)
private def box36653_13_gram516_run16 : Option (Grid 11) := box36653_13_gram516_run16Rows.map Grid.ofRows
private theorem box36653_13_gram516_run16_eq : (box36653_13_gram516_run8.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a64360524380)) = box36653_13_gram516_run16 := by decide +kernel

private def box36653_13_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run16.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a6436052405154804380))).map Grid.toRows)
private def box36653_13_gram516_run24 : Option (Grid 11) := box36653_13_gram516_run24Rows.map Grid.ofRows
private theorem box36653_13_gram516_run24_eq : (box36653_13_gram516_run16.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a6436052405154804380)) = box36653_13_gram516_run24 := by decide +kernel

private def box36653_13_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run24.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430))).map Grid.toRows)
private def box36653_13_gram516_run32 : Option (Grid 11) := box36653_13_gram516_run32Rows.map Grid.ofRows
private theorem box36653_13_gram516_run32_eq : (box36653_13_gram516_run24.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430)) = box36653_13_gram516_run32 := by decide +kernel

private def box36653_13_gram516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run32.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430))).map Grid.toRows)
private def box36653_13_gram516_run40 : Option (Grid 11) := box36653_13_gram516_run40Rows.map Grid.ofRows
private theorem box36653_13_gram516_run40_eq : (box36653_13_gram516_run32.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430)) = box36653_13_gram516_run40 := by decide +kernel

private def box36653_13_gram516_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run40.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520))).map Grid.toRows)
private def box36653_13_gram516_run48 : Option (Grid 11) := box36653_13_gram516_run48Rows.map Grid.ofRows
private theorem box36653_13_gram516_run48_eq : (box36653_13_gram516_run40.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520)) = box36653_13_gram516_run48 := by decide +kernel

private def box36653_13_gram516_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run48.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a643605240514380643065205410))).map Grid.toRows)
private def box36653_13_gram516_run56 : Option (Grid 11) := box36653_13_gram516_run56Rows.map Grid.ofRows
private theorem box36653_13_gram516_run56_eq : (box36653_13_gram516_run48.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a643605240514380643065205410)) = box36653_13_gram516_run56 := by decide +kernel

private def box36653_13_gram516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run56.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a384))).map Grid.toRows)
private def box36653_13_gram516_run64 : Option (Grid 11) := box36653_13_gram516_run64Rows.map Grid.ofRows
private theorem box36653_13_gram516_run64_eq : (box36653_13_gram516_run56.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a384)) = box36653_13_gram516_run64 := by decide +kernel

private def box36653_13_gram516_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run64.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063))).map Grid.toRows)
private def box36653_13_gram516_run72 : Option (Grid 11) := box36653_13_gram516_run72Rows.map Grid.ofRows
private theorem box36653_13_gram516_run72_eq : (box36653_13_gram516_run64.bind (run row36653Orientation.signs 8 0x40866084605265406430652054104086406360524051438064306520541065a84063)) = box36653_13_gram516_run72 := by decide +kernel

private def box36653_13_gram516_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run72.bind (run row36653Orientation.signs 8 0x408660846052654064306520541040864063))).map Grid.toRows)
private def box36653_13_gram516_run80 : Option (Grid 11) := box36653_13_gram516_run80Rows.map Grid.ofRows
private theorem box36653_13_gram516_run80_eq : (box36653_13_gram516_run72.bind (run row36653Orientation.signs 8 0x408660846052654064306520541040864063)) = box36653_13_gram516_run80 := by decide +kernel

private def box36653_13_gram516_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram516_run80.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_13_gram516_run88 : Option (Grid 11) := box36653_13_gram516_run88Rows.map Grid.ofRows
private theorem box36653_13_gram516_run88_eq : (box36653_13_gram516_run80.bind (run row36653Orientation.signs 1 0x4086)) = box36653_13_gram516_run88 := by decide +kernel

private theorem box36653_13_gram516_run : box36653_13_gram515_left.bind (run row36653Orientation.signs 89 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a6436052438065a8a384a643405154804380) = box36653_13_gram516_run88 :=
  run_from_eq row36653Orientation.signs 8 81 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a6436052438065a8a384a643405154804380 box36653_13_gram516_run0_eq (run_from_eq row36653Orientation.signs 8 73 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a643 box36653_13_gram516_run8_eq (run_from_eq row36653Orientation.signs 8 65 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a64360524380 box36653_13_gram516_run16_eq (run_from_eq row36653Orientation.signs 8 57 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a6436052405154804380 box36653_13_gram516_run24_eq (run_from_eq row36653Orientation.signs 8 49 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430 box36653_13_gram516_run32_eq (run_from_eq row36653Orientation.signs 8 41 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430 box36653_13_gram516_run40_eq (run_from_eq row36653Orientation.signs 8 33 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520 box36653_13_gram516_run48_eq (run_from_eq row36653Orientation.signs 8 25 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a643605240514380643065205410 box36653_13_gram516_run56_eq (run_from_eq row36653Orientation.signs 8 17 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a384 box36653_13_gram516_run64_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084605265406430652054104086406360524051438064306520541065a84063 box36653_13_gram516_run72_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846052654064306520541040864063 box36653_13_gram516_run80_eq (box36653_13_gram516_run88_eq)))))))))))

def box36653_13_gram516 : Tree 11 := .close 89 0x40866084605265406430652054104086406360524051438064306520541065a84063a6436052405143806520541065a8a3844063a64360524051438064306520541065a84063a64360524051438064306520541065a8a3844063a643605243806430652065a8a3844063a643605243806430652065a84063a64360524051548043806430652065a8a3844063a6436052438064306520406360526430652065a8a6436052438065a8a384a643405154804380
private theorem box36653_13_gram516_checked : box36653_13_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram515_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram516_run (by decide +kernel)

private def box36653_13_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram515_right.bind (run row36653Orientation.signs 8 0x40866052652065a8a6436052438064306520408560524051658054804380))).map Grid.toRows)
private def box36653_13_gram517_run0 : Option (Grid 11) := box36653_13_gram517_run0Rows.map Grid.ofRows
private theorem box36653_13_gram517_run0_eq : (box36653_13_gram515_right.bind (run row36653Orientation.signs 8 0x40866052652065a8a6436052438064306520408560524051658054804380)) = box36653_13_gram517_run0 := by decide +kernel

private def box36653_13_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram517_run0.bind (run row36653Orientation.signs 7 0x40866052652065a8a64360524380))).map Grid.toRows)
private def box36653_13_gram517_run8 : Option (Grid 11) := box36653_13_gram517_run8Rows.map Grid.ofRows
private theorem box36653_13_gram517_run8_eq : (box36653_13_gram517_run0.bind (run row36653Orientation.signs 7 0x40866052652065a8a64360524380)) = box36653_13_gram517_run8 := by decide +kernel

private theorem box36653_13_gram517_run : box36653_13_gram515_right.bind (run row36653Orientation.signs 15 0x40866052652065a8a6436052438064306520408560524051658054804380) = box36653_13_gram517_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x40866052652065a8a6436052438064306520408560524051658054804380 box36653_13_gram517_run0_eq (box36653_13_gram517_run8_eq)

def box36653_13_gram517 : Tree 11 := .close 15 0x40866052652065a8a6436052438064306520408560524051658054804380
private theorem box36653_13_gram517_checked : box36653_13_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram515_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram517_run (by decide +kernel)

def box36653_13_gram515 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram516 box36653_13_gram517
private theorem box36653_13_gram515_checked : box36653_13_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram514_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram515_run box36653_13_gram515_left_eq box36653_13_gram515_right_eq box36653_13_gram516_checked box36653_13_gram517_checked

private def box36653_13_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram514_right.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051652054104085a0846052405165805480))).map Grid.toRows)
private def box36653_13_gram518_run0 : Option (Grid 11) := box36653_13_gram518_run0Rows.map Grid.ofRows
private theorem box36653_13_gram518_run0_eq : (box36653_13_gram514_right.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051652054104085a0846052405165805480)) = box36653_13_gram518_run0 := by decide +kernel

private def box36653_13_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram518_run0.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051))).map Grid.toRows)
private def box36653_13_gram518_run8 : Option (Grid 11) := box36653_13_gram518_run8Rows.map Grid.ofRows
private theorem box36653_13_gram518_run8_eq : (box36653_13_gram518_run0.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051)) = box36653_13_gram518_run8 := by decide +kernel

private def box36653_13_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram518_run8.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a64360524051))).map Grid.toRows)
private def box36653_13_gram518_run16 : Option (Grid 11) := box36653_13_gram518_run16Rows.map Grid.ofRows
private theorem box36653_13_gram518_run16_eq : (box36653_13_gram518_run8.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a64360524051)) = box36653_13_gram518_run16 := by decide +kernel

private def box36653_13_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram518_run16.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360))).map Grid.toRows)
private def box36653_13_gram518_run24 : Option (Grid 11) := box36653_13_gram518_run24Rows.map Grid.ofRows
private theorem box36653_13_gram518_run24_eq : (box36653_13_gram518_run16.bind (run row36653Orientation.signs 8 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360)) = box36653_13_gram518_run24 := by decide +kernel

private def box36653_13_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram518_run24.bind (run row36653Orientation.signs 7 0x652060a4a064a054506260524051))).map Grid.toRows)
private def box36653_13_gram518_run32 : Option (Grid 11) := box36653_13_gram518_run32Rows.map Grid.ofRows
private theorem box36653_13_gram518_run32_eq : (box36653_13_gram518_run24.bind (run row36653Orientation.signs 7 0x652060a4a064a054506260524051)) = box36653_13_gram518_run32 := by decide +kernel

private theorem box36653_13_gram518_run : box36653_13_gram514_right.bind (run row36653Orientation.signs 39 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051652054104085a0846052405165805480) = box36653_13_gram518_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051652054104085a0846052405165805480 box36653_13_gram518_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051 box36653_13_gram518_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a64360524051 box36653_13_gram518_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360 box36653_13_gram518_run24_eq (box36653_13_gram518_run32_eq))))

def box36653_13_gram518 : Tree 11 := .close 39 0x652060a4a064a054506260524051541065a840a6a685a083605264a0a360a6406520a685a054a083a643605240514380a36065205410a685a05460524051652054104085a0846052405165805480
private theorem box36653_13_gram518_checked : box36653_13_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram514_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram518_run (by decide +kernel)

def box36653_13_gram514 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram515 box36653_13_gram518
private theorem box36653_13_gram514_checked : box36653_13_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram512_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram514_run box36653_13_gram514_left_eq box36653_13_gram514_right_eq box36653_13_gram515_checked box36653_13_gram518_checked

def box36653_13_gram512 : Tree 11 := .split 0 0x0 5 8 (-150724620255938) box36653_13_gram513 box36653_13_gram514
private theorem box36653_13_gram512_checked : box36653_13_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram511_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram512_run box36653_13_gram512_left_eq box36653_13_gram512_right_eq box36653_13_gram513_checked box36653_13_gram514_checked

private def box36653_13_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram511_right.bind (run row36653Orientation.signs 8 0x605460526450652054104085506260526580))).map Grid.toRows)
private def box36653_13_gram519_run0 : Option (Grid 11) := box36653_13_gram519_run0Rows.map Grid.ofRows
private theorem box36653_13_gram519_run0_eq : (box36653_13_gram511_right.bind (run row36653Orientation.signs 8 0x605460526450652054104085506260526580)) = box36653_13_gram519_run0 := by decide +kernel

private def box36653_13_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram519_run0.bind (run row36653Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36653_13_gram519_run8 : Option (Grid 11) := box36653_13_gram519_run8Rows.map Grid.ofRows
private theorem box36653_13_gram519_run8_eq : (box36653_13_gram519_run0.bind (run row36653Orientation.signs 1 0x6054)) = box36653_13_gram519_run8 := by decide +kernel

private theorem box36653_13_gram519_run : box36653_13_gram511_right.bind (run row36653Orientation.signs 9 0x605460526450652054104085506260526580) = box36653_13_gram519_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605460526450652054104085506260526580 box36653_13_gram519_run0_eq (box36653_13_gram519_run8_eq)

def box36653_13_gram519 : Tree 11 := .close 9 0x605460526450652054104085506260526580
private theorem box36653_13_gram519_checked : box36653_13_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram511_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram519_run (by decide +kernel)

def box36653_13_gram511 : Tree 11 := .split 2 0x40854051 0 8 (150724620255937) box36653_13_gram512 box36653_13_gram519
private theorem box36653_13_gram511_checked : box36653_13_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram461_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram511_run box36653_13_gram511_left_eq box36653_13_gram511_right_eq box36653_13_gram512_checked box36653_13_gram519_checked

def box36653_13_gram461 : Tree 11 := .split 0 0x0 0 5 (150724620255937) box36653_13_gram462 box36653_13_gram511
theorem box36653_13_gram461_checked : box36653_13_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram460_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram461_run box36653_13_gram461_left_eq box36653_13_gram461_right_eq box36653_13_gram462_checked box36653_13_gram511_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
