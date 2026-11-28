module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_7_gram305_run : box36653_7_gram304_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram304_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram304_left

private def box36653_7_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram304_left 0 0 0 5 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram305_left : Option (Grid 11) := box36653_7_gram305_leftRows.map Grid.ofRows
private theorem box36653_7_gram305_left_eq : splitChild? row36653Orientation.signs box36653_7_gram304_left 0 0 0 5 (146971197012409) false = box36653_7_gram305_left := by decide +kernel

private def box36653_7_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram304_left 0 0 0 5 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram305_right : Option (Grid 11) := box36653_7_gram305_rightRows.map Grid.ofRows
private theorem box36653_7_gram305_right_eq : splitChild? row36653Orientation.signs box36653_7_gram304_left 0 0 0 5 (146971197012409) true = box36653_7_gram305_right := by decide +kernel

private def box36653_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram305_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram306_run0 : Option (Grid 11) := box36653_7_gram306_run0Rows.map Grid.ofRows
private theorem box36653_7_gram306_run0_eq : (box36653_7_gram305_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram306_run0 := by decide +kernel

private theorem box36653_7_gram306_run : box36653_7_gram305_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram306_run0 :=
  box36653_7_gram306_run0_eq

private def box36653_7_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram306_run0 0 0 0 8 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram306_left : Option (Grid 11) := box36653_7_gram306_leftRows.map Grid.ofRows
private theorem box36653_7_gram306_left_eq : splitChild? row36653Orientation.signs box36653_7_gram306_run0 0 0 0 8 (146971197012409) false = box36653_7_gram306_left := by decide +kernel

private def box36653_7_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram306_run0 0 0 0 8 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram306_right : Option (Grid 11) := box36653_7_gram306_rightRows.map Grid.ofRows
private theorem box36653_7_gram306_right_eq : splitChild? row36653Orientation.signs box36653_7_gram306_run0 0 0 0 8 (146971197012409) true = box36653_7_gram306_right := by decide +kernel

private theorem box36653_7_gram307_run : box36653_7_gram306_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram306_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram306_left

private def box36653_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram306_left 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram307_left : Option (Grid 11) := box36653_7_gram307_leftRows.map Grid.ofRows
private theorem box36653_7_gram307_left_eq : splitChild? row36653Orientation.signs box36653_7_gram306_left 0 0 5 8 (-146971197012410) false = box36653_7_gram307_left := by decide +kernel

private def box36653_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram306_left 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram307_right : Option (Grid 11) := box36653_7_gram307_rightRows.map Grid.ofRows
private theorem box36653_7_gram307_right_eq : splitChild? row36653Orientation.signs box36653_7_gram306_left 0 0 5 8 (-146971197012410) true = box36653_7_gram307_right := by decide +kernel

private def box36653_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram307_left.bind (run row36653Orientation.signs 5 0xa685605265a854a882a5))).map Grid.toRows)
private def box36653_7_gram308_run0 : Option (Grid 11) := box36653_7_gram308_run0Rows.map Grid.ofRows
private theorem box36653_7_gram308_run0_eq : (box36653_7_gram307_left.bind (run row36653Orientation.signs 5 0xa685605265a854a882a5)) = box36653_7_gram308_run0 := by decide +kernel

private theorem box36653_7_gram308_run : box36653_7_gram307_left.bind (run row36653Orientation.signs 5 0xa685605265a854a882a5) = box36653_7_gram308_run0 :=
  box36653_7_gram308_run0_eq

private def box36653_7_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram308_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram308_left : Option (Grid 11) := box36653_7_gram308_leftRows.map Grid.ofRows
private theorem box36653_7_gram308_left_eq : splitChild? row36653Orientation.signs box36653_7_gram308_run0 0 0 0 5 (121628468289456) false = box36653_7_gram308_left := by decide +kernel

private def box36653_7_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram308_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram308_right : Option (Grid 11) := box36653_7_gram308_rightRows.map Grid.ofRows
private theorem box36653_7_gram308_right_eq : splitChild? row36653Orientation.signs box36653_7_gram308_run0 0 0 0 5 (121628468289456) true = box36653_7_gram308_right := by decide +kernel

private def box36653_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram308_left.bind (run row36653Orientation.signs 4 0x4210408581502150))).map Grid.toRows)
private def box36653_7_gram309_run0 : Option (Grid 11) := box36653_7_gram309_run0Rows.map Grid.ofRows
private theorem box36653_7_gram309_run0_eq : (box36653_7_gram308_left.bind (run row36653Orientation.signs 4 0x4210408581502150)) = box36653_7_gram309_run0 := by decide +kernel

private theorem box36653_7_gram309_run : box36653_7_gram308_left.bind (run row36653Orientation.signs 4 0x4210408581502150) = box36653_7_gram309_run0 :=
  box36653_7_gram309_run0_eq

private def box36653_7_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram309_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram309_left : Option (Grid 11) := box36653_7_gram309_leftRows.map Grid.ofRows
private theorem box36653_7_gram309_left_eq : splitChild? row36653Orientation.signs box36653_7_gram309_run0 0 0 0 8 (121628468289456) false = box36653_7_gram309_left := by decide +kernel

private def box36653_7_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram309_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram309_right : Option (Grid 11) := box36653_7_gram309_rightRows.map Grid.ofRows
private theorem box36653_7_gram309_right_eq : splitChild? row36653Orientation.signs box36653_7_gram309_run0 0 0 0 8 (121628468289456) true = box36653_7_gram309_right := by decide +kernel

private def box36653_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram309_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a083a342428664a0a054a0528210a285a083438081508210))).map Grid.toRows)
private def box36653_7_gram310_run0 : Option (Grid 11) := box36653_7_gram310_run0Rows.map Grid.ofRows
private theorem box36653_7_gram310_run0_eq : (box36653_7_gram309_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a083a342428664a0a054a0528210a285a083438081508210)) = box36653_7_gram310_run0 := by decide +kernel

private def box36653_7_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram310_run0.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a083a342428664a0))).map Grid.toRows)
private def box36653_7_gram310_run8 : Option (Grid 11) := box36653_7_gram310_run8Rows.map Grid.ofRows
private theorem box36653_7_gram310_run8_eq : (box36653_7_gram310_run0.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a083a342428664a0)) = box36653_7_gram310_run8 := by decide +kernel

private theorem box36653_7_gram310_run : box36653_7_gram309_left.bind (run row36653Orientation.signs 16 0xa45040a5a083a360a083a342428664a0a054a0528210a285a083438081508210) = box36653_7_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa45040a5a083a360a083a342428664a0a054a0528210a285a083438081508210 box36653_7_gram310_run0_eq (box36653_7_gram310_run8_eq)

def box36653_7_gram310 : Tree 11 := .close 16 0xa45040a5a083a360a083a342428664a0a054a0528210a285a083438081508210
private theorem box36653_7_gram310_checked : box36653_7_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram309_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram310_run (by decide +kernel)

private def box36653_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram309_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a05264314380326064506120a28540856184318081508210))).map Grid.toRows)
private def box36653_7_gram311_run0 : Option (Grid 11) := box36653_7_gram311_run0Rows.map Grid.ofRows
private theorem box36653_7_gram311_run0_eq : (box36653_7_gram309_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a05264314380326064506120a28540856184318081508210)) = box36653_7_gram311_run0 := by decide +kernel

private def box36653_7_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram311_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143803260))).map Grid.toRows)
private def box36653_7_gram311_run8 : Option (Grid 11) := box36653_7_gram311_run8Rows.map Grid.ofRows
private theorem box36653_7_gram311_run8_eq : (box36653_7_gram311_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a052643143803260)) = box36653_7_gram311_run8 := by decide +kernel

private def box36653_7_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram311_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410))).map Grid.toRows)
private def box36653_7_gram311_run16 : Option (Grid 11) := box36653_7_gram311_run16Rows.map Grid.ofRows
private theorem box36653_7_gram311_run16_eq : (box36653_7_gram311_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410)) = box36653_7_gram311_run16 := by decide +kernel

private theorem box36653_7_gram311_run : box36653_7_gram309_right.bind (run row36653Orientation.signs 21 0xa054a08354a0a360541040a5a083a3424286a05264314380326064506120a28540856184318081508210) = box36653_7_gram311_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa054a08354a0a360541040a5a083a3424286a05264314380326064506120a28540856184318081508210 box36653_7_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa054a08354a0a360541040a5a083a3424286a052643143803260 box36653_7_gram311_run8_eq (box36653_7_gram311_run16_eq))

def box36653_7_gram311 : Tree 11 := .close 21 0xa054a08354a0a360541040a5a083a3424286a05264314380326064506120a28540856184318081508210
private theorem box36653_7_gram311_checked : box36653_7_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram309_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram311_run (by decide +kernel)

def box36653_7_gram309 : Tree 11 := .split 4 0x4210408581502150 0 8 (121628468289456) box36653_7_gram310 box36653_7_gram311
private theorem box36653_7_gram309_checked : box36653_7_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram309_run box36653_7_gram309_left_eq box36653_7_gram309_right_eq box36653_7_gram310_checked box36653_7_gram311_checked

private def box36653_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram308_right.bind (run row36653Orientation.signs 8 0xa052a28561208210408561846052405181502150))).map Grid.toRows)
private def box36653_7_gram312_run0 : Option (Grid 11) := box36653_7_gram312_run0Rows.map Grid.ofRows
private theorem box36653_7_gram312_run0_eq : (box36653_7_gram308_right.bind (run row36653Orientation.signs 8 0xa052a28561208210408561846052405181502150)) = box36653_7_gram312_run0 := by decide +kernel

private def box36653_7_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram312_run0.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_7_gram312_run8 : Option (Grid 11) := box36653_7_gram312_run8Rows.map Grid.ofRows
private theorem box36653_7_gram312_run8_eq : (box36653_7_gram312_run0.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_7_gram312_run8 := by decide +kernel

private theorem box36653_7_gram312_run : box36653_7_gram308_right.bind (run row36653Orientation.signs 10 0xa052a28561208210408561846052405181502150) = box36653_7_gram312_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa052a28561208210408561846052405181502150 box36653_7_gram312_run0_eq (box36653_7_gram312_run8_eq)

private def box36653_7_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram312_run8 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram312_left : Option (Grid 11) := box36653_7_gram312_leftRows.map Grid.ofRows
private theorem box36653_7_gram312_left_eq : splitChild? row36653Orientation.signs box36653_7_gram312_run8 0 0 0 8 (121628468289456) false = box36653_7_gram312_left := by decide +kernel

private def box36653_7_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram312_run8 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram312_right : Option (Grid 11) := box36653_7_gram312_rightRows.map Grid.ofRows
private theorem box36653_7_gram312_right_eq : splitChild? row36653Orientation.signs box36653_7_gram312_run8 0 0 0 8 (121628468289456) true = box36653_7_gram312_right := by decide +kernel

private def box36653_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram312_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a054a08364315480438031808150))).map Grid.toRows)
private def box36653_7_gram313_run0 : Option (Grid 11) := box36653_7_gram313_run0Rows.map Grid.ofRows
private theorem box36653_7_gram313_run0_eq : (box36653_7_gram312_left.bind (run row36653Orientation.signs 8 0xa054a083a36054104086a054a08364315480438031808150)) = box36653_7_gram313_run0 := by decide +kernel

private def box36653_7_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram313_run0.bind (run row36653Orientation.signs 4 0xa054a083a3605410))).map Grid.toRows)
private def box36653_7_gram313_run8 : Option (Grid 11) := box36653_7_gram313_run8Rows.map Grid.ofRows
private theorem box36653_7_gram313_run8_eq : (box36653_7_gram313_run0.bind (run row36653Orientation.signs 4 0xa054a083a3605410)) = box36653_7_gram313_run8 := by decide +kernel

private theorem box36653_7_gram313_run : box36653_7_gram312_left.bind (run row36653Orientation.signs 12 0xa054a083a36054104086a054a08364315480438031808150) = box36653_7_gram313_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a36054104086a054a08364315480438031808150 box36653_7_gram313_run0_eq (box36653_7_gram313_run8_eq)

def box36653_7_gram313 : Tree 11 := .close 12 0xa054a083a36054104086a054a08364315480438031808150
private theorem box36653_7_gram313_checked : box36653_7_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram313_run (by decide +kernel)

private def box36653_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram312_right.bind (run row36653Orientation.signs 8 0x846064104086614360526431658043803180))).map Grid.toRows)
private def box36653_7_gram314_run0 : Option (Grid 11) := box36653_7_gram314_run0Rows.map Grid.ofRows
private theorem box36653_7_gram314_run0_eq : (box36653_7_gram312_right.bind (run row36653Orientation.signs 8 0x846064104086614360526431658043803180)) = box36653_7_gram314_run0 := by decide +kernel

private def box36653_7_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram314_run0.bind (run row36653Orientation.signs 1 0x8460))).map Grid.toRows)
private def box36653_7_gram314_run8 : Option (Grid 11) := box36653_7_gram314_run8Rows.map Grid.ofRows
private theorem box36653_7_gram314_run8_eq : (box36653_7_gram314_run0.bind (run row36653Orientation.signs 1 0x8460)) = box36653_7_gram314_run8 := by decide +kernel

private theorem box36653_7_gram314_run : box36653_7_gram312_right.bind (run row36653Orientation.signs 9 0x846064104086614360526431658043803180) = box36653_7_gram314_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x846064104086614360526431658043803180 box36653_7_gram314_run0_eq (box36653_7_gram314_run8_eq)

def box36653_7_gram314 : Tree 11 := .close 9 0x846064104086614360526431658043803180
private theorem box36653_7_gram314_checked : box36653_7_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram314_run (by decide +kernel)

def box36653_7_gram312 : Tree 11 := .split 10 0xa052a28561208210408561846052405181502150 0 8 (121628468289456) box36653_7_gram313 box36653_7_gram314
private theorem box36653_7_gram312_checked : box36653_7_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram312_run box36653_7_gram312_left_eq box36653_7_gram312_right_eq box36653_7_gram313_checked box36653_7_gram314_checked

def box36653_7_gram308 : Tree 11 := .split 5 0xa685605265a854a882a5 0 5 (121628468289456) box36653_7_gram309 box36653_7_gram312
private theorem box36653_7_gram308_checked : box36653_7_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram308_run box36653_7_gram308_left_eq box36653_7_gram308_right_eq box36653_7_gram309_checked box36653_7_gram312_checked

private theorem box36653_7_gram315_run : box36653_7_gram307_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram307_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram307_right

private def box36653_7_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram307_right 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram315_left : Option (Grid 11) := box36653_7_gram315_leftRows.map Grid.ofRows
private theorem box36653_7_gram315_left_eq : splitChild? row36653Orientation.signs box36653_7_gram307_right 0 0 0 5 (121628468289456) false = box36653_7_gram315_left := by decide +kernel

private def box36653_7_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram307_right 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram315_right : Option (Grid 11) := box36653_7_gram315_rightRows.map Grid.ofRows
private theorem box36653_7_gram315_right_eq : splitChild? row36653Orientation.signs box36653_7_gram307_right 0 0 0 5 (121628468289456) true = box36653_7_gram315_right := by decide +kernel

private def box36653_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram315_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram316_run0 : Option (Grid 11) := box36653_7_gram316_run0Rows.map Grid.ofRows
private theorem box36653_7_gram316_run0_eq : (box36653_7_gram315_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram316_run0 := by decide +kernel

private theorem box36653_7_gram316_run : box36653_7_gram315_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram316_run0 :=
  box36653_7_gram316_run0_eq

private def box36653_7_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram316_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram316_left : Option (Grid 11) := box36653_7_gram316_leftRows.map Grid.ofRows
private theorem box36653_7_gram316_left_eq : splitChild? row36653Orientation.signs box36653_7_gram316_run0 0 0 0 8 (121628468289456) false = box36653_7_gram316_left := by decide +kernel

private def box36653_7_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram316_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram316_right : Option (Grid 11) := box36653_7_gram316_rightRows.map Grid.ofRows
private theorem box36653_7_gram316_right_eq : splitChild? row36653Orientation.signs box36653_7_gram316_run0 0 0 0 8 (121628468289456) true = box36653_7_gram316_right := by decide +kernel

private def box36653_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram316_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_7_gram317_run0 : Option (Grid 11) := box36653_7_gram317_run0Rows.map Grid.ofRows
private theorem box36653_7_gram317_run0_eq : (box36653_7_gram316_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_7_gram317_run0 := by decide +kernel

private theorem box36653_7_gram317_run : box36653_7_gram316_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_7_gram317_run0 :=
  box36653_7_gram317_run0_eq

private def box36653_7_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram317_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram317_left : Option (Grid 11) := box36653_7_gram317_leftRows.map Grid.ofRows
private theorem box36653_7_gram317_left_eq : splitChild? row36653Orientation.signs box36653_7_gram317_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram317_left := by decide +kernel

private def box36653_7_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram317_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram317_right : Option (Grid 11) := box36653_7_gram317_rightRows.map Grid.ofRows
private theorem box36653_7_gram317_right_eq : splitChild? row36653Orientation.signs box36653_7_gram317_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram317_right := by decide +kernel

private def box36653_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram317_left.bind (run row36653Orientation.signs 7 0xa0523260a2856052821065a88150))).map Grid.toRows)
private def box36653_7_gram318_run0 : Option (Grid 11) := box36653_7_gram318_run0Rows.map Grid.ofRows
private theorem box36653_7_gram318_run0_eq : (box36653_7_gram317_left.bind (run row36653Orientation.signs 7 0xa0523260a2856052821065a88150)) = box36653_7_gram318_run0 := by decide +kernel

private theorem box36653_7_gram318_run : box36653_7_gram317_left.bind (run row36653Orientation.signs 7 0xa0523260a2856052821065a88150) = box36653_7_gram318_run0 :=
  box36653_7_gram318_run0_eq

private def box36653_7_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram318_run0 0 0 0 5 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram318_left : Option (Grid 11) := box36653_7_gram318_leftRows.map Grid.ofRows
private theorem box36653_7_gram318_left_eq : splitChild? row36653Orientation.signs box36653_7_gram318_run0 0 0 0 5 (108957103927980) false = box36653_7_gram318_left := by decide +kernel

private def box36653_7_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram318_run0 0 0 0 5 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram318_right : Option (Grid 11) := box36653_7_gram318_rightRows.map Grid.ofRows
private theorem box36653_7_gram318_right_eq : splitChild? row36653Orientation.signs box36653_7_gram318_run0 0 0 0 5 (108957103927980) true = box36653_7_gram318_right := by decide +kernel

private def box36653_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram318_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_7_gram319_run0 : Option (Grid 11) := box36653_7_gram319_run0Rows.map Grid.ofRows
private theorem box36653_7_gram319_run0_eq : (box36653_7_gram318_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150)) = box36653_7_gram319_run0 := by decide +kernel

private theorem box36653_7_gram319_run : box36653_7_gram318_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321318081502150) = box36653_7_gram319_run0 :=
  box36653_7_gram319_run0_eq

def box36653_7_gram319 : Tree 11 := .close 8 0x50a880a5a085a083a321318081502150
private theorem box36653_7_gram319_checked : box36653_7_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram318_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram319_run (by decide +kernel)

private def box36653_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram318_right.bind (run row36653Orientation.signs 7 0xa850a085a083a321318081502150))).map Grid.toRows)
private def box36653_7_gram320_run0 : Option (Grid 11) := box36653_7_gram320_run0Rows.map Grid.ofRows
private theorem box36653_7_gram320_run0_eq : (box36653_7_gram318_right.bind (run row36653Orientation.signs 7 0xa850a085a083a321318081502150)) = box36653_7_gram320_run0 := by decide +kernel

private theorem box36653_7_gram320_run : box36653_7_gram318_right.bind (run row36653Orientation.signs 7 0xa850a085a083a321318081502150) = box36653_7_gram320_run0 :=
  box36653_7_gram320_run0_eq

def box36653_7_gram320 : Tree 11 := .close 7 0xa850a085a083a321318081502150
private theorem box36653_7_gram320_checked : box36653_7_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram318_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram320_run (by decide +kernel)

def box36653_7_gram318 : Tree 11 := .split 7 0xa0523260a2856052821065a88150 0 5 (108957103927980) box36653_7_gram319 box36653_7_gram320
private theorem box36653_7_gram318_checked : box36653_7_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram317_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram318_run box36653_7_gram318_left_eq box36653_7_gram318_right_eq box36653_7_gram319_checked box36653_7_gram320_checked

private def box36653_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram317_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_7_gram321_run0 : Option (Grid 11) := box36653_7_gram321_run0Rows.map Grid.ofRows
private theorem box36653_7_gram321_run0_eq : (box36653_7_gram317_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_7_gram321_run0 := by decide +kernel

private theorem box36653_7_gram321_run : box36653_7_gram317_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_7_gram321_run0 :=
  box36653_7_gram321_run0_eq

private def box36653_7_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram321_run0 0 0 5 8 (-108957103927982) false).map Grid.toRows)
private def box36653_7_gram321_left : Option (Grid 11) := box36653_7_gram321_leftRows.map Grid.ofRows
private theorem box36653_7_gram321_left_eq : splitChild? row36653Orientation.signs box36653_7_gram321_run0 0 0 5 8 (-108957103927982) false = box36653_7_gram321_left := by decide +kernel

private def box36653_7_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram321_run0 0 0 5 8 (-108957103927982) true).map Grid.toRows)
private def box36653_7_gram321_right : Option (Grid 11) := box36653_7_gram321_rightRows.map Grid.ofRows
private theorem box36653_7_gram321_right_eq : splitChild? row36653Orientation.signs box36653_7_gram321_run0 0 0 5 8 (-108957103927982) true = box36653_7_gram321_right := by decide +kernel

private def box36653_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram321_left.bind (run row36653Orientation.signs 8 0xa23132a0a380a180a386a685a285a0856582318082508150))).map Grid.toRows)
private def box36653_7_gram322_run0 : Option (Grid 11) := box36653_7_gram322_run0Rows.map Grid.ofRows
private theorem box36653_7_gram322_run0_eq : (box36653_7_gram321_left.bind (run row36653Orientation.signs 8 0xa23132a0a380a180a386a685a285a0856582318082508150)) = box36653_7_gram322_run0 := by decide +kernel

private def box36653_7_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram322_run0.bind (run row36653Orientation.signs 4 0xa23132a0a380a180))).map Grid.toRows)
private def box36653_7_gram322_run8 : Option (Grid 11) := box36653_7_gram322_run8Rows.map Grid.ofRows
private theorem box36653_7_gram322_run8_eq : (box36653_7_gram322_run0.bind (run row36653Orientation.signs 4 0xa23132a0a380a180)) = box36653_7_gram322_run8 := by decide +kernel

private theorem box36653_7_gram322_run : box36653_7_gram321_left.bind (run row36653Orientation.signs 12 0xa23132a0a380a180a386a685a285a0856582318082508150) = box36653_7_gram322_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa23132a0a380a180a386a685a285a0856582318082508150 box36653_7_gram322_run0_eq (box36653_7_gram322_run8_eq)

def box36653_7_gram322 : Tree 11 := .close 12 0xa23132a0a380a180a386a685a285a0856582318082508150
private theorem box36653_7_gram322_checked : box36653_7_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram321_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram322_run (by decide +kernel)

private def box36653_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram321_right.bind (run row36653Orientation.signs 8 0xa341a431a32143a032a0a3804380a1803180815050a8a386a685a285a0856582408182508150))).map Grid.toRows)
private def box36653_7_gram323_run0 : Option (Grid 11) := box36653_7_gram323_run0Rows.map Grid.ofRows
private theorem box36653_7_gram323_run0_eq : (box36653_7_gram321_right.bind (run row36653Orientation.signs 8 0xa341a431a32143a032a0a3804380a1803180815050a8a386a685a285a0856582408182508150)) = box36653_7_gram323_run0 := by decide +kernel

private def box36653_7_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram323_run0.bind (run row36653Orientation.signs 8 0xa341a431a32143a032a0a3804380a1803180815050a8))).map Grid.toRows)
private def box36653_7_gram323_run8 : Option (Grid 11) := box36653_7_gram323_run8Rows.map Grid.ofRows
private theorem box36653_7_gram323_run8_eq : (box36653_7_gram323_run0.bind (run row36653Orientation.signs 8 0xa341a431a32143a032a0a3804380a1803180815050a8)) = box36653_7_gram323_run8 := by decide +kernel

private def box36653_7_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram323_run8.bind (run row36653Orientation.signs 3 0xa341a431a321))).map Grid.toRows)
private def box36653_7_gram323_run16 : Option (Grid 11) := box36653_7_gram323_run16Rows.map Grid.ofRows
private theorem box36653_7_gram323_run16_eq : (box36653_7_gram323_run8.bind (run row36653Orientation.signs 3 0xa341a431a321)) = box36653_7_gram323_run16 := by decide +kernel

private theorem box36653_7_gram323_run : box36653_7_gram321_right.bind (run row36653Orientation.signs 19 0xa341a431a32143a032a0a3804380a1803180815050a8a386a685a285a0856582408182508150) = box36653_7_gram323_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa341a431a32143a032a0a3804380a1803180815050a8a386a685a285a0856582408182508150 box36653_7_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa341a431a32143a032a0a3804380a1803180815050a8 box36653_7_gram323_run8_eq (box36653_7_gram323_run16_eq))

def box36653_7_gram323 : Tree 11 := .close 19 0xa341a431a32143a032a0a3804380a1803180815050a8a386a685a285a0856582408182508150
private theorem box36653_7_gram323_checked : box36653_7_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram321_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram323_run (by decide +kernel)

def box36653_7_gram321 : Tree 11 := .split 2 0xa052a285 5 8 (-108957103927982) box36653_7_gram322 box36653_7_gram323
private theorem box36653_7_gram321_checked : box36653_7_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram317_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram321_run box36653_7_gram321_left_eq box36653_7_gram321_right_eq box36653_7_gram322_checked box36653_7_gram323_checked

def box36653_7_gram317 : Tree 11 := .split 3 0x8210a0838150 5 8 (-121628468289458) box36653_7_gram318 box36653_7_gram321
private theorem box36653_7_gram317_checked : box36653_7_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram316_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram317_run box36653_7_gram317_left_eq box36653_7_gram317_right_eq box36653_7_gram318_checked box36653_7_gram321_checked

private def box36653_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram316_right.bind (run row36653Orientation.signs 2 0x42104083))).map Grid.toRows)
private def box36653_7_gram324_run0 : Option (Grid 11) := box36653_7_gram324_run0Rows.map Grid.ofRows
private theorem box36653_7_gram324_run0_eq : (box36653_7_gram316_right.bind (run row36653Orientation.signs 2 0x42104083)) = box36653_7_gram324_run0 := by decide +kernel

private theorem box36653_7_gram324_run : box36653_7_gram316_right.bind (run row36653Orientation.signs 2 0x42104083) = box36653_7_gram324_run0 :=
  box36653_7_gram324_run0_eq

private def box36653_7_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram324_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram324_left : Option (Grid 11) := box36653_7_gram324_leftRows.map Grid.ofRows
private theorem box36653_7_gram324_left_eq : splitChild? row36653Orientation.signs box36653_7_gram324_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram324_left := by decide +kernel

private def box36653_7_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram324_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram324_right : Option (Grid 11) := box36653_7_gram324_rightRows.map Grid.ofRows
private theorem box36653_7_gram324_right_eq : splitChild? row36653Orientation.signs box36653_7_gram324_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram324_right := by decide +kernel

private def box36653_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram324_left.bind (run row36653Orientation.signs 6 0x605265825310821031808150))).map Grid.toRows)
private def box36653_7_gram325_run0 : Option (Grid 11) := box36653_7_gram325_run0Rows.map Grid.ofRows
private theorem box36653_7_gram325_run0_eq : (box36653_7_gram324_left.bind (run row36653Orientation.signs 6 0x605265825310821031808150)) = box36653_7_gram325_run0 := by decide +kernel

private theorem box36653_7_gram325_run : box36653_7_gram324_left.bind (run row36653Orientation.signs 6 0x605265825310821031808150) = box36653_7_gram325_run0 :=
  box36653_7_gram325_run0_eq

private def box36653_7_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram325_run0 0 0 0 8 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram325_left : Option (Grid 11) := box36653_7_gram325_leftRows.map Grid.ofRows
private theorem box36653_7_gram325_left_eq : splitChild? row36653Orientation.signs box36653_7_gram325_run0 0 0 0 8 (134299832650932) false = box36653_7_gram325_left := by decide +kernel

private def box36653_7_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram325_run0 0 0 0 8 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram325_right : Option (Grid 11) := box36653_7_gram325_rightRows.map Grid.ofRows
private theorem box36653_7_gram325_right_eq : splitChild? row36653Orientation.signs box36653_7_gram325_run0 0 0 0 8 (134299832650932) true = box36653_7_gram325_right := by decide +kernel

private def box36653_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram325_left.bind (run row36653Orientation.signs 8 0x53a8a342538053604286a2856483658243808250))).map Grid.toRows)
private def box36653_7_gram326_run0 : Option (Grid 11) := box36653_7_gram326_run0Rows.map Grid.ofRows
private theorem box36653_7_gram326_run0_eq : (box36653_7_gram325_left.bind (run row36653Orientation.signs 8 0x53a8a342538053604286a2856483658243808250)) = box36653_7_gram326_run0 := by decide +kernel

private def box36653_7_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram326_run0.bind (run row36653Orientation.signs 2 0x53a8a342))).map Grid.toRows)
private def box36653_7_gram326_run8 : Option (Grid 11) := box36653_7_gram326_run8Rows.map Grid.ofRows
private theorem box36653_7_gram326_run8_eq : (box36653_7_gram326_run0.bind (run row36653Orientation.signs 2 0x53a8a342)) = box36653_7_gram326_run8 := by decide +kernel

private theorem box36653_7_gram326_run : box36653_7_gram325_left.bind (run row36653Orientation.signs 10 0x53a8a342538053604286a2856483658243808250) = box36653_7_gram326_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a342538053604286a2856483658243808250 box36653_7_gram326_run0_eq (box36653_7_gram326_run8_eq)

def box36653_7_gram326 : Tree 11 := .close 10 0x53a8a342538053604286a2856483658243808250
private theorem box36653_7_gram326_checked : box36653_7_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram325_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram326_run (by decide +kernel)

private def box36653_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram325_right.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543153603260821053a8a384605265805480438031808150))).map Grid.toRows)
private def box36653_7_gram327_run0 : Option (Grid 11) := box36653_7_gram327_run0Rows.map Grid.ofRows
private theorem box36653_7_gram327_run0_eq : (box36653_7_gram325_right.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543153603260821053a8a384605265805480438031808150)) = box36653_7_gram327_run0 := by decide +kernel

private def box36653_7_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram327_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a285a3545431536032608210))).map Grid.toRows)
private def box36653_7_gram327_run8 : Option (Grid 11) := box36653_7_gram327_run8Rows.map Grid.ofRows
private theorem box36653_7_gram327_run8_eq : (box36653_7_gram327_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a285a3545431536032608210)) = box36653_7_gram327_run8 := by decide +kernel

private def box36653_7_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram327_run8.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_7_gram327_run16 : Option (Grid 11) := box36653_7_gram327_run16Rows.map Grid.ofRows
private theorem box36653_7_gram327_run16_eq : (box36653_7_gram327_run8.bind (run row36653Orientation.signs 1 0x5320)) = box36653_7_gram327_run16 := by decide +kernel

private theorem box36653_7_gram327_run : box36653_7_gram325_right.bind (run row36653Orientation.signs 17 0x532053a832a8a285a354543153603260821053a8a384605265805480438031808150) = box36653_7_gram327_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x532053a832a8a285a354543153603260821053a8a384605265805480438031808150 box36653_7_gram327_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x532053a832a8a285a3545431536032608210 box36653_7_gram327_run8_eq (box36653_7_gram327_run16_eq))

def box36653_7_gram327 : Tree 11 := .close 17 0x532053a832a8a285a354543153603260821053a8a384605265805480438031808150
private theorem box36653_7_gram327_checked : box36653_7_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram325_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram327_run (by decide +kernel)

def box36653_7_gram325 : Tree 11 := .split 6 0x605265825310821031808150 0 8 (134299832650932) box36653_7_gram326 box36653_7_gram327
private theorem box36653_7_gram325_checked : box36653_7_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram324_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram325_run box36653_7_gram325_left_eq box36653_7_gram325_right_eq box36653_7_gram326_checked box36653_7_gram327_checked

private def box36653_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram324_right.bind (run row36653Orientation.signs 6 0x4286a2855310821031808150))).map Grid.toRows)
private def box36653_7_gram328_run0 : Option (Grid 11) := box36653_7_gram328_run0Rows.map Grid.ofRows
private theorem box36653_7_gram328_run0_eq : (box36653_7_gram324_right.bind (run row36653Orientation.signs 6 0x4286a2855310821031808150)) = box36653_7_gram328_run0 := by decide +kernel

private theorem box36653_7_gram328_run : box36653_7_gram324_right.bind (run row36653Orientation.signs 6 0x4286a2855310821031808150) = box36653_7_gram328_run0 :=
  box36653_7_gram328_run0_eq

private def box36653_7_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram328_run0 0 0 0 8 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram328_left : Option (Grid 11) := box36653_7_gram328_leftRows.map Grid.ofRows
private theorem box36653_7_gram328_left_eq : splitChild? row36653Orientation.signs box36653_7_gram328_run0 0 0 0 8 (134299832650932) false = box36653_7_gram328_left := by decide +kernel

private def box36653_7_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram328_run0 0 0 0 8 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram328_right : Option (Grid 11) := box36653_7_gram328_rightRows.map Grid.ofRows
private theorem box36653_7_gram328_right_eq : splitChild? row36653Orientation.signs box36653_7_gram328_run0 0 0 0 8 (134299832650932) true = box36653_7_gram328_right := by decide +kernel

private def box36653_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram328_left.bind (run row36653Orientation.signs 5 0x853053a8a34253804380))).map Grid.toRows)
private def box36653_7_gram329_run0 : Option (Grid 11) := box36653_7_gram329_run0Rows.map Grid.ofRows
private theorem box36653_7_gram329_run0_eq : (box36653_7_gram328_left.bind (run row36653Orientation.signs 5 0x853053a8a34253804380)) = box36653_7_gram329_run0 := by decide +kernel

private theorem box36653_7_gram329_run : box36653_7_gram328_left.bind (run row36653Orientation.signs 5 0x853053a8a34253804380) = box36653_7_gram329_run0 :=
  box36653_7_gram329_run0_eq

def box36653_7_gram329 : Tree 11 := .close 5 0x853053a8a34253804380
private theorem box36653_7_gram329_checked : box36653_7_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram329_run (by decide +kernel)

private def box36653_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram328_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180))).map Grid.toRows)
private def box36653_7_gram330_run0 : Option (Grid 11) := box36653_7_gram330_run0Rows.map Grid.ofRows
private theorem box36653_7_gram330_run0_eq : (box36653_7_gram328_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180)) = box36653_7_gram330_run0 := by decide +kernel

private theorem box36653_7_gram330_run : box36653_7_gram328_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180) = box36653_7_gram330_run0 :=
  box36653_7_gram330_run0_eq

def box36653_7_gram330 : Tree 11 := .close 7 0x80535380531053a8a34243803180
private theorem box36653_7_gram330_checked : box36653_7_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram328_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram330_run (by decide +kernel)

def box36653_7_gram328 : Tree 11 := .split 6 0x4286a2855310821031808150 0 8 (134299832650932) box36653_7_gram329 box36653_7_gram330
private theorem box36653_7_gram328_checked : box36653_7_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram328_run box36653_7_gram328_left_eq box36653_7_gram328_right_eq box36653_7_gram329_checked box36653_7_gram330_checked

def box36653_7_gram324 : Tree 11 := .split 2 0x42104083 5 8 (-121628468289458) box36653_7_gram325 box36653_7_gram328
private theorem box36653_7_gram324_checked : box36653_7_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram316_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram324_run box36653_7_gram324_left_eq box36653_7_gram324_right_eq box36653_7_gram325_checked box36653_7_gram328_checked

def box36653_7_gram316 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram317 box36653_7_gram324
private theorem box36653_7_gram316_checked : box36653_7_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram316_run box36653_7_gram316_left_eq box36653_7_gram316_right_eq box36653_7_gram317_checked box36653_7_gram324_checked

private def box36653_7_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram315_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_7_gram331_run0 : Option (Grid 11) := box36653_7_gram331_run0Rows.map Grid.ofRows
private theorem box36653_7_gram331_run0_eq : (box36653_7_gram315_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_7_gram331_run0 := by decide +kernel

private theorem box36653_7_gram331_run : box36653_7_gram315_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_7_gram331_run0 :=
  box36653_7_gram331_run0_eq

private def box36653_7_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram331_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram331_left : Option (Grid 11) := box36653_7_gram331_leftRows.map Grid.ofRows
private theorem box36653_7_gram331_left_eq : splitChild? row36653Orientation.signs box36653_7_gram331_run0 0 0 0 8 (121628468289456) false = box36653_7_gram331_left := by decide +kernel

private def box36653_7_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram331_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram331_right : Option (Grid 11) := box36653_7_gram331_rightRows.map Grid.ofRows
private theorem box36653_7_gram331_right_eq : splitChild? row36653Orientation.signs box36653_7_gram331_run0 0 0 0 8 (121628468289456) true = box36653_7_gram331_right := by decide +kernel

private def box36653_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram331_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_7_gram332_run0 : Option (Grid 11) := box36653_7_gram332_run0Rows.map Grid.ofRows
private theorem box36653_7_gram332_run0_eq : (box36653_7_gram331_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_7_gram332_run0 := by decide +kernel

private theorem box36653_7_gram332_run : box36653_7_gram331_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_7_gram332_run0 :=
  box36653_7_gram332_run0_eq

private def box36653_7_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram332_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram332_left : Option (Grid 11) := box36653_7_gram332_leftRows.map Grid.ofRows
private theorem box36653_7_gram332_left_eq : splitChild? row36653Orientation.signs box36653_7_gram332_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram332_left := by decide +kernel

private def box36653_7_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram332_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram332_right : Option (Grid 11) := box36653_7_gram332_rightRows.map Grid.ofRows
private theorem box36653_7_gram332_right_eq : splitChild? row36653Orientation.signs box36653_7_gram332_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram332_right := by decide +kernel

private def box36653_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram332_left.bind (run row36653Orientation.signs 8 0x618464a0a083a05232606120a685a285a384605243808210421065a840858150))).map Grid.toRows)
private def box36653_7_gram333_run0 : Option (Grid 11) := box36653_7_gram333_run0Rows.map Grid.ofRows
private theorem box36653_7_gram333_run0_eq : (box36653_7_gram332_left.bind (run row36653Orientation.signs 8 0x618464a0a083a05232606120a685a285a384605243808210421065a840858150)) = box36653_7_gram333_run0 := by decide +kernel

private def box36653_7_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram333_run0.bind (run row36653Orientation.signs 8 0x618464a0a083a05232606120a685a285))).map Grid.toRows)
private def box36653_7_gram333_run8 : Option (Grid 11) := box36653_7_gram333_run8Rows.map Grid.ofRows
private theorem box36653_7_gram333_run8_eq : (box36653_7_gram333_run0.bind (run row36653Orientation.signs 8 0x618464a0a083a05232606120a685a285)) = box36653_7_gram333_run8 := by decide +kernel

private theorem box36653_7_gram333_run : box36653_7_gram332_left.bind (run row36653Orientation.signs 16 0x618464a0a083a05232606120a685a285a384605243808210421065a840858150) = box36653_7_gram333_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x618464a0a083a05232606120a685a285a384605243808210421065a840858150 box36653_7_gram333_run0_eq (box36653_7_gram333_run8_eq)

private def box36653_7_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram333_run8 0 0 0 5 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram333_left : Option (Grid 11) := box36653_7_gram333_leftRows.map Grid.ofRows
private theorem box36653_7_gram333_left_eq : splitChild? row36653Orientation.signs box36653_7_gram333_run8 0 0 0 5 (134299832650932) false = box36653_7_gram333_left := by decide +kernel

private def box36653_7_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram333_run8 0 0 0 5 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram333_right : Option (Grid 11) := box36653_7_gram333_rightRows.map Grid.ofRows
private theorem box36653_7_gram333_right_eq : splitChild? row36653Orientation.signs box36653_7_gram333_run8 0 0 0 5 (134299832650932) true = box36653_7_gram333_right := by decide +kernel

private def box36653_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram333_left.bind (run row36653Orientation.signs 8 0xa420a2104210428640a5a085a083a342643182104286a2856184a054a0526431423154803180825081502150))).map Grid.toRows)
private def box36653_7_gram334_run0 : Option (Grid 11) := box36653_7_gram334_run0Rows.map Grid.ofRows
private theorem box36653_7_gram334_run0_eq : (box36653_7_gram333_left.bind (run row36653Orientation.signs 8 0xa420a2104210428640a5a085a083a342643182104286a2856184a054a0526431423154803180825081502150)) = box36653_7_gram334_run0 := by decide +kernel

private def box36653_7_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram334_run0.bind (run row36653Orientation.signs 8 0xa420a2104210428640a5a085a083a342643182104286a2856184a054))).map Grid.toRows)
private def box36653_7_gram334_run8 : Option (Grid 11) := box36653_7_gram334_run8Rows.map Grid.ofRows
private theorem box36653_7_gram334_run8_eq : (box36653_7_gram334_run0.bind (run row36653Orientation.signs 8 0xa420a2104210428640a5a085a083a342643182104286a2856184a054)) = box36653_7_gram334_run8 := by decide +kernel

private def box36653_7_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram334_run8.bind (run row36653Orientation.signs 6 0xa420a2104210428640a5a085))).map Grid.toRows)
private def box36653_7_gram334_run16 : Option (Grid 11) := box36653_7_gram334_run16Rows.map Grid.ofRows
private theorem box36653_7_gram334_run16_eq : (box36653_7_gram334_run8.bind (run row36653Orientation.signs 6 0xa420a2104210428640a5a085)) = box36653_7_gram334_run16 := by decide +kernel

private theorem box36653_7_gram334_run : box36653_7_gram333_left.bind (run row36653Orientation.signs 22 0xa420a2104210428640a5a085a083a342643182104286a2856184a054a0526431423154803180825081502150) = box36653_7_gram334_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa420a2104210428640a5a085a083a342643182104286a2856184a054a0526431423154803180825081502150 box36653_7_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa420a2104210428640a5a085a083a342643182104286a2856184a054 box36653_7_gram334_run8_eq (box36653_7_gram334_run16_eq))

def box36653_7_gram334 : Tree 11 := .close 22 0xa420a2104210428640a5a085a083a342643182104286a2856184a054a0526431423154803180825081502150
private theorem box36653_7_gram334_checked : box36653_7_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram333_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram334_run (by decide +kernel)

private def box36653_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram333_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a36053203210a685a054605240515480318021506520))).map Grid.toRows)
private def box36653_7_gram335_run0 : Option (Grid 11) := box36653_7_gram335_run0Rows.map Grid.ofRows
private theorem box36653_7_gram335_run0_eq : (box36653_7_gram333_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a36053203210a685a054605240515480318021506520)) = box36653_7_gram335_run0 := by decide +kernel

private def box36653_7_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram335_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a36053203210))).map Grid.toRows)
private def box36653_7_gram335_run8 : Option (Grid 11) := box36653_7_gram335_run8Rows.map Grid.ofRows
private theorem box36653_7_gram335_run8_eq : (box36653_7_gram335_run0.bind (run row36653Orientation.signs 7 0x53213250315053a8a36053203210)) = box36653_7_gram335_run8 := by decide +kernel

private theorem box36653_7_gram335_run : box36653_7_gram333_right.bind (run row36653Orientation.signs 15 0x53213250315053a8a36053203210a685a054605240515480318021506520) = box36653_7_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53213250315053a8a36053203210a685a054605240515480318021506520 box36653_7_gram335_run0_eq (box36653_7_gram335_run8_eq)

def box36653_7_gram335 : Tree 11 := .close 15 0x53213250315053a8a36053203210a685a054605240515480318021506520
private theorem box36653_7_gram335_checked : box36653_7_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram333_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram335_run (by decide +kernel)

def box36653_7_gram333 : Tree 11 := .split 16 0x618464a0a083a05232606120a685a285a384605243808210421065a840858150 0 5 (134299832650932) box36653_7_gram334 box36653_7_gram335
private theorem box36653_7_gram333_checked : box36653_7_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram332_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram333_run box36653_7_gram333_left_eq box36653_7_gram333_right_eq box36653_7_gram334_checked box36653_7_gram335_checked

private def box36653_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram332_right.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_7_gram336_run0 : Option (Grid 11) := box36653_7_gram336_run0Rows.map Grid.ofRows
private theorem box36653_7_gram336_run0_eq : (box36653_7_gram332_right.bind (run row36653Orientation.signs 1 0x4251)) = box36653_7_gram336_run0 := by decide +kernel

private theorem box36653_7_gram336_run : box36653_7_gram332_right.bind (run row36653Orientation.signs 1 0x4251) = box36653_7_gram336_run0 :=
  box36653_7_gram336_run0_eq

private def box36653_7_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram336_run0 0 0 0 5 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram336_left : Option (Grid 11) := box36653_7_gram336_leftRows.map Grid.ofRows
private theorem box36653_7_gram336_left_eq : splitChild? row36653Orientation.signs box36653_7_gram336_run0 0 0 0 5 (134299832650932) false = box36653_7_gram336_left := by decide +kernel

private def box36653_7_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram336_run0 0 0 0 5 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram336_right : Option (Grid 11) := box36653_7_gram336_rightRows.map Grid.ofRows
private theorem box36653_7_gram336_right_eq : splitChild? row36653Orientation.signs box36653_7_gram336_run0 0 0 0 5 (134299832650932) true = box36653_7_gram336_right := by decide +kernel

private def box36653_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram336_left.bind (run row36653Orientation.signs 8 0x853053a8a342428664a8a685a285658253805320821032103180825081502150))).map Grid.toRows)
private def box36653_7_gram337_run0 : Option (Grid 11) := box36653_7_gram337_run0Rows.map Grid.ofRows
private theorem box36653_7_gram337_run0_eq : (box36653_7_gram336_left.bind (run row36653Orientation.signs 8 0x853053a8a342428664a8a685a285658253805320821032103180825081502150)) = box36653_7_gram337_run0 := by decide +kernel

private def box36653_7_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram337_run0.bind (run row36653Orientation.signs 8 0x853053a8a342428664a8a685a2856582))).map Grid.toRows)
private def box36653_7_gram337_run8 : Option (Grid 11) := box36653_7_gram337_run8Rows.map Grid.ofRows
private theorem box36653_7_gram337_run8_eq : (box36653_7_gram337_run0.bind (run row36653Orientation.signs 8 0x853053a8a342428664a8a685a2856582)) = box36653_7_gram337_run8 := by decide +kernel

private theorem box36653_7_gram337_run : box36653_7_gram336_left.bind (run row36653Orientation.signs 16 0x853053a8a342428664a8a685a285658253805320821032103180825081502150) = box36653_7_gram337_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x853053a8a342428664a8a685a285658253805320821032103180825081502150 box36653_7_gram337_run0_eq (box36653_7_gram337_run8_eq)

def box36653_7_gram337 : Tree 11 := .close 16 0x853053a8a342428664a8a685a285658253805320821032103180825081502150
private theorem box36653_7_gram337_checked : box36653_7_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram337_run (by decide +kernel)

private def box36653_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram336_right.bind (run row36653Orientation.signs 8 0x853053a8a34242313260428660526431612065a8a28561846483a64360325380438053208210321040513180825081502150))).map Grid.toRows)
private def box36653_7_gram338_run0 : Option (Grid 11) := box36653_7_gram338_run0Rows.map Grid.ofRows
private theorem box36653_7_gram338_run0_eq : (box36653_7_gram336_right.bind (run row36653Orientation.signs 8 0x853053a8a34242313260428660526431612065a8a28561846483a64360325380438053208210321040513180825081502150)) = box36653_7_gram338_run0 := by decide +kernel

private def box36653_7_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram338_run0.bind (run row36653Orientation.signs 8 0x853053a8a34242313260428660526431612065a8a28561846483a643603253804380))).map Grid.toRows)
private def box36653_7_gram338_run8 : Option (Grid 11) := box36653_7_gram338_run8Rows.map Grid.ofRows
private theorem box36653_7_gram338_run8_eq : (box36653_7_gram338_run0.bind (run row36653Orientation.signs 8 0x853053a8a34242313260428660526431612065a8a28561846483a643603253804380)) = box36653_7_gram338_run8 := by decide +kernel

private def box36653_7_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram338_run8.bind (run row36653Orientation.signs 8 0x853053a8a342423132604286605264316120))).map Grid.toRows)
private def box36653_7_gram338_run16 : Option (Grid 11) := box36653_7_gram338_run16Rows.map Grid.ofRows
private theorem box36653_7_gram338_run16_eq : (box36653_7_gram338_run8.bind (run row36653Orientation.signs 8 0x853053a8a342423132604286605264316120)) = box36653_7_gram338_run16 := by decide +kernel

private def box36653_7_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram338_run16.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_7_gram338_run24 : Option (Grid 11) := box36653_7_gram338_run24Rows.map Grid.ofRows
private theorem box36653_7_gram338_run24_eq : (box36653_7_gram338_run16.bind (run row36653Orientation.signs 1 0x8530)) = box36653_7_gram338_run24 := by decide +kernel

private theorem box36653_7_gram338_run : box36653_7_gram336_right.bind (run row36653Orientation.signs 25 0x853053a8a34242313260428660526431612065a8a28561846483a64360325380438053208210321040513180825081502150) = box36653_7_gram338_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x853053a8a34242313260428660526431612065a8a28561846483a64360325380438053208210321040513180825081502150 box36653_7_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x853053a8a34242313260428660526431612065a8a28561846483a643603253804380 box36653_7_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x853053a8a342423132604286605264316120 box36653_7_gram338_run16_eq (box36653_7_gram338_run24_eq)))

def box36653_7_gram338 : Tree 11 := .close 25 0x853053a8a34242313260428660526431612065a8a28561846483a64360325380438053208210321040513180825081502150
private theorem box36653_7_gram338_checked : box36653_7_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram338_run (by decide +kernel)

def box36653_7_gram336 : Tree 11 := .split 1 0x4251 0 5 (134299832650932) box36653_7_gram337 box36653_7_gram338
private theorem box36653_7_gram336_checked : box36653_7_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram332_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram336_run box36653_7_gram336_left_eq box36653_7_gram336_right_eq box36653_7_gram337_checked box36653_7_gram338_checked

def box36653_7_gram332 : Tree 11 := .split 1 0x4380 5 8 (-121628468289458) box36653_7_gram333 box36653_7_gram336
private theorem box36653_7_gram332_checked : box36653_7_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram332_run box36653_7_gram332_left_eq box36653_7_gram332_right_eq box36653_7_gram333_checked box36653_7_gram336_checked

private def box36653_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram331_right.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063605265a8a64343805310408331808150))).map Grid.toRows)
private def box36653_7_gram339_run0 : Option (Grid 11) := box36653_7_gram339_run0Rows.map Grid.ofRows
private theorem box36653_7_gram339_run0_eq : (box36653_7_gram331_right.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063605265a8a64343805310408331808150)) = box36653_7_gram339_run0 := by decide +kernel

private def box36653_7_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram339_run0.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063))).map Grid.toRows)
private def box36653_7_gram339_run8 : Option (Grid 11) := box36653_7_gram339_run8Rows.map Grid.ofRows
private theorem box36653_7_gram339_run8_eq : (box36653_7_gram339_run0.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063)) = box36653_7_gram339_run8 := by decide +kernel

private def box36653_7_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram339_run8.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a354605254315410))).map Grid.toRows)
private def box36653_7_gram339_run16 : Option (Grid 11) := box36653_7_gram339_run16Rows.map Grid.ofRows
private theorem box36653_7_gram339_run16_eq : (box36653_7_gram339_run8.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a354605254315410)) = box36653_7_gram339_run16 := by decide +kernel

private def box36653_7_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram339_run16.bind (run row36653Orientation.signs 2 0x40866052))).map Grid.toRows)
private def box36653_7_gram339_run24 : Option (Grid 11) := box36653_7_gram339_run24Rows.map Grid.ofRows
private theorem box36653_7_gram339_run24_eq : (box36653_7_gram339_run16.bind (run row36653Orientation.signs 2 0x40866052)) = box36653_7_gram339_run24 := by decide +kernel

private theorem box36653_7_gram339_run : box36653_7_gram331_right.bind (run row36653Orientation.signs 26 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063605265a8a64343805310408331808150) = box36653_7_gram339_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063605265a8a64343805310408331808150 box36653_7_gram339_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063 box36653_7_gram339_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4086605265306430652053a8a354605254315410 box36653_7_gram339_run16_eq (box36653_7_gram339_run24_eq)))

def box36653_7_gram339 : Tree 11 := .close 26 0x4086605265306430652053a8a35460525431541065a853a8a3844063a643438053604063605265a8a64343805310408331808150
private theorem box36653_7_gram339_checked : box36653_7_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram331_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram339_run (by decide +kernel)

def box36653_7_gram331 : Tree 11 := .split 2 0x40512150 0 8 (121628468289456) box36653_7_gram332 box36653_7_gram339
private theorem box36653_7_gram331_checked : box36653_7_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram331_run box36653_7_gram331_left_eq box36653_7_gram331_right_eq box36653_7_gram332_checked box36653_7_gram339_checked

def box36653_7_gram315 : Tree 11 := .split 0 0x0 0 5 (121628468289456) box36653_7_gram316 box36653_7_gram331
private theorem box36653_7_gram315_checked : box36653_7_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram307_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram315_run box36653_7_gram315_left_eq box36653_7_gram315_right_eq box36653_7_gram316_checked box36653_7_gram331_checked

def box36653_7_gram307 : Tree 11 := .split 0 0x0 5 8 (-146971197012410) box36653_7_gram308 box36653_7_gram315
private theorem box36653_7_gram307_checked : box36653_7_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram307_run box36653_7_gram307_left_eq box36653_7_gram307_right_eq box36653_7_gram308_checked box36653_7_gram315_checked

private def box36653_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram306_right.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_7_gram340_run0 : Option (Grid 11) := box36653_7_gram340_run0Rows.map Grid.ofRows
private theorem box36653_7_gram340_run0_eq : (box36653_7_gram306_right.bind (run row36653Orientation.signs 1 0x8130)) = box36653_7_gram340_run0 := by decide +kernel

private theorem box36653_7_gram340_run : box36653_7_gram306_right.bind (run row36653Orientation.signs 1 0x8130) = box36653_7_gram340_run0 :=
  box36653_7_gram340_run0_eq

private def box36653_7_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram340_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram340_left : Option (Grid 11) := box36653_7_gram340_leftRows.map Grid.ofRows
private theorem box36653_7_gram340_left_eq : splitChild? row36653Orientation.signs box36653_7_gram340_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram340_left := by decide +kernel

private def box36653_7_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram340_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram340_right : Option (Grid 11) := box36653_7_gram340_rightRows.map Grid.ofRows
private theorem box36653_7_gram340_right_eq : splitChild? row36653Orientation.signs box36653_7_gram340_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram340_right := by decide +kernel

private def box36653_7_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram340_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a3846184438053606520612054108210421064a882a581a5a6854085536260526580))).map Grid.toRows)
private def box36653_7_gram341_run0 : Option (Grid 11) := box36653_7_gram341_run0Rows.map Grid.ofRows
private theorem box36653_7_gram341_run0_eq : (box36653_7_gram340_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a3846184438053606520612054108210421064a882a581a5a6854085536260526580)) = box36653_7_gram341_run0 := by decide +kernel

private def box36653_7_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a38461844380536065206120541082104210))).map Grid.toRows)
private def box36653_7_gram341_run8 : Option (Grid 11) := box36653_7_gram341_run8Rows.map Grid.ofRows
private theorem box36653_7_gram341_run8_eq : (box36653_7_gram341_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a38461844380536065206120541082104210)) = box36653_7_gram341_run8 := by decide +kernel

private def box36653_7_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a384))).map Grid.toRows)
private def box36653_7_gram341_run16 : Option (Grid 11) := box36653_7_gram341_run16Rows.map Grid.ofRows
private theorem box36653_7_gram341_run16_eq : (box36653_7_gram341_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a384)) = box36653_7_gram341_run16 := by decide +kernel

private def box36653_7_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184))).map Grid.toRows)
private def box36653_7_gram341_run24 : Option (Grid 11) := box36653_7_gram341_run24Rows.map Grid.ofRows
private theorem box36653_7_gram341_run24_eq : (box36653_7_gram341_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184)) = box36653_7_gram341_run24 := by decide +kernel

private def box36653_7_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052))).map Grid.toRows)
private def box36653_7_gram341_run32 : Option (Grid 11) := box36653_7_gram341_run32Rows.map Grid.ofRows
private theorem box36653_7_gram341_run32_eq : (box36653_7_gram341_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052)) = box36653_7_gram341_run32 := by decide +kernel

private def box36653_7_gram341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230))).map Grid.toRows)
private def box36653_7_gram341_run40 : Option (Grid 11) := box36653_7_gram341_run40Rows.map Grid.ofRows
private theorem box36653_7_gram341_run40_eq : (box36653_7_gram341_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230)) = box36653_7_gram341_run40 := by decide +kernel

private def box36653_7_gram341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184))).map Grid.toRows)
private def box36653_7_gram341_run48 : Option (Grid 11) := box36653_7_gram341_run48Rows.map Grid.ofRows
private theorem box36653_7_gram341_run48_eq : (box36653_7_gram341_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184)) = box36653_7_gram341_run48 := by decide +kernel

private def box36653_7_gram341_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram341_run48.bind (run row36653Orientation.signs 7 0x813081a531a553a4a154a1838153))).map Grid.toRows)
private def box36653_7_gram341_run56 : Option (Grid 11) := box36653_7_gram341_run56Rows.map Grid.ofRows
private theorem box36653_7_gram341_run56_eq : (box36653_7_gram341_run48.bind (run row36653Orientation.signs 7 0x813081a531a553a4a154a1838153)) = box36653_7_gram341_run56 := by decide +kernel

private theorem box36653_7_gram341_run : box36653_7_gram340_left.bind (run row36653Orientation.signs 63 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a3846184438053606520612054108210421064a882a581a5a6854085536260526580) = box36653_7_gram341_run56 :=
  run_from_eq row36653Orientation.signs 8 55 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a3846184438053606520612054108210421064a882a581a5a6854085536260526580 box36653_7_gram341_run0_eq (run_from_eq row36653Orientation.signs 8 47 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a38461844380536065206120541082104210 box36653_7_gram341_run8_eq (run_from_eq row36653Orientation.signs 8 39 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a384 box36653_7_gram341_run16_eq (run_from_eq row36653Orientation.signs 8 31 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184 box36653_7_gram341_run24_eq (run_from_eq row36653Orientation.signs 8 23 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052 box36653_7_gram341_run32_eq (run_from_eq row36653Orientation.signs 8 15 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230 box36653_7_gram341_run40_eq (run_from_eq row36653Orientation.signs 8 7 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184 box36653_7_gram341_run48_eq (box36653_7_gram341_run56_eq)))))))

def box36653_7_gram341 : Tree 11 := .close 63 0x813081a531a553a4a154a1838153a35154313160532032a8438553a46184a254a154a18381535431326031608230532032a843856184a354a25481536052543131606520532053a832a842866184a3546052a342641053a84286a285a3846184438053606520612054108210421064a882a581a5a6854085536260526580
private theorem box36653_7_gram341_checked : box36653_7_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram340_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram341_run (by decide +kernel)

private theorem box36653_7_gram342_run : box36653_7_gram340_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram340_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram340_right

private def box36653_7_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram340_right 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram342_left : Option (Grid 11) := box36653_7_gram342_leftRows.map Grid.ofRows
private theorem box36653_7_gram342_left_eq : splitChild? row36653Orientation.signs box36653_7_gram340_right 0 0 0 8 (172313925735362) false = box36653_7_gram342_left := by decide +kernel

private def box36653_7_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram340_right 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram342_right : Option (Grid 11) := box36653_7_gram342_rightRows.map Grid.ofRows
private theorem box36653_7_gram342_right_eq : splitChild? row36653Orientation.signs box36653_7_gram340_right 0 0 0 8 (172313925735362) true = box36653_7_gram342_right := by decide +kernel

private def box36653_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram342_left.bind (run row36653Orientation.signs 5 0x53a8a384438040833180))).map Grid.toRows)
private def box36653_7_gram343_run0 : Option (Grid 11) := box36653_7_gram343_run0Rows.map Grid.ofRows
private theorem box36653_7_gram343_run0_eq : (box36653_7_gram342_left.bind (run row36653Orientation.signs 5 0x53a8a384438040833180)) = box36653_7_gram343_run0 := by decide +kernel

private theorem box36653_7_gram343_run : box36653_7_gram342_left.bind (run row36653Orientation.signs 5 0x53a8a384438040833180) = box36653_7_gram343_run0 :=
  box36653_7_gram343_run0_eq

private def box36653_7_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram343_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram343_left : Option (Grid 11) := box36653_7_gram343_leftRows.map Grid.ofRows
private theorem box36653_7_gram343_left_eq : splitChild? row36653Orientation.signs box36653_7_gram343_run0 0 0 0 5 (121628468289456) false = box36653_7_gram343_left := by decide +kernel

private def box36653_7_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram343_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram343_right : Option (Grid 11) := box36653_7_gram343_rightRows.map Grid.ofRows
private theorem box36653_7_gram343_right_eq : splitChild? row36653Orientation.signs box36653_7_gram343_run0 0 0 0 5 (121628468289456) true = box36653_7_gram343_right := by decide +kernel

private def box36653_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram343_left.bind (run row36653Orientation.signs 8 0x53a8a3425360326060524286a2856582821042108150215054105310))).map Grid.toRows)
private def box36653_7_gram344_run0 : Option (Grid 11) := box36653_7_gram344_run0Rows.map Grid.ofRows
private theorem box36653_7_gram344_run0_eq : (box36653_7_gram343_left.bind (run row36653Orientation.signs 8 0x53a8a3425360326060524286a2856582821042108150215054105310)) = box36653_7_gram344_run0 := by decide +kernel

private def box36653_7_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram344_run0.bind (run row36653Orientation.signs 6 0x53a8a3425360326060524286))).map Grid.toRows)
private def box36653_7_gram344_run8 : Option (Grid 11) := box36653_7_gram344_run8Rows.map Grid.ofRows
private theorem box36653_7_gram344_run8_eq : (box36653_7_gram344_run0.bind (run row36653Orientation.signs 6 0x53a8a3425360326060524286)) = box36653_7_gram344_run8 := by decide +kernel

private theorem box36653_7_gram344_run : box36653_7_gram343_left.bind (run row36653Orientation.signs 14 0x53a8a3425360326060524286a2856582821042108150215054105310) = box36653_7_gram344_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a3425360326060524286a2856582821042108150215054105310 box36653_7_gram344_run0_eq (box36653_7_gram344_run8_eq)

private def box36653_7_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram344_run8 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram344_left : Option (Grid 11) := box36653_7_gram344_leftRows.map Grid.ofRows
private theorem box36653_7_gram344_left_eq : splitChild? row36653Orientation.signs box36653_7_gram344_run8 0 0 5 8 (-121628468289458) false = box36653_7_gram344_left := by decide +kernel

private def box36653_7_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram344_run8 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram344_right : Option (Grid 11) := box36653_7_gram344_rightRows.map Grid.ofRows
private theorem box36653_7_gram344_right_eq : splitChild? row36653Orientation.signs box36653_7_gram344_run8 0 0 5 8 (-121628468289458) true = box36653_7_gram344_right := by decide +kernel

private def box36653_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram344_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_7_gram345_run0 : Option (Grid 11) := box36653_7_gram345_run0Rows.map Grid.ofRows
private theorem box36653_7_gram345_run0_eq : (box36653_7_gram344_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_7_gram345_run0 := by decide +kernel

private theorem box36653_7_gram345_run : box36653_7_gram344_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_7_gram345_run0 :=
  box36653_7_gram345_run0_eq

def box36653_7_gram345 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_7_gram345_checked : box36653_7_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram344_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram345_run (by decide +kernel)

private def box36653_7_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram344_right.bind (run row36653Orientation.signs 8 0x532053a8a354325154313150312053a83285))).map Grid.toRows)
private def box36653_7_gram346_run0 : Option (Grid 11) := box36653_7_gram346_run0Rows.map Grid.ofRows
private theorem box36653_7_gram346_run0_eq : (box36653_7_gram344_right.bind (run row36653Orientation.signs 8 0x532053a8a354325154313150312053a83285)) = box36653_7_gram346_run0 := by decide +kernel

private def box36653_7_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram346_run0.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_7_gram346_run8 : Option (Grid 11) := box36653_7_gram346_run8Rows.map Grid.ofRows
private theorem box36653_7_gram346_run8_eq : (box36653_7_gram346_run0.bind (run row36653Orientation.signs 1 0x5320)) = box36653_7_gram346_run8 := by decide +kernel

private theorem box36653_7_gram346_run : box36653_7_gram344_right.bind (run row36653Orientation.signs 9 0x532053a8a354325154313150312053a83285) = box36653_7_gram346_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x532053a8a354325154313150312053a83285 box36653_7_gram346_run0_eq (box36653_7_gram346_run8_eq)

def box36653_7_gram346 : Tree 11 := .close 9 0x532053a8a354325154313150312053a83285
private theorem box36653_7_gram346_checked : box36653_7_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram344_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram346_run (by decide +kernel)

def box36653_7_gram344 : Tree 11 := .split 14 0x53a8a3425360326060524286a2856582821042108150215054105310 5 8 (-121628468289458) box36653_7_gram345 box36653_7_gram346
private theorem box36653_7_gram344_checked : box36653_7_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram343_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram344_run box36653_7_gram344_left_eq box36653_7_gram344_right_eq box36653_7_gram345_checked box36653_7_gram346_checked

private def box36653_7_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram343_right.bind (run row36653Orientation.signs 8 0x61406120641040864063645361532153605243803150653053a8a354536032606520532054104063605240516580))).map Grid.toRows)
private def box36653_7_gram347_run0 : Option (Grid 11) := box36653_7_gram347_run0Rows.map Grid.ofRows
private theorem box36653_7_gram347_run0_eq : (box36653_7_gram343_right.bind (run row36653Orientation.signs 8 0x61406120641040864063645361532153605243803150653053a8a354536032606520532054104063605240516580)) = box36653_7_gram347_run0 := by decide +kernel

private def box36653_7_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram347_run0.bind (run row36653Orientation.signs 8 0x61406120641040864063645361532153605243803150653053a8a3545360))).map Grid.toRows)
private def box36653_7_gram347_run8 : Option (Grid 11) := box36653_7_gram347_run8Rows.map Grid.ofRows
private theorem box36653_7_gram347_run8_eq : (box36653_7_gram347_run0.bind (run row36653Orientation.signs 8 0x61406120641040864063645361532153605243803150653053a8a3545360)) = box36653_7_gram347_run8 := by decide +kernel

private def box36653_7_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram347_run8.bind (run row36653Orientation.signs 7 0x6140612064104086406364536153))).map Grid.toRows)
private def box36653_7_gram347_run16 : Option (Grid 11) := box36653_7_gram347_run16Rows.map Grid.ofRows
private theorem box36653_7_gram347_run16_eq : (box36653_7_gram347_run8.bind (run row36653Orientation.signs 7 0x6140612064104086406364536153)) = box36653_7_gram347_run16 := by decide +kernel

private theorem box36653_7_gram347_run : box36653_7_gram343_right.bind (run row36653Orientation.signs 23 0x61406120641040864063645361532153605243803150653053a8a354536032606520532054104063605240516580) = box36653_7_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x61406120641040864063645361532153605243803150653053a8a354536032606520532054104063605240516580 box36653_7_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x61406120641040864063645361532153605243803150653053a8a3545360 box36653_7_gram347_run8_eq (box36653_7_gram347_run16_eq))

def box36653_7_gram347 : Tree 11 := .close 23 0x61406120641040864063645361532153605243803150653053a8a354536032606520532054104063605240516580
private theorem box36653_7_gram347_checked : box36653_7_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram347_run (by decide +kernel)

def box36653_7_gram343 : Tree 11 := .split 5 0x53a8a384438040833180 0 5 (121628468289456) box36653_7_gram344 box36653_7_gram347
private theorem box36653_7_gram343_checked : box36653_7_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram343_run box36653_7_gram343_left_eq box36653_7_gram343_right_eq box36653_7_gram344_checked box36653_7_gram347_checked

private def box36653_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram342_right.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286a2854083605265803180815081308210))).map Grid.toRows)
private def box36653_7_gram348_run0 : Option (Grid 11) := box36653_7_gram348_run0Rows.map Grid.ofRows
private theorem box36653_7_gram348_run0_eq : (box36653_7_gram342_right.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286a2854083605265803180815081308210)) = box36653_7_gram348_run0 := by decide +kernel

private def box36653_7_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram348_run0.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286))).map Grid.toRows)
private def box36653_7_gram348_run8 : Option (Grid 11) := box36653_7_gram348_run8Rows.map Grid.ofRows
private theorem box36653_7_gram348_run8_eq : (box36653_7_gram348_run0.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286)) = box36653_7_gram348_run8 := by decide +kernel

private def box36653_7_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram348_run8.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a342))).map Grid.toRows)
private def box36653_7_gram348_run16 : Option (Grid 11) := box36653_7_gram348_run16Rows.map Grid.ofRows
private theorem box36653_7_gram348_run16_eq : (box36653_7_gram348_run8.bind (run row36653Orientation.signs 8 0x205350323250532053a832a8a285a3545431438053a84083a342)) = box36653_7_gram348_run16 := by decide +kernel

private def box36653_7_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram348_run16.bind (run row36653Orientation.signs 5 0x205350323250532053a8))).map Grid.toRows)
private def box36653_7_gram348_run24 : Option (Grid 11) := box36653_7_gram348_run24Rows.map Grid.ofRows
private theorem box36653_7_gram348_run24_eq : (box36653_7_gram348_run16.bind (run row36653Orientation.signs 5 0x205350323250532053a8)) = box36653_7_gram348_run24 := by decide +kernel

private theorem box36653_7_gram348_run : box36653_7_gram342_right.bind (run row36653Orientation.signs 29 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286a2854083605265803180815081308210) = box36653_7_gram348_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286a2854083605265803180815081308210 box36653_7_gram348_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286 box36653_7_gram348_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x205350323250532053a832a8a285a3545431438053a84083a342 box36653_7_gram348_run16_eq (box36653_7_gram348_run24_eq)))

def box36653_7_gram348 : Tree 11 := .close 29 0x205350323250532053a832a8a285a3545431438053a84083a34243805360326054105310821042104286a2854083605265803180815081308210
private theorem box36653_7_gram348_checked : box36653_7_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram342_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram348_run (by decide +kernel)

def box36653_7_gram342 : Tree 11 := .split 0 0x0 0 8 (172313925735362) box36653_7_gram343 box36653_7_gram348
private theorem box36653_7_gram342_checked : box36653_7_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram342_run box36653_7_gram342_left_eq box36653_7_gram342_right_eq box36653_7_gram343_checked box36653_7_gram348_checked

def box36653_7_gram340 : Tree 11 := .split 1 0x8130 5 8 (-146971197012410) box36653_7_gram341 box36653_7_gram342
private theorem box36653_7_gram340_checked : box36653_7_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram340_run box36653_7_gram340_left_eq box36653_7_gram340_right_eq box36653_7_gram341_checked box36653_7_gram342_checked

def box36653_7_gram306 : Tree 11 := .split 1 0x2150 0 8 (146971197012409) box36653_7_gram307 box36653_7_gram340
private theorem box36653_7_gram306_checked : box36653_7_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram305_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram306_run box36653_7_gram306_left_eq box36653_7_gram306_right_eq box36653_7_gram307_checked box36653_7_gram340_checked

private def box36653_7_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram305_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_7_gram349_run0 : Option (Grid 11) := box36653_7_gram349_run0Rows.map Grid.ofRows
private theorem box36653_7_gram349_run0_eq : (box36653_7_gram305_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_7_gram349_run0 := by decide +kernel

private theorem box36653_7_gram349_run : box36653_7_gram305_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_7_gram349_run0 :=
  box36653_7_gram349_run0_eq

private def box36653_7_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram349_run0 0 0 0 8 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram349_left : Option (Grid 11) := box36653_7_gram349_leftRows.map Grid.ofRows
private theorem box36653_7_gram349_left_eq : splitChild? row36653Orientation.signs box36653_7_gram349_run0 0 0 0 8 (146971197012409) false = box36653_7_gram349_left := by decide +kernel

private def box36653_7_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram349_run0 0 0 0 8 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram349_right : Option (Grid 11) := box36653_7_gram349_rightRows.map Grid.ofRows
private theorem box36653_7_gram349_right_eq : splitChild? row36653Orientation.signs box36653_7_gram349_run0 0 0 0 8 (146971197012409) true = box36653_7_gram349_right := by decide +kernel

private def box36653_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram349_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_7_gram350_run0 : Option (Grid 11) := box36653_7_gram350_run0Rows.map Grid.ofRows
private theorem box36653_7_gram350_run0_eq : (box36653_7_gram349_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_7_gram350_run0 := by decide +kernel

private theorem box36653_7_gram350_run : box36653_7_gram349_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_7_gram350_run0 :=
  box36653_7_gram350_run0_eq

private def box36653_7_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram350_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram350_left : Option (Grid 11) := box36653_7_gram350_leftRows.map Grid.ofRows
private theorem box36653_7_gram350_left_eq : splitChild? row36653Orientation.signs box36653_7_gram350_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram350_left := by decide +kernel

private def box36653_7_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram350_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram350_right : Option (Grid 11) := box36653_7_gram350_rightRows.map Grid.ofRows
private theorem box36653_7_gram350_right_eq : splitChild? row36653Orientation.signs box36653_7_gram350_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram350_right := by decide +kernel

private def box36653_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram350_left.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430652054104085a0846052405165805480))).map Grid.toRows)
private def box36653_7_gram351_run0 : Option (Grid 11) := box36653_7_gram351_run0Rows.map Grid.ofRows
private theorem box36653_7_gram351_run0_eq : (box36653_7_gram350_left.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430652054104085a0846052405165805480)) = box36653_7_gram351_run0 := by decide +kernel

private def box36653_7_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram351_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430))).map Grid.toRows)
private def box36653_7_gram351_run8 : Option (Grid 11) := box36653_7_gram351_run8Rows.map Grid.ofRows
private theorem box36653_7_gram351_run8_eq : (box36653_7_gram351_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430)) = box36653_7_gram351_run8 := by decide +kernel

private def box36653_7_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram351_run8.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086))).map Grid.toRows)
private def box36653_7_gram351_run16 : Option (Grid 11) := box36653_7_gram351_run16Rows.map Grid.ofRows
private theorem box36653_7_gram351_run16_eq : (box36653_7_gram351_run8.bind (run row36653Orientation.signs 8 0xa064a054a08360525041a36065a84086)) = box36653_7_gram351_run16 := by decide +kernel

private theorem box36653_7_gram351_run : box36653_7_gram350_left.bind (run row36653Orientation.signs 24 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430652054104085a0846052405165805480) = box36653_7_gram351_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430652054104085a0846052405165805480 box36653_7_gram351_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430 box36653_7_gram351_run8_eq (box36653_7_gram351_run16_eq))

def box36653_7_gram351 : Tree 11 := .close 24 0xa064a054a08360525041a36065a84086a685a054a64360524051504143806430652054104085a0846052405165805480
private theorem box36653_7_gram351_checked : box36653_7_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram350_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram351_run (by decide +kernel)

private theorem box36653_7_gram352_run : box36653_7_gram350_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram350_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram350_right

private def box36653_7_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram350_right 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram352_left : Option (Grid 11) := box36653_7_gram352_leftRows.map Grid.ofRows
private theorem box36653_7_gram352_left_eq : splitChild? row36653Orientation.signs box36653_7_gram350_right 0 0 0 5 (172313925735362) false = box36653_7_gram352_left := by decide +kernel

private def box36653_7_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram350_right 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram352_right : Option (Grid 11) := box36653_7_gram352_rightRows.map Grid.ofRows
private theorem box36653_7_gram352_right_eq : splitChild? row36653Orientation.signs box36653_7_gram350_right 0 0 0 5 (172313925735362) true = box36653_7_gram352_right := by decide +kernel

private def box36653_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram352_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram353_run0 : Option (Grid 11) := box36653_7_gram353_run0Rows.map Grid.ofRows
private theorem box36653_7_gram353_run0_eq : (box36653_7_gram352_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram353_run0 := by decide +kernel

private theorem box36653_7_gram353_run : box36653_7_gram352_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram353_run0 :=
  box36653_7_gram353_run0_eq

private def box36653_7_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram353_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram353_left : Option (Grid 11) := box36653_7_gram353_leftRows.map Grid.ofRows
private theorem box36653_7_gram353_left_eq : splitChild? row36653Orientation.signs box36653_7_gram353_run0 0 0 0 8 (121628468289456) false = box36653_7_gram353_left := by decide +kernel

private def box36653_7_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram353_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram353_right : Option (Grid 11) := box36653_7_gram353_rightRows.map Grid.ofRows
private theorem box36653_7_gram353_right_eq : splitChild? row36653Orientation.signs box36653_7_gram353_run0 0 0 0 8 (121628468289456) true = box36653_7_gram353_right := by decide +kernel

private def box36653_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram353_left.bind (run row36653Orientation.signs 8 0xa384a083605243803260652065a8a384a6436052405154804380532065a8a6434051548043804051548040515480))).map Grid.toRows)
private def box36653_7_gram354_run0 : Option (Grid 11) := box36653_7_gram354_run0Rows.map Grid.ofRows
private theorem box36653_7_gram354_run0_eq : (box36653_7_gram353_left.bind (run row36653Orientation.signs 8 0xa384a083605243803260652065a8a384a6436052405154804380532065a8a6434051548043804051548040515480)) = box36653_7_gram354_run0 := by decide +kernel

private def box36653_7_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram354_run0.bind (run row36653Orientation.signs 8 0xa384a083605243803260652065a8a384a6436052405154804380532065a8))).map Grid.toRows)
private def box36653_7_gram354_run8 : Option (Grid 11) := box36653_7_gram354_run8Rows.map Grid.ofRows
private theorem box36653_7_gram354_run8_eq : (box36653_7_gram354_run0.bind (run row36653Orientation.signs 8 0xa384a083605243803260652065a8a384a6436052405154804380532065a8)) = box36653_7_gram354_run8 := by decide +kernel

private def box36653_7_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram354_run8.bind (run row36653Orientation.signs 7 0xa384a083605243803260652065a8))).map Grid.toRows)
private def box36653_7_gram354_run16 : Option (Grid 11) := box36653_7_gram354_run16Rows.map Grid.ofRows
private theorem box36653_7_gram354_run16_eq : (box36653_7_gram354_run8.bind (run row36653Orientation.signs 7 0xa384a083605243803260652065a8)) = box36653_7_gram354_run16 := by decide +kernel

private theorem box36653_7_gram354_run : box36653_7_gram353_left.bind (run row36653Orientation.signs 23 0xa384a083605243803260652065a8a384a6436052405154804380532065a8a6434051548043804051548040515480) = box36653_7_gram354_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa384a083605243803260652065a8a384a6436052405154804380532065a8a6434051548043804051548040515480 box36653_7_gram354_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa384a083605243803260652065a8a384a6436052405154804380532065a8 box36653_7_gram354_run8_eq (box36653_7_gram354_run16_eq))

private def box36653_7_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram354_run16 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram354_left : Option (Grid 11) := box36653_7_gram354_leftRows.map Grid.ofRows
private theorem box36653_7_gram354_left_eq : splitChild? row36653Orientation.signs box36653_7_gram354_run16 0 0 5 8 (-121628468289458) false = box36653_7_gram354_left := by decide +kernel

private def box36653_7_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram354_run16 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram354_right : Option (Grid 11) := box36653_7_gram354_rightRows.map Grid.ofRows
private theorem box36653_7_gram354_right_eq : splitChild? row36653Orientation.signs box36653_7_gram354_run16 0 0 5 8 (-121628468289458) true = box36653_7_gram354_right := by decide +kernel

private def box36653_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram354_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a68560526430652065a840856052405165805480))).map Grid.toRows)
private def box36653_7_gram355_run0 : Option (Grid 11) := box36653_7_gram355_run0Rows.map Grid.ofRows
private theorem box36653_7_gram355_run0_eq : (box36653_7_gram354_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a68560526430652065a840856052405165805480)) = box36653_7_gram355_run0 := by decide +kernel

private def box36653_7_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram355_run0.bind (run row36653Orientation.signs 6 0x8460643043a64086a6856052))).map Grid.toRows)
private def box36653_7_gram355_run8 : Option (Grid 11) := box36653_7_gram355_run8Rows.map Grid.ofRows
private theorem box36653_7_gram355_run8_eq : (box36653_7_gram355_run0.bind (run row36653Orientation.signs 6 0x8460643043a64086a6856052)) = box36653_7_gram355_run8 := by decide +kernel

private theorem box36653_7_gram355_run : box36653_7_gram354_left.bind (run row36653Orientation.signs 14 0x8460643043a64086a68560526430652065a840856052405165805480) = box36653_7_gram355_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8460643043a64086a68560526430652065a840856052405165805480 box36653_7_gram355_run0_eq (box36653_7_gram355_run8_eq)

def box36653_7_gram355 : Tree 11 := .close 14 0x8460643043a64086a68560526430652065a840856052405165805480
private theorem box36653_7_gram355_checked : box36653_7_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram354_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram355_run (by decide +kernel)

private def box36653_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram354_right.bind (run row36653Orientation.signs 8 0x64a0a05253a8a685a2856052825065206120))).map Grid.toRows)
private def box36653_7_gram356_run0 : Option (Grid 11) := box36653_7_gram356_run0Rows.map Grid.ofRows
private theorem box36653_7_gram356_run0_eq : (box36653_7_gram354_right.bind (run row36653Orientation.signs 8 0x64a0a05253a8a685a2856052825065206120)) = box36653_7_gram356_run0 := by decide +kernel

private def box36653_7_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram356_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_7_gram356_run8 : Option (Grid 11) := box36653_7_gram356_run8Rows.map Grid.ofRows
private theorem box36653_7_gram356_run8_eq : (box36653_7_gram356_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_7_gram356_run8 := by decide +kernel

private theorem box36653_7_gram356_run : box36653_7_gram354_right.bind (run row36653Orientation.signs 9 0x64a0a05253a8a685a2856052825065206120) = box36653_7_gram356_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a05253a8a685a2856052825065206120 box36653_7_gram356_run0_eq (box36653_7_gram356_run8_eq)

private def box36653_7_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram356_run8 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram356_left : Option (Grid 11) := box36653_7_gram356_leftRows.map Grid.ofRows
private theorem box36653_7_gram356_left_eq : splitChild? row36653Orientation.signs box36653_7_gram356_run8 0 0 0 5 (159642561373885) false = box36653_7_gram356_left := by decide +kernel

private def box36653_7_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram356_run8 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram356_right : Option (Grid 11) := box36653_7_gram356_rightRows.map Grid.ofRows
private theorem box36653_7_gram356_right_eq : splitChild? row36653Orientation.signs box36653_7_gram356_run8 0 0 0 5 (159642561373885) true = box36653_7_gram356_right := by decide +kernel

private def box36653_7_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram356_left.bind (run row36653Orientation.signs 8 0x40864063605264313160652065106184605281506520))).map Grid.toRows)
private def box36653_7_gram357_run0 : Option (Grid 11) := box36653_7_gram357_run0Rows.map Grid.ofRows
private theorem box36653_7_gram357_run0_eq : (box36653_7_gram356_left.bind (run row36653Orientation.signs 8 0x40864063605264313160652065106184605281506520)) = box36653_7_gram357_run0 := by decide +kernel

private def box36653_7_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram357_run0.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_7_gram357_run8 : Option (Grid 11) := box36653_7_gram357_run8Rows.map Grid.ofRows
private theorem box36653_7_gram357_run8_eq : (box36653_7_gram357_run0.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_7_gram357_run8 := by decide +kernel

private theorem box36653_7_gram357_run : box36653_7_gram356_left.bind (run row36653Orientation.signs 11 0x40864063605264313160652065106184605281506520) = box36653_7_gram357_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40864063605264313160652065106184605281506520 box36653_7_gram357_run0_eq (box36653_7_gram357_run8_eq)

def box36653_7_gram357 : Tree 11 := .close 11 0x40864063605264313160652065106184605281506520
private theorem box36653_7_gram357_checked : box36653_7_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram356_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram357_run (by decide +kernel)

private def box36653_7_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram356_right.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a35440635431438065205320312032104085605240515431548031805360815021506520))).map Grid.toRows)
private def box36653_7_gram358_run0 : Option (Grid 11) := box36653_7_gram358_run0Rows.map Grid.ofRows
private theorem box36653_7_gram358_run0_eq : (box36653_7_gram356_right.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a35440635431438065205320312032104085605240515431548031805360815021506520)) = box36653_7_gram358_run0 := by decide +kernel

private def box36653_7_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram358_run0.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a354406354314380652053203120321040856052))).map Grid.toRows)
private def box36653_7_gram358_run8 : Option (Grid 11) := box36653_7_gram358_run8Rows.map Grid.ofRows
private theorem box36653_7_gram358_run8_eq : (box36653_7_gram358_run0.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a354406354314380652053203120321040856052)) = box36653_7_gram358_run8 := by decide +kernel

private def box36653_7_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram358_run8.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a3544063))).map Grid.toRows)
private def box36653_7_gram358_run16 : Option (Grid 11) := box36653_7_gram358_run16Rows.map Grid.ofRows
private theorem box36653_7_gram358_run16_eq : (box36653_7_gram358_run8.bind (run row36653Orientation.signs 8 0x6530652053a860a4a354a054a083654340515431438053a8a685a3544063)) = box36653_7_gram358_run16 := by decide +kernel

private def box36653_7_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram358_run16.bind (run row36653Orientation.signs 7 0x6530652053a860a4a354a054a083))).map Grid.toRows)
private def box36653_7_gram358_run24 : Option (Grid 11) := box36653_7_gram358_run24Rows.map Grid.ofRows
private theorem box36653_7_gram358_run24_eq : (box36653_7_gram358_run16.bind (run row36653Orientation.signs 7 0x6530652053a860a4a354a054a083)) = box36653_7_gram358_run24 := by decide +kernel

private theorem box36653_7_gram358_run : box36653_7_gram356_right.bind (run row36653Orientation.signs 31 0x6530652053a860a4a354a054a083654340515431438053a8a685a35440635431438065205320312032104085605240515431548031805360815021506520) = box36653_7_gram358_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x6530652053a860a4a354a054a083654340515431438053a8a685a35440635431438065205320312032104085605240515431548031805360815021506520 box36653_7_gram358_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x6530652053a860a4a354a054a083654340515431438053a8a685a354406354314380652053203120321040856052 box36653_7_gram358_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x6530652053a860a4a354a054a083654340515431438053a8a685a3544063 box36653_7_gram358_run16_eq (box36653_7_gram358_run24_eq)))

def box36653_7_gram358 : Tree 11 := .close 31 0x6530652053a860a4a354a054a083654340515431438053a8a685a35440635431438065205320312032104085605240515431548031805360815021506520
private theorem box36653_7_gram358_checked : box36653_7_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram356_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram358_run (by decide +kernel)

def box36653_7_gram356 : Tree 11 := .split 9 0x64a0a05253a8a685a2856052825065206120 0 5 (159642561373885) box36653_7_gram357 box36653_7_gram358
private theorem box36653_7_gram356_checked : box36653_7_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram354_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram356_run box36653_7_gram356_left_eq box36653_7_gram356_right_eq box36653_7_gram357_checked box36653_7_gram358_checked

def box36653_7_gram354 : Tree 11 := .split 23 0xa384a083605243803260652065a8a384a6436052405154804380532065a8a6434051548043804051548040515480 5 8 (-121628468289458) box36653_7_gram355 box36653_7_gram356
private theorem box36653_7_gram354_checked : box36653_7_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram353_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram354_run box36653_7_gram354_left_eq box36653_7_gram354_right_eq box36653_7_gram355_checked box36653_7_gram356_checked

private def box36653_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram353_right.bind (run row36653Orientation.signs 8 0x40864063605265a8a643438064306520408560524051658054804380))).map Grid.toRows)
private def box36653_7_gram359_run0 : Option (Grid 11) := box36653_7_gram359_run0Rows.map Grid.ofRows
private theorem box36653_7_gram359_run0_eq : (box36653_7_gram353_right.bind (run row36653Orientation.signs 8 0x40864063605265a8a643438064306520408560524051658054804380)) = box36653_7_gram359_run0 := by decide +kernel

private def box36653_7_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram359_run0.bind (run row36653Orientation.signs 6 0x40864063605265a8a6434380))).map Grid.toRows)
private def box36653_7_gram359_run8 : Option (Grid 11) := box36653_7_gram359_run8Rows.map Grid.ofRows
private theorem box36653_7_gram359_run8_eq : (box36653_7_gram359_run0.bind (run row36653Orientation.signs 6 0x40864063605265a8a6434380)) = box36653_7_gram359_run8 := by decide +kernel

private theorem box36653_7_gram359_run : box36653_7_gram353_right.bind (run row36653Orientation.signs 14 0x40864063605265a8a643438064306520408560524051658054804380) = box36653_7_gram359_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40864063605265a8a643438064306520408560524051658054804380 box36653_7_gram359_run0_eq (box36653_7_gram359_run8_eq)

def box36653_7_gram359 : Tree 11 := .close 14 0x40864063605265a8a643438064306520408560524051658054804380
private theorem box36653_7_gram359_checked : box36653_7_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram353_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram359_run (by decide +kernel)

def box36653_7_gram353 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram354 box36653_7_gram359
private theorem box36653_7_gram353_checked : box36653_7_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram352_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram353_run box36653_7_gram353_left_eq box36653_7_gram353_right_eq box36653_7_gram354_checked box36653_7_gram359_checked

private def box36653_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram352_right.bind (run row36653Orientation.signs 8 0x60524051326065205410408560526580))).map Grid.toRows)
private def box36653_7_gram360_run0 : Option (Grid 11) := box36653_7_gram360_run0Rows.map Grid.ofRows
private theorem box36653_7_gram360_run0_eq : (box36653_7_gram352_right.bind (run row36653Orientation.signs 8 0x60524051326065205410408560526580)) = box36653_7_gram360_run0 := by decide +kernel

private theorem box36653_7_gram360_run : box36653_7_gram352_right.bind (run row36653Orientation.signs 8 0x60524051326065205410408560526580) = box36653_7_gram360_run0 :=
  box36653_7_gram360_run0_eq

private def box36653_7_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram360_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram360_left : Option (Grid 11) := box36653_7_gram360_leftRows.map Grid.ofRows
private theorem box36653_7_gram360_left_eq : splitChild? row36653Orientation.signs box36653_7_gram360_run0 0 0 0 8 (121628468289456) false = box36653_7_gram360_left := by decide +kernel

private def box36653_7_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram360_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram360_right : Option (Grid 11) := box36653_7_gram360_rightRows.map Grid.ofRows
private theorem box36653_7_gram360_right_eq : splitChild? row36653Orientation.signs box36653_7_gram360_run0 0 0 0 8 (121628468289456) true = box36653_7_gram360_right := by decide +kernel

private def box36653_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram360_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648064306520605265a8a64354804380))).map Grid.toRows)
private def box36653_7_gram361_run0 : Option (Grid 11) := box36653_7_gram361_run0Rows.map Grid.ofRows
private theorem box36653_7_gram361_run0_eq : (box36653_7_gram360_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648064306520605265a8a64354804380)) = box36653_7_gram361_run0 := by decide +kernel

private def box36653_7_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram361_run0.bind (run row36653Orientation.signs 5 0x40866084406360524051))).map Grid.toRows)
private def box36653_7_gram361_run8 : Option (Grid 11) := box36653_7_gram361_run8Rows.map Grid.ofRows
private theorem box36653_7_gram361_run8_eq : (box36653_7_gram361_run0.bind (run row36653Orientation.signs 5 0x40866084406360524051)) = box36653_7_gram361_run8 := by decide +kernel

private theorem box36653_7_gram361_run : box36653_7_gram360_left.bind (run row36653Orientation.signs 13 0x40866084406360524051648064306520605265a8a64354804380) = box36653_7_gram361_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40866084406360524051648064306520605265a8a64354804380 box36653_7_gram361_run0_eq (box36653_7_gram361_run8_eq)

def box36653_7_gram361 : Tree 11 := .close 13 0x40866084406360524051648064306520605265a8a64354804380
private theorem box36653_7_gram361_checked : box36653_7_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram360_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram361_run (by decide +kernel)

private def box36653_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram360_right.bind (run row36653Orientation.signs 8 0x10545463406360524051536043606520541065a853a84085a354a64353626052405165805480538043806520))).map Grid.toRows)
private def box36653_7_gram362_run0 : Option (Grid 11) := box36653_7_gram362_run0Rows.map Grid.ofRows
private theorem box36653_7_gram362_run0_eq : (box36653_7_gram360_right.bind (run row36653Orientation.signs 8 0x10545463406360524051536043606520541065a853a84085a354a64353626052405165805480538043806520)) = box36653_7_gram362_run0 := by decide +kernel

private def box36653_7_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram362_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051536043606520541065a853a84085a354a643))).map Grid.toRows)
private def box36653_7_gram362_run8 : Option (Grid 11) := box36653_7_gram362_run8Rows.map Grid.ofRows
private theorem box36653_7_gram362_run8_eq : (box36653_7_gram362_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051536043606520541065a853a84085a354a643)) = box36653_7_gram362_run8 := by decide +kernel

private def box36653_7_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram362_run8.bind (run row36653Orientation.signs 6 0x105454634063605240515360))).map Grid.toRows)
private def box36653_7_gram362_run16 : Option (Grid 11) := box36653_7_gram362_run16Rows.map Grid.ofRows
private theorem box36653_7_gram362_run16_eq : (box36653_7_gram362_run8.bind (run row36653Orientation.signs 6 0x105454634063605240515360)) = box36653_7_gram362_run16 := by decide +kernel

private theorem box36653_7_gram362_run : box36653_7_gram360_right.bind (run row36653Orientation.signs 22 0x10545463406360524051536043606520541065a853a84085a354a64353626052405165805480538043806520) = box36653_7_gram362_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x10545463406360524051536043606520541065a853a84085a354a64353626052405165805480538043806520 box36653_7_gram362_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x10545463406360524051536043606520541065a853a84085a354a643 box36653_7_gram362_run8_eq (box36653_7_gram362_run16_eq))

def box36653_7_gram362 : Tree 11 := .close 22 0x10545463406360524051536043606520541065a853a84085a354a64353626052405165805480538043806520
private theorem box36653_7_gram362_checked : box36653_7_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram360_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram362_run (by decide +kernel)

def box36653_7_gram360 : Tree 11 := .split 8 0x60524051326065205410408560526580 0 8 (121628468289456) box36653_7_gram361 box36653_7_gram362
private theorem box36653_7_gram360_checked : box36653_7_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram352_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram360_run box36653_7_gram360_left_eq box36653_7_gram360_right_eq box36653_7_gram361_checked box36653_7_gram362_checked

def box36653_7_gram352 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram353 box36653_7_gram360
private theorem box36653_7_gram352_checked : box36653_7_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram350_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram352_run box36653_7_gram352_left_eq box36653_7_gram352_right_eq box36653_7_gram353_checked box36653_7_gram360_checked

def box36653_7_gram350 : Tree 11 := .split 1 0x4380 5 8 (-146971197012410) box36653_7_gram351 box36653_7_gram352
private theorem box36653_7_gram350_checked : box36653_7_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram349_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram350_run box36653_7_gram350_left_eq box36653_7_gram350_right_eq box36653_7_gram351_checked box36653_7_gram352_checked

private def box36653_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram349_right.bind (run row36653Orientation.signs 8 0x65a8a685a643856043606520605240514380652054104085506260526580))).map Grid.toRows)
private def box36653_7_gram363_run0 : Option (Grid 11) := box36653_7_gram363_run0Rows.map Grid.ofRows
private theorem box36653_7_gram363_run0_eq : (box36653_7_gram349_right.bind (run row36653Orientation.signs 8 0x65a8a685a643856043606520605240514380652054104085506260526580)) = box36653_7_gram363_run0 := by decide +kernel

private def box36653_7_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram363_run0.bind (run row36653Orientation.signs 7 0x65a8a685a6438560436065206052))).map Grid.toRows)
private def box36653_7_gram363_run8 : Option (Grid 11) := box36653_7_gram363_run8Rows.map Grid.ofRows
private theorem box36653_7_gram363_run8_eq : (box36653_7_gram363_run0.bind (run row36653Orientation.signs 7 0x65a8a685a6438560436065206052)) = box36653_7_gram363_run8 := by decide +kernel

private theorem box36653_7_gram363_run : box36653_7_gram349_right.bind (run row36653Orientation.signs 15 0x65a8a685a643856043606520605240514380652054104085506260526580) = box36653_7_gram363_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x65a8a685a643856043606520605240514380652054104085506260526580 box36653_7_gram363_run0_eq (box36653_7_gram363_run8_eq)

def box36653_7_gram363 : Tree 11 := .close 15 0x65a8a685a643856043606520605240514380652054104085506260526580
private theorem box36653_7_gram363_checked : box36653_7_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram349_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram363_run (by decide +kernel)

def box36653_7_gram349 : Tree 11 := .split 1 0x4051 0 8 (146971197012409) box36653_7_gram350 box36653_7_gram363
private theorem box36653_7_gram349_checked : box36653_7_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram305_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram349_run box36653_7_gram349_left_eq box36653_7_gram349_right_eq box36653_7_gram350_checked box36653_7_gram363_checked

def box36653_7_gram305 : Tree 11 := .split 0 0x0 0 5 (146971197012409) box36653_7_gram306 box36653_7_gram349
theorem box36653_7_gram305_checked : box36653_7_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram304_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram305_run box36653_7_gram305_left_eq box36653_7_gram305_right_eq box36653_7_gram306_checked box36653_7_gram349_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
