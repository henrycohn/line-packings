module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram302_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram303_run0 : Option (Grid 11) := box36653_4_gram303_run0Rows.map Grid.ofRows
private theorem box36653_4_gram303_run0_eq : (box36653_4_gram302_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram303_run0 := by decide +kernel

private theorem box36653_4_gram303_run : box36653_4_gram302_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram303_run0 :=
  box36653_4_gram303_run0_eq

private def box36653_4_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram303_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram303_left : Option (Grid 11) := box36653_4_gram303_leftRows.map Grid.ofRows
private theorem box36653_4_gram303_left_eq : splitChild? row36653Orientation.signs box36653_4_gram303_run0 0 0 0 8 (145103347932143) false = box36653_4_gram303_left := by decide +kernel

private def box36653_4_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram303_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram303_right : Option (Grid 11) := box36653_4_gram303_rightRows.map Grid.ofRows
private theorem box36653_4_gram303_right_eq : splitChild? row36653Orientation.signs box36653_4_gram303_run0 0 0 0 8 (145103347932143) true = box36653_4_gram303_right := by decide +kernel

private def box36653_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram303_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_4_gram304_run0 : Option (Grid 11) := box36653_4_gram304_run0Rows.map Grid.ofRows
private theorem box36653_4_gram304_run0_eq : (box36653_4_gram303_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_4_gram304_run0 := by decide +kernel

private theorem box36653_4_gram304_run : box36653_4_gram303_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_4_gram304_run0 :=
  box36653_4_gram304_run0_eq

private def box36653_4_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram304_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram304_left : Option (Grid 11) := box36653_4_gram304_leftRows.map Grid.ofRows
private theorem box36653_4_gram304_left_eq : splitChild? row36653Orientation.signs box36653_4_gram304_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram304_left := by decide +kernel

private def box36653_4_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram304_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram304_right : Option (Grid 11) := box36653_4_gram304_rightRows.map Grid.ofRows
private theorem box36653_4_gram304_right_eq : splitChild? row36653Orientation.signs box36653_4_gram304_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram304_right := by decide +kernel

private def box36653_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram304_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram305_run0 : Option (Grid 11) := box36653_4_gram305_run0Rows.map Grid.ofRows
private theorem box36653_4_gram305_run0_eq : (box36653_4_gram304_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram305_run0 := by decide +kernel

private theorem box36653_4_gram305_run : box36653_4_gram304_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram305_run0 :=
  box36653_4_gram305_run0_eq

private def box36653_4_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram305_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram305_left : Option (Grid 11) := box36653_4_gram305_leftRows.map Grid.ofRows
private theorem box36653_4_gram305_left_eq : splitChild? row36653Orientation.signs box36653_4_gram305_run0 0 0 0 5 (119471492268051) false = box36653_4_gram305_left := by decide +kernel

private def box36653_4_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram305_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram305_right : Option (Grid 11) := box36653_4_gram305_rightRows.map Grid.ofRows
private theorem box36653_4_gram305_right_eq : splitChild? row36653Orientation.signs box36653_4_gram305_run0 0 0 0 5 (119471492268051) true = box36653_4_gram305_right := by decide +kernel

private theorem box36653_4_gram306_run : box36653_4_gram305_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram305_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram305_left

private def box36653_4_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram305_left 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram306_left : Option (Grid 11) := box36653_4_gram306_leftRows.map Grid.ofRows
private theorem box36653_4_gram306_left_eq : splitChild? row36653Orientation.signs box36653_4_gram305_left 0 0 0 8 (119471492268051) false = box36653_4_gram306_left := by decide +kernel

private def box36653_4_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram305_left 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram306_right : Option (Grid 11) := box36653_4_gram306_rightRows.map Grid.ofRows
private theorem box36653_4_gram306_right_eq : splitChild? row36653Orientation.signs box36653_4_gram305_left 0 0 0 8 (119471492268051) true = box36653_4_gram306_right := by decide +kernel

private def box36653_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram306_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_4_gram307_run0 : Option (Grid 11) := box36653_4_gram307_run0Rows.map Grid.ofRows
private theorem box36653_4_gram307_run0_eq : (box36653_4_gram306_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_4_gram307_run0 := by decide +kernel

private theorem box36653_4_gram307_run : box36653_4_gram306_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_4_gram307_run0 :=
  box36653_4_gram307_run0_eq

private def box36653_4_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram307_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram307_left : Option (Grid 11) := box36653_4_gram307_leftRows.map Grid.ofRows
private theorem box36653_4_gram307_left_eq : splitChild? row36653Orientation.signs box36653_4_gram307_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram307_left := by decide +kernel

private def box36653_4_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram307_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram307_right : Option (Grid 11) := box36653_4_gram307_rightRows.map Grid.ofRows
private theorem box36653_4_gram307_right_eq : splitChild? row36653Orientation.signs box36653_4_gram307_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram307_right := by decide +kernel

private def box36653_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram307_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_4_gram308_run0 : Option (Grid 11) := box36653_4_gram308_run0Rows.map Grid.ofRows
private theorem box36653_4_gram308_run0_eq : (box36653_4_gram307_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_4_gram308_run0 := by decide +kernel

private theorem box36653_4_gram308_run : box36653_4_gram307_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_4_gram308_run0 :=
  box36653_4_gram308_run0_eq

def box36653_4_gram308 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_4_gram308_checked : box36653_4_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram307_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram308_run (by decide +kernel)

private def box36653_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram307_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_4_gram309_run0 : Option (Grid 11) := box36653_4_gram309_run0Rows.map Grid.ofRows
private theorem box36653_4_gram309_run0_eq : (box36653_4_gram307_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_4_gram309_run0 := by decide +kernel

private theorem box36653_4_gram309_run : box36653_4_gram307_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_4_gram309_run0 :=
  box36653_4_gram309_run0_eq

def box36653_4_gram309 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_4_gram309_checked : box36653_4_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram309_run (by decide +kernel)

def box36653_4_gram307 : Tree 11 := .split 3 0x531031808150 5 8 (-68207780939867) box36653_4_gram308 box36653_4_gram309
private theorem box36653_4_gram307_checked : box36653_4_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram307_run box36653_4_gram307_left_eq box36653_4_gram307_right_eq box36653_4_gram308_checked box36653_4_gram309_checked

private def box36653_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram306_right.bind (run row36653Orientation.signs 8 0x50838053853053a8a38443804051508353a8a3844380405150835380531040833180))).map Grid.toRows)
private def box36653_4_gram310_run0 : Option (Grid 11) := box36653_4_gram310_run0Rows.map Grid.ofRows
private theorem box36653_4_gram310_run0_eq : (box36653_4_gram306_right.bind (run row36653Orientation.signs 8 0x50838053853053a8a38443804051508353a8a3844380405150835380531040833180)) = box36653_4_gram310_run0 := by decide +kernel

private def box36653_4_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram310_run0.bind (run row36653Orientation.signs 8 0x50838053853053a8a38443804051508353a8))).map Grid.toRows)
private def box36653_4_gram310_run8 : Option (Grid 11) := box36653_4_gram310_run8Rows.map Grid.ofRows
private theorem box36653_4_gram310_run8_eq : (box36653_4_gram310_run0.bind (run row36653Orientation.signs 8 0x50838053853053a8a38443804051508353a8)) = box36653_4_gram310_run8 := by decide +kernel

private def box36653_4_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram310_run8.bind (run row36653Orientation.signs 1 0x5083))).map Grid.toRows)
private def box36653_4_gram310_run16 : Option (Grid 11) := box36653_4_gram310_run16Rows.map Grid.ofRows
private theorem box36653_4_gram310_run16_eq : (box36653_4_gram310_run8.bind (run row36653Orientation.signs 1 0x5083)) = box36653_4_gram310_run16 := by decide +kernel

private theorem box36653_4_gram310_run : box36653_4_gram306_right.bind (run row36653Orientation.signs 17 0x50838053853053a8a38443804051508353a8a3844380405150835380531040833180) = box36653_4_gram310_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50838053853053a8a38443804051508353a8a3844380405150835380531040833180 box36653_4_gram310_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x50838053853053a8a38443804051508353a8 box36653_4_gram310_run8_eq (box36653_4_gram310_run16_eq))

def box36653_4_gram310 : Tree 11 := .close 17 0x50838053853053a8a38443804051508353a8a3844380405150835380531040833180
private theorem box36653_4_gram310_checked : box36653_4_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram306_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram310_run (by decide +kernel)

def box36653_4_gram306 : Tree 11 := .split 0 0x0 0 8 (119471492268051) box36653_4_gram307 box36653_4_gram310
private theorem box36653_4_gram306_checked : box36653_4_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram305_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram306_run box36653_4_gram306_left_eq box36653_4_gram306_right_eq box36653_4_gram307_checked box36653_4_gram310_checked

private def box36653_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram305_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram311_run0 : Option (Grid 11) := box36653_4_gram311_run0Rows.map Grid.ofRows
private theorem box36653_4_gram311_run0_eq : (box36653_4_gram305_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram311_run0 := by decide +kernel

private theorem box36653_4_gram311_run : box36653_4_gram305_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram311_run0 :=
  box36653_4_gram311_run0_eq

private def box36653_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram311_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram311_left : Option (Grid 11) := box36653_4_gram311_leftRows.map Grid.ofRows
private theorem box36653_4_gram311_left_eq : splitChild? row36653Orientation.signs box36653_4_gram311_run0 0 0 0 8 (119471492268051) false = box36653_4_gram311_left := by decide +kernel

private def box36653_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram311_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram311_right : Option (Grid 11) := box36653_4_gram311_rightRows.map Grid.ofRows
private theorem box36653_4_gram311_right_eq : splitChild? row36653Orientation.signs box36653_4_gram311_run0 0 0 0 8 (119471492268051) true = box36653_4_gram311_right := by decide +kernel

private def box36653_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram311_left.bind (run row36653Orientation.signs 7 0xa083531053a8a384438031808150))).map Grid.toRows)
private def box36653_4_gram312_run0 : Option (Grid 11) := box36653_4_gram312_run0Rows.map Grid.ofRows
private theorem box36653_4_gram312_run0_eq : (box36653_4_gram311_left.bind (run row36653Orientation.signs 7 0xa083531053a8a384438031808150)) = box36653_4_gram312_run0 := by decide +kernel

private theorem box36653_4_gram312_run : box36653_4_gram311_left.bind (run row36653Orientation.signs 7 0xa083531053a8a384438031808150) = box36653_4_gram312_run0 :=
  box36653_4_gram312_run0_eq

private def box36653_4_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram312_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram312_left : Option (Grid 11) := box36653_4_gram312_leftRows.map Grid.ofRows
private theorem box36653_4_gram312_left_eq : splitChild? row36653Orientation.signs box36653_4_gram312_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram312_left := by decide +kernel

private def box36653_4_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram312_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram312_right : Option (Grid 11) := box36653_4_gram312_rightRows.map Grid.ofRows
private theorem box36653_4_gram312_right_eq : splitChild? row36653Orientation.signs box36653_4_gram312_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram312_right := by decide +kernel

private def box36653_4_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram312_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram313_run0 : Option (Grid 11) := box36653_4_gram313_run0Rows.map Grid.ofRows
private theorem box36653_4_gram313_run0_eq : (box36653_4_gram312_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_4_gram313_run0 := by decide +kernel

private theorem box36653_4_gram313_run : box36653_4_gram312_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_4_gram313_run0 :=
  box36653_4_gram313_run0_eq

def box36653_4_gram313 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_4_gram313_checked : box36653_4_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram313_run (by decide +kernel)

private def box36653_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram312_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380))).map Grid.toRows)
private def box36653_4_gram314_run0 : Option (Grid 11) := box36653_4_gram314_run0Rows.map Grid.ofRows
private theorem box36653_4_gram314_run0_eq : (box36653_4_gram312_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380)) = box36653_4_gram314_run0 := by decide +kernel

private theorem box36653_4_gram314_run : box36653_4_gram312_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380) = box36653_4_gram314_run0 :=
  box36653_4_gram314_run0_eq

def box36653_4_gram314 : Tree 11 := .close 4 0x805353a8a3855380
private theorem box36653_4_gram314_checked : box36653_4_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram314_run (by decide +kernel)

def box36653_4_gram312 : Tree 11 := .split 7 0xa083531053a8a384438031808150 5 8 (-68207780939867) box36653_4_gram313 box36653_4_gram314
private theorem box36653_4_gram312_checked : box36653_4_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram311_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram312_run box36653_4_gram312_left_eq box36653_4_gram312_right_eq box36653_4_gram313_checked box36653_4_gram314_checked

private def box36653_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram311_right.bind (run row36653Orientation.signs 8 0x532053a8a384a6434380321040833180))).map Grid.toRows)
private def box36653_4_gram315_run0 : Option (Grid 11) := box36653_4_gram315_run0Rows.map Grid.ofRows
private theorem box36653_4_gram315_run0_eq : (box36653_4_gram311_right.bind (run row36653Orientation.signs 8 0x532053a8a384a6434380321040833180)) = box36653_4_gram315_run0 := by decide +kernel

private theorem box36653_4_gram315_run : box36653_4_gram311_right.bind (run row36653Orientation.signs 8 0x532053a8a384a6434380321040833180) = box36653_4_gram315_run0 :=
  box36653_4_gram315_run0_eq

private def box36653_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram315_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram315_left : Option (Grid 11) := box36653_4_gram315_leftRows.map Grid.ofRows
private theorem box36653_4_gram315_left_eq : splitChild? row36653Orientation.signs box36653_4_gram315_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram315_left := by decide +kernel

private def box36653_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram315_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram315_right : Option (Grid 11) := box36653_4_gram315_rightRows.map Grid.ofRows
private theorem box36653_4_gram315_right_eq : splitChild? row36653Orientation.signs box36653_4_gram315_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram315_right := by decide +kernel

private def box36653_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram315_left.bind (run row36653Orientation.signs 4 0x3260605265a853a8))).map Grid.toRows)
private def box36653_4_gram316_run0 : Option (Grid 11) := box36653_4_gram316_run0Rows.map Grid.ofRows
private theorem box36653_4_gram316_run0_eq : (box36653_4_gram315_left.bind (run row36653Orientation.signs 4 0x3260605265a853a8)) = box36653_4_gram316_run0 := by decide +kernel

private theorem box36653_4_gram316_run : box36653_4_gram315_left.bind (run row36653Orientation.signs 4 0x3260605265a853a8) = box36653_4_gram316_run0 :=
  box36653_4_gram316_run0_eq

private def box36653_4_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram316_run0 0 0 0 5 (132287420100097) false).map Grid.toRows)
private def box36653_4_gram316_left : Option (Grid 11) := box36653_4_gram316_leftRows.map Grid.ofRows
private theorem box36653_4_gram316_left_eq : splitChild? row36653Orientation.signs box36653_4_gram316_run0 0 0 0 5 (132287420100097) false = box36653_4_gram316_left := by decide +kernel

private def box36653_4_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram316_run0 0 0 0 5 (132287420100097) true).map Grid.toRows)
private def box36653_4_gram316_right : Option (Grid 11) := box36653_4_gram316_rightRows.map Grid.ofRows
private theorem box36653_4_gram316_right_eq : splitChild? row36653Orientation.signs box36653_4_gram316_run0 0 0 0 5 (132287420100097) true = box36653_4_gram316_right := by decide +kernel

private def box36653_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram316_left.bind (run row36653Orientation.signs 3 0x805353805320))).map Grid.toRows)
private def box36653_4_gram317_run0 : Option (Grid 11) := box36653_4_gram317_run0Rows.map Grid.ofRows
private theorem box36653_4_gram317_run0_eq : (box36653_4_gram316_left.bind (run row36653Orientation.signs 3 0x805353805320)) = box36653_4_gram317_run0 := by decide +kernel

private theorem box36653_4_gram317_run : box36653_4_gram316_left.bind (run row36653Orientation.signs 3 0x805353805320) = box36653_4_gram317_run0 :=
  box36653_4_gram317_run0_eq

def box36653_4_gram317 : Tree 11 := .close 3 0x805353805320
private theorem box36653_4_gram317_checked : box36653_4_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram317_run (by decide +kernel)

private def box36653_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram316_right.bind (run row36653Orientation.signs 8 0x205332515380326031505320321053a8a3546052543131808150215053205410))).map Grid.toRows)
private def box36653_4_gram318_run0 : Option (Grid 11) := box36653_4_gram318_run0Rows.map Grid.ofRows
private theorem box36653_4_gram318_run0_eq : (box36653_4_gram316_right.bind (run row36653Orientation.signs 8 0x205332515380326031505320321053a8a3546052543131808150215053205410)) = box36653_4_gram318_run0 := by decide +kernel

private def box36653_4_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram318_run0.bind (run row36653Orientation.signs 8 0x205332515380326031505320321053a8))).map Grid.toRows)
private def box36653_4_gram318_run8 : Option (Grid 11) := box36653_4_gram318_run8Rows.map Grid.ofRows
private theorem box36653_4_gram318_run8_eq : (box36653_4_gram318_run0.bind (run row36653Orientation.signs 8 0x205332515380326031505320321053a8)) = box36653_4_gram318_run8 := by decide +kernel

private theorem box36653_4_gram318_run : box36653_4_gram316_right.bind (run row36653Orientation.signs 16 0x205332515380326031505320321053a8a3546052543131808150215053205410) = box36653_4_gram318_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x205332515380326031505320321053a8a3546052543131808150215053205410 box36653_4_gram318_run0_eq (box36653_4_gram318_run8_eq)

def box36653_4_gram318 : Tree 11 := .close 16 0x205332515380326031505320321053a8a3546052543131808150215053205410
private theorem box36653_4_gram318_checked : box36653_4_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram318_run (by decide +kernel)

def box36653_4_gram316 : Tree 11 := .split 4 0x3260605265a853a8 0 5 (132287420100097) box36653_4_gram317 box36653_4_gram318
private theorem box36653_4_gram316_checked : box36653_4_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram316_run box36653_4_gram316_left_eq box36653_4_gram316_right_eq box36653_4_gram317_checked box36653_4_gram318_checked

private def box36653_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram315_right.bind (run row36653Orientation.signs 4 0x853053a850835380))).map Grid.toRows)
private def box36653_4_gram319_run0 : Option (Grid 11) := box36653_4_gram319_run0Rows.map Grid.ofRows
private theorem box36653_4_gram319_run0_eq : (box36653_4_gram315_right.bind (run row36653Orientation.signs 4 0x853053a850835380)) = box36653_4_gram319_run0 := by decide +kernel

private theorem box36653_4_gram319_run : box36653_4_gram315_right.bind (run row36653Orientation.signs 4 0x853053a850835380) = box36653_4_gram319_run0 :=
  box36653_4_gram319_run0_eq

def box36653_4_gram319 : Tree 11 := .close 4 0x853053a850835380
private theorem box36653_4_gram319_checked : box36653_4_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram315_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram319_run (by decide +kernel)

def box36653_4_gram315 : Tree 11 := .split 8 0x532053a8a384a6434380321040833180 5 8 (-68207780939867) box36653_4_gram316 box36653_4_gram319
private theorem box36653_4_gram315_checked : box36653_4_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram311_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram315_run box36653_4_gram315_left_eq box36653_4_gram315_right_eq box36653_4_gram316_checked box36653_4_gram319_checked

def box36653_4_gram311 : Tree 11 := .split 2 0x40512150 0 8 (119471492268051) box36653_4_gram312 box36653_4_gram315
private theorem box36653_4_gram311_checked : box36653_4_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram305_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram311_run box36653_4_gram311_left_eq box36653_4_gram311_right_eq box36653_4_gram312_checked box36653_4_gram315_checked

def box36653_4_gram305 : Tree 11 := .split 1 0x53a8 0 5 (119471492268051) box36653_4_gram306 box36653_4_gram311
private theorem box36653_4_gram305_checked : box36653_4_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram304_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram305_run box36653_4_gram305_left_eq box36653_4_gram305_right_eq box36653_4_gram306_checked box36653_4_gram311_checked

private theorem box36653_4_gram320_run : box36653_4_gram304_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram304_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram304_right

private def box36653_4_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram304_right 0 0 5 8 (-16944069611683) false).map Grid.toRows)
private def box36653_4_gram320_left : Option (Grid 11) := box36653_4_gram320_leftRows.map Grid.ofRows
private theorem box36653_4_gram320_left_eq : splitChild? row36653Orientation.signs box36653_4_gram304_right 0 0 5 8 (-16944069611683) false = box36653_4_gram320_left := by decide +kernel

private def box36653_4_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram304_right 0 0 5 8 (-16944069611683) true).map Grid.toRows)
private def box36653_4_gram320_right : Option (Grid 11) := box36653_4_gram320_rightRows.map Grid.ofRows
private theorem box36653_4_gram320_right_eq : splitChild? row36653Orientation.signs box36653_4_gram304_right 0 0 5 8 (-16944069611683) true = box36653_4_gram320_right := by decide +kernel

private theorem box36653_4_gram321_run : box36653_4_gram320_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram320_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram320_left

private def box36653_4_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram320_left 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram321_left : Option (Grid 11) := box36653_4_gram321_leftRows.map Grid.ofRows
private theorem box36653_4_gram321_left_eq : splitChild? row36653Orientation.signs box36653_4_gram320_left 0 0 0 5 (119471492268051) false = box36653_4_gram321_left := by decide +kernel

private def box36653_4_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram320_left 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram321_right : Option (Grid 11) := box36653_4_gram321_rightRows.map Grid.ofRows
private theorem box36653_4_gram321_right_eq : splitChild? row36653Orientation.signs box36653_4_gram320_left 0 0 0 5 (119471492268051) true = box36653_4_gram321_right := by decide +kernel

private def box36653_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram321_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150))).map Grid.toRows)
private def box36653_4_gram322_run0 : Option (Grid 11) := box36653_4_gram322_run0Rows.map Grid.ofRows
private theorem box36653_4_gram322_run0_eq : (box36653_4_gram321_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150)) = box36653_4_gram322_run0 := by decide +kernel

private theorem box36653_4_gram322_run : box36653_4_gram321_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150) = box36653_4_gram322_run0 :=
  box36653_4_gram322_run0_eq

def box36653_4_gram322 : Tree 11 := .close 7 0x853053a8a3855380531031848150
private theorem box36653_4_gram322_checked : box36653_4_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram321_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram322_run (by decide +kernel)

private def box36653_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram321_right.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_4_gram323_run0 : Option (Grid 11) := box36653_4_gram323_run0Rows.map Grid.ofRows
private theorem box36653_4_gram323_run0_eq : (box36653_4_gram321_right.bind (run row36653Orientation.signs 1 0x5320)) = box36653_4_gram323_run0 := by decide +kernel

private theorem box36653_4_gram323_run : box36653_4_gram321_right.bind (run row36653Orientation.signs 1 0x5320) = box36653_4_gram323_run0 :=
  box36653_4_gram323_run0_eq

private def box36653_4_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram323_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram323_left : Option (Grid 11) := box36653_4_gram323_leftRows.map Grid.ofRows
private theorem box36653_4_gram323_left_eq : splitChild? row36653Orientation.signs box36653_4_gram323_run0 0 0 0 8 (119471492268051) false = box36653_4_gram323_left := by decide +kernel

private def box36653_4_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram323_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram323_right : Option (Grid 11) := box36653_4_gram323_rightRows.map Grid.ofRows
private theorem box36653_4_gram323_right_eq : splitChild? row36653Orientation.signs box36653_4_gram323_run0 0 0 0 8 (119471492268051) true = box36653_4_gram323_right := by decide +kernel

private def box36653_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram323_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_4_gram324_run0 : Option (Grid 11) := box36653_4_gram324_run0Rows.map Grid.ofRows
private theorem box36653_4_gram324_run0_eq : (box36653_4_gram323_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_4_gram324_run0 := by decide +kernel

private theorem box36653_4_gram324_run : box36653_4_gram323_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_4_gram324_run0 :=
  box36653_4_gram324_run0_eq

def box36653_4_gram324 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_4_gram324_checked : box36653_4_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram323_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram324_run (by decide +kernel)

private def box36653_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram323_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_4_gram325_run0 : Option (Grid 11) := box36653_4_gram325_run0Rows.map Grid.ofRows
private theorem box36653_4_gram325_run0_eq : (box36653_4_gram323_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_4_gram325_run0 := by decide +kernel

private theorem box36653_4_gram325_run : box36653_4_gram323_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_4_gram325_run0 :=
  box36653_4_gram325_run0_eq

def box36653_4_gram325 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_4_gram325_checked : box36653_4_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram323_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram325_run (by decide +kernel)

def box36653_4_gram323 : Tree 11 := .split 1 0x5320 0 8 (119471492268051) box36653_4_gram324 box36653_4_gram325
private theorem box36653_4_gram323_checked : box36653_4_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram321_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram323_run box36653_4_gram323_left_eq box36653_4_gram323_right_eq box36653_4_gram324_checked box36653_4_gram325_checked

def box36653_4_gram321 : Tree 11 := .split 0 0x0 0 5 (119471492268051) box36653_4_gram322 box36653_4_gram323
private theorem box36653_4_gram321_checked : box36653_4_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram320_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram321_run box36653_4_gram321_left_eq box36653_4_gram321_right_eq box36653_4_gram322_checked box36653_4_gram323_checked

private def box36653_4_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram320_right.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a0524051534143808150814054a853a8a28540515480))).map Grid.toRows)
private def box36653_4_gram326_run0 : Option (Grid 11) := box36653_4_gram326_run0Rows.map Grid.ofRows
private theorem box36653_4_gram326_run0_eq : (box36653_4_gram320_right.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a0524051534143808150814054a853a8a28540515480)) = box36653_4_gram326_run0 := by decide +kernel

private def box36653_4_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram326_run0.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a05240515341))).map Grid.toRows)
private def box36653_4_gram326_run8 : Option (Grid 11) := box36653_4_gram326_run8Rows.map Grid.ofRows
private theorem box36653_4_gram326_run8_eq : (box36653_4_gram326_run0.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a05240515341)) = box36653_4_gram326_run8 := by decide +kernel

private def box36653_4_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram326_run8.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a0836043))).map Grid.toRows)
private def box36653_4_gram326_run16 : Option (Grid 11) := box36653_4_gram326_run16Rows.map Grid.ofRows
private theorem box36653_4_gram326_run16_eq : (box36653_4_gram326_run8.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a0836043)) = box36653_4_gram326_run16 := by decide +kernel

private def box36653_4_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram326_run16.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a0836043))).map Grid.toRows)
private def box36653_4_gram326_run24 : Option (Grid 11) := box36653_4_gram326_run24Rows.map Grid.ofRows
private theorem box36653_4_gram326_run24_eq : (box36653_4_gram326_run16.bind (run row36653Orientation.signs 8 0x604360524051438054866584645354a1405154a0a4806520a154a0836043)) = box36653_4_gram326_run24 := by decide +kernel

private def box36653_4_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram326_run24.bind (run row36653Orientation.signs 7 0x6043605240514380548665846453))).map Grid.toRows)
private def box36653_4_gram326_run32 : Option (Grid 11) := box36653_4_gram326_run32Rows.map Grid.ofRows
private theorem box36653_4_gram326_run32_eq : (box36653_4_gram326_run24.bind (run row36653Orientation.signs 7 0x6043605240514380548665846453)) = box36653_4_gram326_run32 := by decide +kernel

private theorem box36653_4_gram326_run : box36653_4_gram320_right.bind (run row36653Orientation.signs 39 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a0524051534143808150814054a853a8a28540515480) = box36653_4_gram326_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a0524051534143808150814054a853a8a28540515480 box36653_4_gram326_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a05240515341 box36653_4_gram326_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a0836043 box36653_4_gram326_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x604360524051438054866584645354a1405154a0a4806520a154a0836043 box36653_4_gram326_run24_eq (box36653_4_gram326_run32_eq))))

def box36653_4_gram326 : Tree 11 := .close 39 0x604360524051438054866584645354a1405154a0a4806520a154a08360436032405154a03260a3404385a083604354a15380a340a384a184a0524051534143808150814054a853a8a28540515480
private theorem box36653_4_gram326_checked : box36653_4_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram320_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram326_run (by decide +kernel)

def box36653_4_gram320 : Tree 11 := .split 0 0x0 5 8 (-16944069611683) box36653_4_gram321 box36653_4_gram326
private theorem box36653_4_gram320_checked : box36653_4_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram304_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram320_run box36653_4_gram320_left_eq box36653_4_gram320_right_eq box36653_4_gram321_checked box36653_4_gram326_checked

def box36653_4_gram304 : Tree 11 := .split 1 0x3180 5 8 (-42575925275775) box36653_4_gram305 box36653_4_gram320
private theorem box36653_4_gram304_checked : box36653_4_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram303_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram304_run box36653_4_gram304_left_eq box36653_4_gram304_right_eq box36653_4_gram305_checked box36653_4_gram320_checked

private def box36653_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram303_right.bind (run row36653Orientation.signs 4 0x4083326060838130))).map Grid.toRows)
private def box36653_4_gram327_run0 : Option (Grid 11) := box36653_4_gram327_run0Rows.map Grid.ofRows
private theorem box36653_4_gram327_run0_eq : (box36653_4_gram303_right.bind (run row36653Orientation.signs 4 0x4083326060838130)) = box36653_4_gram327_run0 := by decide +kernel

private theorem box36653_4_gram327_run : box36653_4_gram303_right.bind (run row36653Orientation.signs 4 0x4083326060838130) = box36653_4_gram327_run0 :=
  box36653_4_gram327_run0_eq

private def box36653_4_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram327_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram327_left : Option (Grid 11) := box36653_4_gram327_leftRows.map Grid.ofRows
private theorem box36653_4_gram327_left_eq : splitChild? row36653Orientation.signs box36653_4_gram327_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram327_left := by decide +kernel

private def box36653_4_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram327_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram327_right : Option (Grid 11) := box36653_4_gram327_rightRows.map Grid.ofRows
private theorem box36653_4_gram327_right_eq : splitChild? row36653Orientation.signs box36653_4_gram327_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram327_right := by decide +kernel

private theorem box36653_4_gram328_run : box36653_4_gram327_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram327_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram327_left

private def box36653_4_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram327_left 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram328_left : Option (Grid 11) := box36653_4_gram328_leftRows.map Grid.ofRows
private theorem box36653_4_gram328_left_eq : splitChild? row36653Orientation.signs box36653_4_gram327_left 0 0 0 8 (170735203596235) false = box36653_4_gram328_left := by decide +kernel

private def box36653_4_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram327_left 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram328_right : Option (Grid 11) := box36653_4_gram328_rightRows.map Grid.ofRows
private theorem box36653_4_gram328_right_eq : splitChild? row36653Orientation.signs box36653_4_gram327_left 0 0 0 8 (170735203596235) true = box36653_4_gram328_right := by decide +kernel

private def box36653_4_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram328_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180))).map Grid.toRows)
private def box36653_4_gram329_run0 : Option (Grid 11) := box36653_4_gram329_run0Rows.map Grid.ofRows
private theorem box36653_4_gram329_run0_eq : (box36653_4_gram328_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180)) = box36653_4_gram329_run0 := by decide +kernel

private theorem box36653_4_gram329_run : box36653_4_gram328_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180) = box36653_4_gram329_run0 :=
  box36653_4_gram329_run0_eq

private def box36653_4_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram329_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram329_left : Option (Grid 11) := box36653_4_gram329_leftRows.map Grid.ofRows
private theorem box36653_4_gram329_left_eq : splitChild? row36653Orientation.signs box36653_4_gram329_run0 0 0 0 5 (119471492268051) false = box36653_4_gram329_left := by decide +kernel

private def box36653_4_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram329_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram329_right : Option (Grid 11) := box36653_4_gram329_rightRows.map Grid.ofRows
private theorem box36653_4_gram329_right_eq : splitChild? row36653Orientation.signs box36653_4_gram329_run0 0 0 0 5 (119471492268051) true = box36653_4_gram329_right := by decide +kernel

private def box36653_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram329_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a3545431318081528210215054105310))).map Grid.toRows)
private def box36653_4_gram330_run0 : Option (Grid 11) := box36653_4_gram330_run0Rows.map Grid.ofRows
private theorem box36653_4_gram330_run0_eq : (box36653_4_gram329_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a3545431318081528210215054105310)) = box36653_4_gram330_run0 := by decide +kernel

private def box36653_4_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram330_run0.bind (run row36653Orientation.signs 4 0x80535380531053a8))).map Grid.toRows)
private def box36653_4_gram330_run8 : Option (Grid 11) := box36653_4_gram330_run8Rows.map Grid.ofRows
private theorem box36653_4_gram330_run8_eq : (box36653_4_gram330_run0.bind (run row36653Orientation.signs 4 0x80535380531053a8)) = box36653_4_gram330_run8 := by decide +kernel

private theorem box36653_4_gram330_run : box36653_4_gram329_left.bind (run row36653Orientation.signs 12 0x80535380531053a8a3545431318081528210215054105310) = box36653_4_gram330_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80535380531053a8a3545431318081528210215054105310 box36653_4_gram330_run0_eq (box36653_4_gram330_run8_eq)

def box36653_4_gram330 : Tree 11 := .close 12 0x80535380531053a8a3545431318081528210215054105310
private theorem box36653_4_gram330_checked : box36653_4_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram329_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram330_run (by decide +kernel)

private def box36653_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram329_right.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a354654343805340541053a8a354405121505410))).map Grid.toRows)
private def box36653_4_gram331_run0 : Option (Grid 11) := box36653_4_gram331_run0Rows.map Grid.ofRows
private theorem box36653_4_gram331_run0_eq : (box36653_4_gram329_right.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a354654343805340541053a8a354405121505410)) = box36653_4_gram331_run0 := by decide +kernel

private def box36653_4_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram331_run0.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a3546543))).map Grid.toRows)
private def box36653_4_gram331_run8 : Option (Grid 11) := box36653_4_gram331_run8Rows.map Grid.ofRows
private theorem box36653_4_gram331_run8_eq : (box36653_4_gram331_run0.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a3546543)) = box36653_4_gram331_run8 := by decide +kernel

private def box36653_4_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram331_run8.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054))).map Grid.toRows)
private def box36653_4_gram331_run16 : Option (Grid 11) := box36653_4_gram331_run16Rows.map Grid.ofRows
private theorem box36653_4_gram331_run16_eq : (box36653_4_gram331_run8.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054)) = box36653_4_gram331_run16 := by decide +kernel

private def box36653_4_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram331_run16.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350))).map Grid.toRows)
private def box36653_4_gram331_run24 : Option (Grid 11) := box36653_4_gram331_run24Rows.map Grid.ofRows
private theorem box36653_4_gram331_run24_eq : (box36653_4_gram331_run16.bind (run row36653Orientation.signs 8 0x605454a3a4536453654360525431a4504350)) = box36653_4_gram331_run24 := by decide +kernel

private def box36653_4_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram331_run24.bind (run row36653Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36653_4_gram331_run32 : Option (Grid 11) := box36653_4_gram331_run32Rows.map Grid.ofRows
private theorem box36653_4_gram331_run32_eq : (box36653_4_gram331_run24.bind (run row36653Orientation.signs 1 0x6054)) = box36653_4_gram331_run32 := by decide +kernel

private theorem box36653_4_gram331_run : box36653_4_gram329_right.bind (run row36653Orientation.signs 33 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a354654343805340541053a8a354405121505410) = box36653_4_gram331_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a354654343805340541053a8a354405121505410 box36653_4_gram331_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a3546543 box36653_4_gram331_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054 box36653_4_gram331_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x605454a3a4536453654360525431a4504350 box36653_4_gram331_run24_eq (box36653_4_gram331_run32_eq))))

def box36653_4_gram331 : Tree 11 := .close 33 0x605454a3a4536453654360525431a4504350315065306520532053a840a5a354a054a083605232515431315053a8a354654343805340541053a8a354405121505410
private theorem box36653_4_gram331_checked : box36653_4_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram329_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram331_run (by decide +kernel)

def box36653_4_gram329 : Tree 11 := .split 7 0x53a8a38443805310408343803180 0 5 (119471492268051) box36653_4_gram330 box36653_4_gram331
private theorem box36653_4_gram329_checked : box36653_4_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram328_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram329_run box36653_4_gram329_left_eq box36653_4_gram329_right_eq box36653_4_gram330_checked box36653_4_gram331_checked

private def box36653_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram328_right.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a384408343805310a285608340834380318081308210))).map Grid.toRows)
private def box36653_4_gram332_run0 : Option (Grid 11) := box36653_4_gram332_run0Rows.map Grid.ofRows
private theorem box36653_4_gram332_run0_eq : (box36653_4_gram328_right.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a384408343805310a285608340834380318081308210)) = box36653_4_gram332_run0 := by decide +kernel

private def box36653_4_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run0.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a38440834380))).map Grid.toRows)
private def box36653_4_gram332_run8 : Option (Grid 11) := box36653_4_gram332_run8Rows.map Grid.ofRows
private theorem box36653_4_gram332_run8_eq : (box36653_4_gram332_run0.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a38440834380)) = box36653_4_gram332_run8 := by decide +kernel

private def box36653_4_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run8.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354))).map Grid.toRows)
private def box36653_4_gram332_run16 : Option (Grid 11) := box36653_4_gram332_run16Rows.map Grid.ofRows
private theorem box36653_4_gram332_run16_eq : (box36653_4_gram332_run8.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354)) = box36653_4_gram332_run16 := by decide +kernel

private def box36653_4_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run16.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a35440636453))).map Grid.toRows)
private def box36653_4_gram332_run24 : Option (Grid 11) := box36653_4_gram332_run24Rows.map Grid.ofRows
private theorem box36653_4_gram332_run24_eq : (box36653_4_gram332_run16.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a35440636453)) = box36653_4_gram332_run24 := by decide +kernel

private def box36653_4_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run24.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a8438521536143605254314380326031606530))).map Grid.toRows)
private def box36653_4_gram332_run32 : Option (Grid 11) := box36653_4_gram332_run32Rows.map Grid.ofRows
private theorem box36653_4_gram332_run32_eq : (box36653_4_gram332_run24.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a8438521536143605254314380326031606530)) = box36653_4_gram332_run32 := by decide +kernel

private def box36653_4_gram332_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run32.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385))).map Grid.toRows)
private def box36653_4_gram332_run40 : Option (Grid 11) := box36653_4_gram332_run40Rows.map Grid.ofRows
private theorem box36653_4_gram332_run40_eq : (box36653_4_gram332_run32.bind (run row36653Orientation.signs 8 0x653232616341653131605320612032a84385)) = box36653_4_gram332_run40 := by decide +kernel

private def box36653_4_gram332_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram332_run40.bind (run row36653Orientation.signs 1 0x6532))).map Grid.toRows)
private def box36653_4_gram332_run48 : Option (Grid 11) := box36653_4_gram332_run48Rows.map Grid.ofRows
private theorem box36653_4_gram332_run48_eq : (box36653_4_gram332_run40.bind (run row36653Orientation.signs 1 0x6532)) = box36653_4_gram332_run48 := by decide +kernel

private theorem box36653_4_gram332_run : box36653_4_gram328_right.bind (run row36653Orientation.signs 49 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a384408343805310a285608340834380318081308210) = box36653_4_gram332_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a384408343805310a285608340834380318081308210 box36653_4_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a38440834380 box36653_4_gram332_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354 box36653_4_gram332_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a35440636453 box36653_4_gram332_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x653232616341653131605320612032a8438521536143605254314380326031606530 box36653_4_gram332_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x653232616341653131605320612032a84385 box36653_4_gram332_run40_eq (box36653_4_gram332_run48_eq))))))

def box36653_4_gram332 : Tree 11 := .close 49 0x653232616341653131605320612032a84385215361436052543143803260316065305320612053a832856184a354406364536052543153606530532053a832a8a354654354314380541053a8a384408343805310a285608340834380318081308210
private theorem box36653_4_gram332_checked : box36653_4_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram328_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram332_run (by decide +kernel)

def box36653_4_gram328 : Tree 11 := .split 0 0x0 0 8 (170735203596235) box36653_4_gram329 box36653_4_gram332
private theorem box36653_4_gram328_checked : box36653_4_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram327_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram328_run box36653_4_gram328_left_eq box36653_4_gram328_right_eq box36653_4_gram329_checked box36653_4_gram332_checked

private def box36653_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram327_right.bind (run row36653Orientation.signs 3 0x405154a853a8))).map Grid.toRows)
private def box36653_4_gram333_run0 : Option (Grid 11) := box36653_4_gram333_run0Rows.map Grid.ofRows
private theorem box36653_4_gram333_run0_eq : (box36653_4_gram327_right.bind (run row36653Orientation.signs 3 0x405154a853a8)) = box36653_4_gram333_run0 := by decide +kernel

private theorem box36653_4_gram333_run : box36653_4_gram327_right.bind (run row36653Orientation.signs 3 0x405154a853a8) = box36653_4_gram333_run0 :=
  box36653_4_gram333_run0_eq

private def box36653_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram333_run0 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram333_left : Option (Grid 11) := box36653_4_gram333_leftRows.map Grid.ofRows
private theorem box36653_4_gram333_left_eq : splitChild? row36653Orientation.signs box36653_4_gram333_run0 0 0 0 8 (170735203596235) false = box36653_4_gram333_left := by decide +kernel

private def box36653_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram333_run0 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram333_right : Option (Grid 11) := box36653_4_gram333_rightRows.map Grid.ofRows
private theorem box36653_4_gram333_right_eq : splitChild? row36653Orientation.signs box36653_4_gram333_run0 0 0 0 8 (170735203596235) true = box36653_4_gram333_right := by decide +kernel

private def box36653_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram333_left.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a38440515480538054105310408343803180))).map Grid.toRows)
private def box36653_4_gram334_run0 : Option (Grid 11) := box36653_4_gram334_run0Rows.map Grid.ofRows
private theorem box36653_4_gram334_run0_eq : (box36653_4_gram333_left.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a38440515480538054105310408343803180)) = box36653_4_gram334_run0 := by decide +kernel

private def box36653_4_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram334_run0.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a384))).map Grid.toRows)
private def box36653_4_gram334_run8 : Option (Grid 11) := box36653_4_gram334_run8Rows.map Grid.ofRows
private theorem box36653_4_gram334_run8_eq : (box36653_4_gram334_run0.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a384)) = box36653_4_gram334_run8 := by decide +kernel

private def box36653_4_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram334_run8.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a3544083))).map Grid.toRows)
private def box36653_4_gram334_run16 : Option (Grid 11) := box36653_4_gram334_run16Rows.map Grid.ofRows
private theorem box36653_4_gram334_run16_eq : (box36653_4_gram334_run8.bind (run row36653Orientation.signs 8 0x504154a0548040855083543153a4a354a054a08354104385a3544083)) = box36653_4_gram334_run16 := by decide +kernel

private def box36653_4_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram334_run16.bind (run row36653Orientation.signs 6 0x504154a05480408550835431))).map Grid.toRows)
private def box36653_4_gram334_run24 : Option (Grid 11) := box36653_4_gram334_run24Rows.map Grid.ofRows
private theorem box36653_4_gram334_run24_eq : (box36653_4_gram334_run16.bind (run row36653Orientation.signs 6 0x504154a05480408550835431)) = box36653_4_gram334_run24 := by decide +kernel

private theorem box36653_4_gram334_run : box36653_4_gram333_left.bind (run row36653Orientation.signs 30 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a38440515480538054105310408343803180) = box36653_4_gram334_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a38440515480538054105310408343803180 box36653_4_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a384 box36653_4_gram334_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x504154a0548040855083543153a4a354a054a08354104385a3544083 box36653_4_gram334_run16_eq (box36653_4_gram334_run24_eq)))

def box36653_4_gram334 : Tree 11 := .close 30 0x504154a0548040855083543153a4a354a054a08354104385a35440834051548054104385408354104385a38440515480538054105310408343803180
private theorem box36653_4_gram334_checked : box36653_4_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram333_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram334_run (by decide +kernel)

private def box36653_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram333_right.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310a3846083408365824380318081308210))).map Grid.toRows)
private def box36653_4_gram335_run0 : Option (Grid 11) := box36653_4_gram335_run0Rows.map Grid.ofRows
private theorem box36653_4_gram335_run0_eq : (box36653_4_gram333_right.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310a3846083408365824380318081308210)) = box36653_4_gram335_run0 := by decide +kernel

private def box36653_4_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram335_run0.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310))).map Grid.toRows)
private def box36653_4_gram335_run8 : Option (Grid 11) := box36653_4_gram335_run8Rows.map Grid.ofRows
private theorem box36653_4_gram335_run8_eq : (box36653_4_gram335_run0.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310)) = box36653_4_gram335_run8 := by decide +kernel

private def box36653_4_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram335_run8.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184))).map Grid.toRows)
private def box36653_4_gram335_run16 : Option (Grid 11) := box36653_4_gram335_run16Rows.map Grid.ofRows
private theorem box36653_4_gram335_run16_eq : (box36653_4_gram335_run8.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a4508354636153654361435431438553a46184)) = box36653_4_gram335_run16 := by decide +kernel

private def box36653_4_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram335_run16.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a45083))).map Grid.toRows)
private def box36653_4_gram335_run24 : Option (Grid 11) := box36653_4_gram335_run24Rows.map Grid.ofRows
private theorem box36653_4_gram335_run24_eq : (box36653_4_gram335_run16.bind (run row36653Orientation.signs 8 0x504350626052405165315431316053a45083)) = box36653_4_gram335_run24 := by decide +kernel

private def box36653_4_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram335_run24.bind (run row36653Orientation.signs 1 0x5043))).map Grid.toRows)
private def box36653_4_gram335_run32 : Option (Grid 11) := box36653_4_gram335_run32Rows.map Grid.ofRows
private theorem box36653_4_gram335_run32_eq : (box36653_4_gram335_run24.bind (run row36653Orientation.signs 1 0x5043)) = box36653_4_gram335_run32 := by decide +kernel

private theorem box36653_4_gram335_run : box36653_4_gram333_right.bind (run row36653Orientation.signs 33 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310a3846083408365824380318081308210) = box36653_4_gram335_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310a3846083408365824380318081308210 box36653_4_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310 box36653_4_gram335_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x504350626052405165315431316053a4508354636153654361435431438553a46184 box36653_4_gram335_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504350626052405165315431316053a45083 box36653_4_gram335_run24_eq (box36653_4_gram335_run32_eq))))

def box36653_4_gram335 : Tree 11 := .close 33 0x504350626052405165315431316053a4508354636153654361435431438553a46184a3545380438053406430612054105310a3846083408365824380318081308210
private theorem box36653_4_gram335_checked : box36653_4_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram333_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram335_run (by decide +kernel)

def box36653_4_gram333 : Tree 11 := .split 3 0x405154a853a8 0 8 (170735203596235) box36653_4_gram334 box36653_4_gram335
private theorem box36653_4_gram333_checked : box36653_4_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram327_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram333_run box36653_4_gram333_left_eq box36653_4_gram333_right_eq box36653_4_gram334_checked box36653_4_gram335_checked

def box36653_4_gram327 : Tree 11 := .split 4 0x4083326060838130 5 8 (-42575925275775) box36653_4_gram328 box36653_4_gram333
private theorem box36653_4_gram327_checked : box36653_4_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram303_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram327_run box36653_4_gram327_left_eq box36653_4_gram327_right_eq box36653_4_gram328_checked box36653_4_gram333_checked

def box36653_4_gram303 : Tree 11 := .split 1 0x2150 0 8 (145103347932143) box36653_4_gram304 box36653_4_gram327
theorem box36653_4_gram303_checked : box36653_4_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram302_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram303_run box36653_4_gram303_left_eq box36653_4_gram303_right_eq box36653_4_gram304_checked box36653_4_gram327_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
