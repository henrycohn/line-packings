module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram339_run : box36653_8_gram338_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram338_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram338_left

private def box36653_8_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram338_left 0 0 0 5 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram339_left : Option (Grid 11) := box36653_8_gram339_leftRows.map Grid.ofRows
private theorem box36653_8_gram339_left_eq : splitChild? row36653Orientation.signs box36653_8_gram338_left 0 0 0 5 (147595126341609) false = box36653_8_gram339_left := by decide +kernel

private def box36653_8_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram338_left 0 0 0 5 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram339_right : Option (Grid 11) := box36653_8_gram339_rightRows.map Grid.ofRows
private theorem box36653_8_gram339_right_eq : splitChild? row36653Orientation.signs box36653_8_gram338_left 0 0 0 5 (147595126341609) true = box36653_8_gram339_right := by decide +kernel

private def box36653_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram339_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram340_run0 : Option (Grid 11) := box36653_8_gram340_run0Rows.map Grid.ofRows
private theorem box36653_8_gram340_run0_eq : (box36653_8_gram339_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram340_run0 := by decide +kernel

private theorem box36653_8_gram340_run : box36653_8_gram339_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram340_run0 :=
  box36653_8_gram340_run0_eq

private def box36653_8_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram340_run0 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram340_left : Option (Grid 11) := box36653_8_gram340_leftRows.map Grid.ofRows
private theorem box36653_8_gram340_left_eq : splitChild? row36653Orientation.signs box36653_8_gram340_run0 0 0 0 8 (147595126341609) false = box36653_8_gram340_left := by decide +kernel

private def box36653_8_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram340_run0 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram340_right : Option (Grid 11) := box36653_8_gram340_rightRows.map Grid.ofRows
private theorem box36653_8_gram340_right_eq : splitChild? row36653Orientation.signs box36653_8_gram340_run0 0 0 0 8 (147595126341609) true = box36653_8_gram340_right := by decide +kernel

private theorem box36653_8_gram341_run : box36653_8_gram340_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram340_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram340_left

private def box36653_8_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram340_left 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram341_left : Option (Grid 11) := box36653_8_gram341_leftRows.map Grid.ofRows
private theorem box36653_8_gram341_left_eq : splitChild? row36653Orientation.signs box36653_8_gram340_left 0 0 5 8 (-147595126341609) false = box36653_8_gram341_left := by decide +kernel

private def box36653_8_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram340_left 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram341_right : Option (Grid 11) := box36653_8_gram341_rightRows.map Grid.ofRows
private theorem box36653_8_gram341_right_eq : splitChild? row36653Orientation.signs box36653_8_gram340_left 0 0 5 8 (-147595126341609) true = box36653_8_gram341_right := by decide +kernel

private def box36653_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram341_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285a1546052821065a854a882a581a5))).map Grid.toRows)
private def box36653_8_gram342_run0 : Option (Grid 11) := box36653_8_gram342_run0Rows.map Grid.ofRows
private theorem box36653_8_gram342_run0_eq : (box36653_8_gram341_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285a1546052821065a854a882a581a5)) = box36653_8_gram342_run0 := by decide +kernel

private def box36653_8_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram342_run0.bind (run row36653Orientation.signs 3 0xa0523260a685))).map Grid.toRows)
private def box36653_8_gram342_run8 : Option (Grid 11) := box36653_8_gram342_run8Rows.map Grid.ofRows
private theorem box36653_8_gram342_run8_eq : (box36653_8_gram342_run0.bind (run row36653Orientation.signs 3 0xa0523260a685)) = box36653_8_gram342_run8 := by decide +kernel

private theorem box36653_8_gram342_run : box36653_8_gram341_left.bind (run row36653Orientation.signs 11 0xa0523260a685a285a1546052821065a854a882a581a5) = box36653_8_gram342_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa0523260a685a285a1546052821065a854a882a581a5 box36653_8_gram342_run0_eq (box36653_8_gram342_run8_eq)

private def box36653_8_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram342_run8 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram342_left : Option (Grid 11) := box36653_8_gram342_leftRows.map Grid.ofRows
private theorem box36653_8_gram342_left_eq : splitChild? row36653Orientation.signs box36653_8_gram342_run8 0 0 0 5 (122349429750258) false = box36653_8_gram342_left := by decide +kernel

private def box36653_8_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram342_run8 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram342_right : Option (Grid 11) := box36653_8_gram342_rightRows.map Grid.ofRows
private theorem box36653_8_gram342_right_eq : splitChild? row36653Orientation.signs box36653_8_gram342_run8 0 0 0 5 (122349429750258) true = box36653_8_gram342_right := by decide +kernel

private def box36653_8_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram342_left.bind (run row36653Orientation.signs 3 0x421040852150))).map Grid.toRows)
private def box36653_8_gram343_run0 : Option (Grid 11) := box36653_8_gram343_run0Rows.map Grid.ofRows
private theorem box36653_8_gram343_run0_eq : (box36653_8_gram342_left.bind (run row36653Orientation.signs 3 0x421040852150)) = box36653_8_gram343_run0 := by decide +kernel

private theorem box36653_8_gram343_run : box36653_8_gram342_left.bind (run row36653Orientation.signs 3 0x421040852150) = box36653_8_gram343_run0 :=
  box36653_8_gram343_run0_eq

private def box36653_8_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram343_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram343_left : Option (Grid 11) := box36653_8_gram343_leftRows.map Grid.ofRows
private theorem box36653_8_gram343_left_eq : splitChild? row36653Orientation.signs box36653_8_gram343_run0 0 0 0 8 (122349429750258) false = box36653_8_gram343_left := by decide +kernel

private def box36653_8_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram343_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram343_right : Option (Grid 11) := box36653_8_gram343_rightRows.map Grid.ofRows
private theorem box36653_8_gram343_right_eq : splitChild? row36653Orientation.signs box36653_8_gram343_run0 0 0 0 8 (122349429750258) true = box36653_8_gram343_right := by decide +kernel

private def box36653_8_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram343_left.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285a054a0528210a285a083438081508210))).map Grid.toRows)
private def box36653_8_gram344_run0 : Option (Grid 11) := box36653_8_gram344_run0Rows.map Grid.ofRows
private theorem box36653_8_gram344_run0_eq : (box36653_8_gram343_left.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285a054a0528210a285a083438081508210)) = box36653_8_gram344_run0 := by decide +kernel

private def box36653_8_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram344_run0.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285))).map Grid.toRows)
private def box36653_8_gram344_run8 : Option (Grid 11) := box36653_8_gram344_run8Rows.map Grid.ofRows
private theorem box36653_8_gram344_run8_eq : (box36653_8_gram344_run0.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285)) = box36653_8_gram344_run8 := by decide +kernel

private def box36653_8_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram344_run8.bind (run row36653Orientation.signs 6 0xa083a051a360a150a120a083))).map Grid.toRows)
private def box36653_8_gram344_run16 : Option (Grid 11) := box36653_8_gram344_run16Rows.map Grid.ofRows
private theorem box36653_8_gram344_run16_eq : (box36653_8_gram344_run8.bind (run row36653Orientation.signs 6 0xa083a051a360a150a120a083)) = box36653_8_gram344_run16 := by decide +kernel

private theorem box36653_8_gram344_run : box36653_8_gram343_left.bind (run row36653Orientation.signs 22 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285a054a0528210a285a083438081508210) = box36653_8_gram344_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285a054a0528210a285a083438081508210 box36653_8_gram344_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285 box36653_8_gram344_run8_eq (box36653_8_gram344_run16_eq))

def box36653_8_gram344 : Tree 11 := .close 22 0xa083a051a360a150a120a083a342428664a0a083a342428664a0a285a054a0528210a285a083438081508210
private theorem box36653_8_gram344_checked : box36653_8_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram343_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram344_run (by decide +kernel)

private def box36653_8_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram343_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a054a0526431438064506120a28540856184318081508210))).map Grid.toRows)
private def box36653_8_gram345_run0 : Option (Grid 11) := box36653_8_gram345_run0Rows.map Grid.ofRows
private theorem box36653_8_gram345_run0_eq : (box36653_8_gram343_right.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a054a0526431438064506120a28540856184318081508210)) = box36653_8_gram345_run0 := by decide +kernel

private def box36653_8_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram345_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a054a05264314380))).map Grid.toRows)
private def box36653_8_gram345_run8 : Option (Grid 11) := box36653_8_gram345_run8Rows.map Grid.ofRows
private theorem box36653_8_gram345_run8_eq : (box36653_8_gram345_run0.bind (run row36653Orientation.signs 8 0xa054a08354a0a360541040a5a083a3424286a054a05264314380)) = box36653_8_gram345_run8 := by decide +kernel

private def box36653_8_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram345_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410))).map Grid.toRows)
private def box36653_8_gram345_run16 : Option (Grid 11) := box36653_8_gram345_run16Rows.map Grid.ofRows
private theorem box36653_8_gram345_run16_eq : (box36653_8_gram345_run8.bind (run row36653Orientation.signs 5 0xa054a08354a0a3605410)) = box36653_8_gram345_run16 := by decide +kernel

private theorem box36653_8_gram345_run : box36653_8_gram343_right.bind (run row36653Orientation.signs 21 0xa054a08354a0a360541040a5a083a3424286a054a0526431438064506120a28540856184318081508210) = box36653_8_gram345_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa054a08354a0a360541040a5a083a3424286a054a0526431438064506120a28540856184318081508210 box36653_8_gram345_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa054a08354a0a360541040a5a083a3424286a054a05264314380 box36653_8_gram345_run8_eq (box36653_8_gram345_run16_eq))

def box36653_8_gram345 : Tree 11 := .close 21 0xa054a08354a0a360541040a5a083a3424286a054a0526431438064506120a28540856184318081508210
private theorem box36653_8_gram345_checked : box36653_8_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram345_run (by decide +kernel)

def box36653_8_gram343 : Tree 11 := .split 3 0x421040852150 0 8 (122349429750258) box36653_8_gram344 box36653_8_gram345
private theorem box36653_8_gram343_checked : box36653_8_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram343_run box36653_8_gram343_left_eq box36653_8_gram343_right_eq box36653_8_gram344_checked box36653_8_gram345_checked

private def box36653_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram342_right.bind (run row36653Orientation.signs 8 0x65206120408561846052405181502150))).map Grid.toRows)
private def box36653_8_gram346_run0 : Option (Grid 11) := box36653_8_gram346_run0Rows.map Grid.ofRows
private theorem box36653_8_gram346_run0_eq : (box36653_8_gram342_right.bind (run row36653Orientation.signs 8 0x65206120408561846052405181502150)) = box36653_8_gram346_run0 := by decide +kernel

private theorem box36653_8_gram346_run : box36653_8_gram342_right.bind (run row36653Orientation.signs 8 0x65206120408561846052405181502150) = box36653_8_gram346_run0 :=
  box36653_8_gram346_run0_eq

private def box36653_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram346_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram346_left : Option (Grid 11) := box36653_8_gram346_leftRows.map Grid.ofRows
private theorem box36653_8_gram346_left_eq : splitChild? row36653Orientation.signs box36653_8_gram346_run0 0 0 0 8 (122349429750258) false = box36653_8_gram346_left := by decide +kernel

private def box36653_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram346_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram346_right : Option (Grid 11) := box36653_8_gram346_rightRows.map Grid.ofRows
private theorem box36653_8_gram346_right_eq : splitChild? row36653Orientation.signs box36653_8_gram346_run0 0 0 0 8 (122349429750258) true = box36653_8_gram346_right := by decide +kernel

private def box36653_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram346_left.bind (run row36653Orientation.signs 8 0x40a5a083a360a34054104086a054a08364315480438031808150))).map Grid.toRows)
private def box36653_8_gram347_run0 : Option (Grid 11) := box36653_8_gram347_run0Rows.map Grid.ofRows
private theorem box36653_8_gram347_run0_eq : (box36653_8_gram346_left.bind (run row36653Orientation.signs 8 0x40a5a083a360a34054104086a054a08364315480438031808150)) = box36653_8_gram347_run0 := by decide +kernel

private def box36653_8_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram347_run0.bind (run row36653Orientation.signs 5 0x40a5a083a360a3405410))).map Grid.toRows)
private def box36653_8_gram347_run8 : Option (Grid 11) := box36653_8_gram347_run8Rows.map Grid.ofRows
private theorem box36653_8_gram347_run8_eq : (box36653_8_gram347_run0.bind (run row36653Orientation.signs 5 0x40a5a083a360a3405410)) = box36653_8_gram347_run8 := by decide +kernel

private theorem box36653_8_gram347_run : box36653_8_gram346_left.bind (run row36653Orientation.signs 13 0x40a5a083a360a34054104086a054a08364315480438031808150) = box36653_8_gram347_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40a5a083a360a34054104086a054a08364315480438031808150 box36653_8_gram347_run0_eq (box36653_8_gram347_run8_eq)

def box36653_8_gram347 : Tree 11 := .close 13 0x40a5a083a360a34054104086a054a08364315480438031808150
private theorem box36653_8_gram347_checked : box36653_8_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram347_run (by decide +kernel)

private def box36653_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram346_right.bind (run row36653Orientation.signs 8 0x546065205410408660526431658043803180))).map Grid.toRows)
private def box36653_8_gram348_run0 : Option (Grid 11) := box36653_8_gram348_run0Rows.map Grid.ofRows
private theorem box36653_8_gram348_run0_eq : (box36653_8_gram346_right.bind (run row36653Orientation.signs 8 0x546065205410408660526431658043803180)) = box36653_8_gram348_run0 := by decide +kernel

private def box36653_8_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram348_run0.bind (run row36653Orientation.signs 1 0x5460))).map Grid.toRows)
private def box36653_8_gram348_run8 : Option (Grid 11) := box36653_8_gram348_run8Rows.map Grid.ofRows
private theorem box36653_8_gram348_run8_eq : (box36653_8_gram348_run0.bind (run row36653Orientation.signs 1 0x5460)) = box36653_8_gram348_run8 := by decide +kernel

private theorem box36653_8_gram348_run : box36653_8_gram346_right.bind (run row36653Orientation.signs 9 0x546065205410408660526431658043803180) = box36653_8_gram348_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x546065205410408660526431658043803180 box36653_8_gram348_run0_eq (box36653_8_gram348_run8_eq)

def box36653_8_gram348 : Tree 11 := .close 9 0x546065205410408660526431658043803180
private theorem box36653_8_gram348_checked : box36653_8_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram346_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram348_run (by decide +kernel)

def box36653_8_gram346 : Tree 11 := .split 8 0x65206120408561846052405181502150 0 8 (122349429750258) box36653_8_gram347 box36653_8_gram348
private theorem box36653_8_gram346_checked : box36653_8_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram342_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram346_run box36653_8_gram346_left_eq box36653_8_gram346_right_eq box36653_8_gram347_checked box36653_8_gram348_checked

def box36653_8_gram342 : Tree 11 := .split 11 0xa0523260a685a285a1546052821065a854a882a581a5 0 5 (122349429750258) box36653_8_gram343 box36653_8_gram346
private theorem box36653_8_gram342_checked : box36653_8_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram341_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram342_run box36653_8_gram342_left_eq box36653_8_gram342_right_eq box36653_8_gram343_checked box36653_8_gram346_checked

private theorem box36653_8_gram349_run : box36653_8_gram341_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram341_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram341_right

private def box36653_8_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram341_right 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram349_left : Option (Grid 11) := box36653_8_gram349_leftRows.map Grid.ofRows
private theorem box36653_8_gram349_left_eq : splitChild? row36653Orientation.signs box36653_8_gram341_right 0 0 0 5 (122349429750258) false = box36653_8_gram349_left := by decide +kernel

private def box36653_8_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram341_right 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram349_right : Option (Grid 11) := box36653_8_gram349_rightRows.map Grid.ofRows
private theorem box36653_8_gram349_right_eq : splitChild? row36653Orientation.signs box36653_8_gram341_right 0 0 0 5 (122349429750258) true = box36653_8_gram349_right := by decide +kernel

private def box36653_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram349_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram350_run0 : Option (Grid 11) := box36653_8_gram350_run0Rows.map Grid.ofRows
private theorem box36653_8_gram350_run0_eq : (box36653_8_gram349_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram350_run0 := by decide +kernel

private theorem box36653_8_gram350_run : box36653_8_gram349_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram350_run0 :=
  box36653_8_gram350_run0_eq

private def box36653_8_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram350_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram350_left : Option (Grid 11) := box36653_8_gram350_leftRows.map Grid.ofRows
private theorem box36653_8_gram350_left_eq : splitChild? row36653Orientation.signs box36653_8_gram350_run0 0 0 0 8 (122349429750258) false = box36653_8_gram350_left := by decide +kernel

private def box36653_8_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram350_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram350_right : Option (Grid 11) := box36653_8_gram350_rightRows.map Grid.ofRows
private theorem box36653_8_gram350_right_eq : splitChild? row36653Orientation.signs box36653_8_gram350_run0 0 0 0 8 (122349429750258) true = box36653_8_gram350_right := by decide +kernel

private def box36653_8_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram350_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_8_gram351_run0 : Option (Grid 11) := box36653_8_gram351_run0Rows.map Grid.ofRows
private theorem box36653_8_gram351_run0_eq : (box36653_8_gram350_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_8_gram351_run0 := by decide +kernel

private theorem box36653_8_gram351_run : box36653_8_gram350_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_8_gram351_run0 :=
  box36653_8_gram351_run0_eq

private def box36653_8_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram351_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram351_left : Option (Grid 11) := box36653_8_gram351_leftRows.map Grid.ofRows
private theorem box36653_8_gram351_left_eq : splitChild? row36653Orientation.signs box36653_8_gram351_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram351_left := by decide +kernel

private def box36653_8_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram351_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram351_right : Option (Grid 11) := box36653_8_gram351_rightRows.map Grid.ofRows
private theorem box36653_8_gram351_right_eq : splitChild? row36653Orientation.signs box36653_8_gram351_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram351_right := by decide +kernel

private def box36653_8_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram351_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_8_gram352_run0 : Option (Grid 11) := box36653_8_gram352_run0Rows.map Grid.ofRows
private theorem box36653_8_gram352_run0_eq : (box36653_8_gram351_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_8_gram352_run0 := by decide +kernel

private theorem box36653_8_gram352_run : box36653_8_gram351_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_8_gram352_run0 :=
  box36653_8_gram352_run0_eq

private def box36653_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram352_run0 0 0 0 5 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram352_left : Option (Grid 11) := box36653_8_gram352_leftRows.map Grid.ofRows
private theorem box36653_8_gram352_left_eq : splitChild? row36653Orientation.signs box36653_8_gram352_run0 0 0 0 5 (109726581454583) false = box36653_8_gram352_left := by decide +kernel

private def box36653_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram352_run0 0 0 0 5 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram352_right : Option (Grid 11) := box36653_8_gram352_rightRows.map Grid.ofRows
private theorem box36653_8_gram352_right_eq : splitChild? row36653Orientation.signs box36653_8_gram352_run0 0 0 0 5 (109726581454583) true = box36653_8_gram352_right := by decide +kernel

private def box36653_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram352_left.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_8_gram353_run0 : Option (Grid 11) := box36653_8_gram353_run0Rows.map Grid.ofRows
private theorem box36653_8_gram353_run0_eq : (box36653_8_gram352_left.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150)) = box36653_8_gram353_run0 := by decide +kernel

private theorem box36653_8_gram353_run : box36653_8_gram352_left.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150) = box36653_8_gram353_run0 :=
  box36653_8_gram353_run0_eq

def box36653_8_gram353 : Tree 11 := .close 8 0xa85080a5a085a083a321318081502150
private theorem box36653_8_gram353_checked : box36653_8_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram352_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram353_run (by decide +kernel)

private def box36653_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram352_right.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150))).map Grid.toRows)
private def box36653_8_gram354_run0 : Option (Grid 11) := box36653_8_gram354_run0Rows.map Grid.ofRows
private theorem box36653_8_gram354_run0_eq : (box36653_8_gram352_right.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150)) = box36653_8_gram354_run0 := by decide +kernel

private theorem box36653_8_gram354_run : box36653_8_gram352_right.bind (run row36653Orientation.signs 8 0xa85080a5a085a083a321318081502150) = box36653_8_gram354_run0 :=
  box36653_8_gram354_run0_eq

def box36653_8_gram354 : Tree 11 := .close 8 0xa85080a5a085a083a321318081502150
private theorem box36653_8_gram354_checked : box36653_8_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram352_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram354_run (by decide +kernel)

def box36653_8_gram352 : Tree 11 := .split 4 0xa052a28582108150 0 5 (109726581454583) box36653_8_gram353 box36653_8_gram354
private theorem box36653_8_gram352_checked : box36653_8_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram351_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram352_run box36653_8_gram352_left_eq box36653_8_gram352_right_eq box36653_8_gram353_checked box36653_8_gram354_checked

private def box36653_8_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram351_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_8_gram355_run0 : Option (Grid 11) := box36653_8_gram355_run0Rows.map Grid.ofRows
private theorem box36653_8_gram355_run0_eq : (box36653_8_gram351_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_8_gram355_run0 := by decide +kernel

private theorem box36653_8_gram355_run : box36653_8_gram351_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_8_gram355_run0 :=
  box36653_8_gram355_run0_eq

private def box36653_8_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram355_run0 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram355_left : Option (Grid 11) := box36653_8_gram355_leftRows.map Grid.ofRows
private theorem box36653_8_gram355_left_eq : splitChild? row36653Orientation.signs box36653_8_gram355_run0 0 0 5 8 (-109726581454584) false = box36653_8_gram355_left := by decide +kernel

private def box36653_8_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram355_run0 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram355_right : Option (Grid 11) := box36653_8_gram355_rightRows.map Grid.ofRows
private theorem box36653_8_gram355_right_eq : splitChild? row36653Orientation.signs box36653_8_gram355_run0 0 0 5 8 (-109726581454584) true = box36653_8_gram355_right := by decide +kernel

private def box36653_8_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram355_left.bind (run row36653Orientation.signs 8 0xa13232a132a0a380a180a285a08531808150))).map Grid.toRows)
private def box36653_8_gram356_run0 : Option (Grid 11) := box36653_8_gram356_run0Rows.map Grid.ofRows
private theorem box36653_8_gram356_run0_eq : (box36653_8_gram355_left.bind (run row36653Orientation.signs 8 0xa13232a132a0a380a180a285a08531808150)) = box36653_8_gram356_run0 := by decide +kernel

private def box36653_8_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram356_run0.bind (run row36653Orientation.signs 1 0xa132))).map Grid.toRows)
private def box36653_8_gram356_run8 : Option (Grid 11) := box36653_8_gram356_run8Rows.map Grid.ofRows
private theorem box36653_8_gram356_run8_eq : (box36653_8_gram356_run0.bind (run row36653Orientation.signs 1 0xa132)) = box36653_8_gram356_run8 := by decide +kernel

private theorem box36653_8_gram356_run : box36653_8_gram355_left.bind (run row36653Orientation.signs 9 0xa13232a132a0a380a180a285a08531808150) = box36653_8_gram356_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa13232a132a0a380a180a285a08531808150 box36653_8_gram356_run0_eq (box36653_8_gram356_run8_eq)

def box36653_8_gram356 : Tree 11 := .close 9 0xa13232a132a0a380a180a285a08531808150
private theorem box36653_8_gram356_checked : box36653_8_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram355_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram356_run (by decide +kernel)

private def box36653_8_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram355_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a180a08531808150))).map Grid.toRows)
private def box36653_8_gram357_run0 : Option (Grid 11) := box36653_8_gram357_run0Rows.map Grid.ofRows
private theorem box36653_8_gram357_run0_eq : (box36653_8_gram355_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a180a08531808150)) = box36653_8_gram357_run0 := by decide +kernel

private def box36653_8_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram357_run0.bind (run row36653Orientation.signs 1 0xa132))).map Grid.toRows)
private def box36653_8_gram357_run8 : Option (Grid 11) := box36653_8_gram357_run8Rows.map Grid.ofRows
private theorem box36653_8_gram357_run8_eq : (box36653_8_gram357_run0.bind (run row36653Orientation.signs 1 0xa132)) = box36653_8_gram357_run8 := by decide +kernel

private theorem box36653_8_gram357_run : box36653_8_gram355_right.bind (run row36653Orientation.signs 9 0xa13232a1a23132a0a380a180a08531808150) = box36653_8_gram357_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa13232a1a23132a0a380a180a08531808150 box36653_8_gram357_run0_eq (box36653_8_gram357_run8_eq)

def box36653_8_gram357 : Tree 11 := .close 9 0xa13232a1a23132a0a380a180a08531808150
private theorem box36653_8_gram357_checked : box36653_8_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram355_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram357_run (by decide +kernel)

def box36653_8_gram355 : Tree 11 := .split 2 0xa052a285 5 8 (-109726581454584) box36653_8_gram356 box36653_8_gram357
private theorem box36653_8_gram355_checked : box36653_8_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram351_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram355_run box36653_8_gram355_left_eq box36653_8_gram355_right_eq box36653_8_gram356_checked box36653_8_gram357_checked

def box36653_8_gram351 : Tree 11 := .split 3 0x8210a0838150 5 8 (-122349429750259) box36653_8_gram352 box36653_8_gram355
private theorem box36653_8_gram351_checked : box36653_8_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram350_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram351_run box36653_8_gram351_left_eq box36653_8_gram351_right_eq box36653_8_gram352_checked box36653_8_gram355_checked

private def box36653_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram350_right.bind (run row36653Orientation.signs 4 0x3260421060834083))).map Grid.toRows)
private def box36653_8_gram358_run0 : Option (Grid 11) := box36653_8_gram358_run0Rows.map Grid.ofRows
private theorem box36653_8_gram358_run0_eq : (box36653_8_gram350_right.bind (run row36653Orientation.signs 4 0x3260421060834083)) = box36653_8_gram358_run0 := by decide +kernel

private theorem box36653_8_gram358_run : box36653_8_gram350_right.bind (run row36653Orientation.signs 4 0x3260421060834083) = box36653_8_gram358_run0 :=
  box36653_8_gram358_run0_eq

private def box36653_8_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram358_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram358_left : Option (Grid 11) := box36653_8_gram358_leftRows.map Grid.ofRows
private theorem box36653_8_gram358_left_eq : splitChild? row36653Orientation.signs box36653_8_gram358_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram358_left := by decide +kernel

private def box36653_8_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram358_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram358_right : Option (Grid 11) := box36653_8_gram358_rightRows.map Grid.ofRows
private theorem box36653_8_gram358_right_eq : splitChild? row36653Orientation.signs box36653_8_gram358_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram358_right := by decide +kernel

private def box36653_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram358_left.bind (run row36653Orientation.signs 7 0x5360605265825310821031808150))).map Grid.toRows)
private def box36653_8_gram359_run0 : Option (Grid 11) := box36653_8_gram359_run0Rows.map Grid.ofRows
private theorem box36653_8_gram359_run0_eq : (box36653_8_gram358_left.bind (run row36653Orientation.signs 7 0x5360605265825310821031808150)) = box36653_8_gram359_run0 := by decide +kernel

private theorem box36653_8_gram359_run : box36653_8_gram358_left.bind (run row36653Orientation.signs 7 0x5360605265825310821031808150) = box36653_8_gram359_run0 :=
  box36653_8_gram359_run0_eq

private def box36653_8_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram359_run0 0 0 0 8 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram359_left : Option (Grid 11) := box36653_8_gram359_leftRows.map Grid.ofRows
private theorem box36653_8_gram359_left_eq : splitChild? row36653Orientation.signs box36653_8_gram359_run0 0 0 0 8 (134972278045933) false = box36653_8_gram359_left := by decide +kernel

private def box36653_8_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram359_run0 0 0 0 8 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram359_right : Option (Grid 11) := box36653_8_gram359_rightRows.map Grid.ofRows
private theorem box36653_8_gram359_right_eq : splitChild? row36653Orientation.signs box36653_8_gram359_run0 0 0 0 8 (134972278045933) true = box36653_8_gram359_right := by decide +kernel

private def box36653_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram359_left.bind (run row36653Orientation.signs 8 0x53a8a3424286a2856483538043808250))).map Grid.toRows)
private def box36653_8_gram360_run0 : Option (Grid 11) := box36653_8_gram360_run0Rows.map Grid.ofRows
private theorem box36653_8_gram360_run0_eq : (box36653_8_gram359_left.bind (run row36653Orientation.signs 8 0x53a8a3424286a2856483538043808250)) = box36653_8_gram360_run0 := by decide +kernel

private theorem box36653_8_gram360_run : box36653_8_gram359_left.bind (run row36653Orientation.signs 8 0x53a8a3424286a2856483538043808250) = box36653_8_gram360_run0 :=
  box36653_8_gram360_run0_eq

def box36653_8_gram360 : Tree 11 := .close 8 0x53a8a3424286a2856483538043808250
private theorem box36653_8_gram360_checked : box36653_8_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram359_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram360_run (by decide +kernel)

private def box36653_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram359_right.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543143803260821053a84085a384438031808150))).map Grid.toRows)
private def box36653_8_gram361_run0 : Option (Grid 11) := box36653_8_gram361_run0Rows.map Grid.ofRows
private theorem box36653_8_gram361_run0_eq : (box36653_8_gram359_right.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543143803260821053a84085a384438031808150)) = box36653_8_gram361_run0 := by decide +kernel

private def box36653_8_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram361_run0.bind (run row36653Orientation.signs 7 0x532053a832a8a285a35454314380))).map Grid.toRows)
private def box36653_8_gram361_run8 : Option (Grid 11) := box36653_8_gram361_run8Rows.map Grid.ofRows
private theorem box36653_8_gram361_run8_eq : (box36653_8_gram361_run0.bind (run row36653Orientation.signs 7 0x532053a832a8a285a35454314380)) = box36653_8_gram361_run8 := by decide +kernel

private theorem box36653_8_gram361_run : box36653_8_gram359_right.bind (run row36653Orientation.signs 15 0x532053a832a8a285a354543143803260821053a84085a384438031808150) = box36653_8_gram361_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x532053a832a8a285a354543143803260821053a84085a384438031808150 box36653_8_gram361_run0_eq (box36653_8_gram361_run8_eq)

def box36653_8_gram361 : Tree 11 := .close 15 0x532053a832a8a285a354543143803260821053a84085a384438031808150
private theorem box36653_8_gram361_checked : box36653_8_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram359_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram361_run (by decide +kernel)

def box36653_8_gram359 : Tree 11 := .split 7 0x5360605265825310821031808150 0 8 (134972278045933) box36653_8_gram360 box36653_8_gram361
private theorem box36653_8_gram359_checked : box36653_8_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram358_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram359_run box36653_8_gram359_left_eq box36653_8_gram359_right_eq box36653_8_gram360_checked box36653_8_gram361_checked

private def box36653_8_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram358_right.bind (run row36653Orientation.signs 7 0x4286a2855310821053a831808150))).map Grid.toRows)
private def box36653_8_gram362_run0 : Option (Grid 11) := box36653_8_gram362_run0Rows.map Grid.ofRows
private theorem box36653_8_gram362_run0_eq : (box36653_8_gram358_right.bind (run row36653Orientation.signs 7 0x4286a2855310821053a831808150)) = box36653_8_gram362_run0 := by decide +kernel

private theorem box36653_8_gram362_run : box36653_8_gram358_right.bind (run row36653Orientation.signs 7 0x4286a2855310821053a831808150) = box36653_8_gram362_run0 :=
  box36653_8_gram362_run0_eq

private def box36653_8_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram362_run0 0 0 0 8 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram362_left : Option (Grid 11) := box36653_8_gram362_leftRows.map Grid.ofRows
private theorem box36653_8_gram362_left_eq : splitChild? row36653Orientation.signs box36653_8_gram362_run0 0 0 0 8 (134972278045933) false = box36653_8_gram362_left := by decide +kernel

private def box36653_8_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram362_run0 0 0 0 8 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram362_right : Option (Grid 11) := box36653_8_gram362_rightRows.map Grid.ofRows
private theorem box36653_8_gram362_right_eq : splitChild? row36653Orientation.signs box36653_8_gram362_run0 0 0 0 8 (134972278045933) true = box36653_8_gram362_right := by decide +kernel

private def box36653_8_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram362_left.bind (run row36653Orientation.signs 6 0x853053a85083a34253804380))).map Grid.toRows)
private def box36653_8_gram363_run0 : Option (Grid 11) := box36653_8_gram363_run0Rows.map Grid.ofRows
private theorem box36653_8_gram363_run0_eq : (box36653_8_gram362_left.bind (run row36653Orientation.signs 6 0x853053a85083a34253804380)) = box36653_8_gram363_run0 := by decide +kernel

private theorem box36653_8_gram363_run : box36653_8_gram362_left.bind (run row36653Orientation.signs 6 0x853053a85083a34253804380) = box36653_8_gram363_run0 :=
  box36653_8_gram363_run0_eq

def box36653_8_gram363 : Tree 11 := .close 6 0x853053a85083a34253804380
private theorem box36653_8_gram363_checked : box36653_8_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram362_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram363_run (by decide +kernel)

private def box36653_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram362_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180))).map Grid.toRows)
private def box36653_8_gram364_run0 : Option (Grid 11) := box36653_8_gram364_run0Rows.map Grid.ofRows
private theorem box36653_8_gram364_run0_eq : (box36653_8_gram362_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180)) = box36653_8_gram364_run0 := by decide +kernel

private theorem box36653_8_gram364_run : box36653_8_gram362_right.bind (run row36653Orientation.signs 7 0x80535380531053a8a34243803180) = box36653_8_gram364_run0 :=
  box36653_8_gram364_run0_eq

def box36653_8_gram364 : Tree 11 := .close 7 0x80535380531053a8a34243803180
private theorem box36653_8_gram364_checked : box36653_8_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram362_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram364_run (by decide +kernel)

def box36653_8_gram362 : Tree 11 := .split 7 0x4286a2855310821053a831808150 0 8 (134972278045933) box36653_8_gram363 box36653_8_gram364
private theorem box36653_8_gram362_checked : box36653_8_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram358_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram362_run box36653_8_gram362_left_eq box36653_8_gram362_right_eq box36653_8_gram363_checked box36653_8_gram364_checked

def box36653_8_gram358 : Tree 11 := .split 4 0x3260421060834083 5 8 (-122349429750259) box36653_8_gram359 box36653_8_gram362
private theorem box36653_8_gram358_checked : box36653_8_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram350_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram358_run box36653_8_gram358_left_eq box36653_8_gram358_right_eq box36653_8_gram359_checked box36653_8_gram362_checked

def box36653_8_gram350 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram351 box36653_8_gram358
private theorem box36653_8_gram350_checked : box36653_8_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram349_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram350_run box36653_8_gram350_left_eq box36653_8_gram350_right_eq box36653_8_gram351_checked box36653_8_gram358_checked

private def box36653_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram349_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram365_run0 : Option (Grid 11) := box36653_8_gram365_run0Rows.map Grid.ofRows
private theorem box36653_8_gram365_run0_eq : (box36653_8_gram349_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram365_run0 := by decide +kernel

private theorem box36653_8_gram365_run : box36653_8_gram349_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram365_run0 :=
  box36653_8_gram365_run0_eq

private def box36653_8_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram365_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram365_left : Option (Grid 11) := box36653_8_gram365_leftRows.map Grid.ofRows
private theorem box36653_8_gram365_left_eq : splitChild? row36653Orientation.signs box36653_8_gram365_run0 0 0 0 8 (122349429750258) false = box36653_8_gram365_left := by decide +kernel

private def box36653_8_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram365_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram365_right : Option (Grid 11) := box36653_8_gram365_rightRows.map Grid.ofRows
private theorem box36653_8_gram365_right_eq : splitChild? row36653Orientation.signs box36653_8_gram365_run0 0 0 0 8 (122349429750258) true = box36653_8_gram365_right := by decide +kernel

private def box36653_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram365_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_8_gram366_run0 : Option (Grid 11) := box36653_8_gram366_run0Rows.map Grid.ofRows
private theorem box36653_8_gram366_run0_eq : (box36653_8_gram365_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_8_gram366_run0 := by decide +kernel

private theorem box36653_8_gram366_run : box36653_8_gram365_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_8_gram366_run0 :=
  box36653_8_gram366_run0_eq

private def box36653_8_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram366_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram366_left : Option (Grid 11) := box36653_8_gram366_leftRows.map Grid.ofRows
private theorem box36653_8_gram366_left_eq : splitChild? row36653Orientation.signs box36653_8_gram366_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram366_left := by decide +kernel

private def box36653_8_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram366_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram366_right : Option (Grid 11) := box36653_8_gram366_rightRows.map Grid.ofRows
private theorem box36653_8_gram366_right_eq : splitChild? row36653Orientation.signs box36653_8_gram366_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram366_right := by decide +kernel

private def box36653_8_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram366_left.bind (run row36653Orientation.signs 8 0x64a06184a083a05232606120a685a285a384605265a88150))).map Grid.toRows)
private def box36653_8_gram367_run0 : Option (Grid 11) := box36653_8_gram367_run0Rows.map Grid.ofRows
private theorem box36653_8_gram367_run0_eq : (box36653_8_gram366_left.bind (run row36653Orientation.signs 8 0x64a06184a083a05232606120a685a285a384605265a88150)) = box36653_8_gram367_run0 := by decide +kernel

private def box36653_8_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram367_run0.bind (run row36653Orientation.signs 4 0x64a06184a083a052))).map Grid.toRows)
private def box36653_8_gram367_run8 : Option (Grid 11) := box36653_8_gram367_run8Rows.map Grid.ofRows
private theorem box36653_8_gram367_run8_eq : (box36653_8_gram367_run0.bind (run row36653Orientation.signs 4 0x64a06184a083a052)) = box36653_8_gram367_run8 := by decide +kernel

private theorem box36653_8_gram367_run : box36653_8_gram366_left.bind (run row36653Orientation.signs 12 0x64a06184a083a05232606120a685a285a384605265a88150) = box36653_8_gram367_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a06184a083a05232606120a685a285a384605265a88150 box36653_8_gram367_run0_eq (box36653_8_gram367_run8_eq)

private def box36653_8_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram367_run8 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram367_left : Option (Grid 11) := box36653_8_gram367_leftRows.map Grid.ofRows
private theorem box36653_8_gram367_left_eq : splitChild? row36653Orientation.signs box36653_8_gram367_run8 0 0 0 5 (134972278045933) false = box36653_8_gram367_left := by decide +kernel

private def box36653_8_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram367_run8 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram367_right : Option (Grid 11) := box36653_8_gram367_rightRows.map Grid.ofRows
private theorem box36653_8_gram367_right_eq : splitChild? row36653Orientation.signs box36653_8_gram367_run8 0 0 0 5 (134972278045933) true = box36653_8_gram367_right := by decide +kernel

private def box36653_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram367_left.bind (run row36653Orientation.signs 8 0x532132503150532053a8a3424380421032104286a285408564313180825081502150))).map Grid.toRows)
private def box36653_8_gram368_run0 : Option (Grid 11) := box36653_8_gram368_run0Rows.map Grid.ofRows
private theorem box36653_8_gram368_run0_eq : (box36653_8_gram367_left.bind (run row36653Orientation.signs 8 0x532132503150532053a8a3424380421032104286a285408564313180825081502150)) = box36653_8_gram368_run0 := by decide +kernel

private def box36653_8_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram368_run0.bind (run row36653Orientation.signs 8 0x532132503150532053a8a342438042103210))).map Grid.toRows)
private def box36653_8_gram368_run8 : Option (Grid 11) := box36653_8_gram368_run8Rows.map Grid.ofRows
private theorem box36653_8_gram368_run8_eq : (box36653_8_gram368_run0.bind (run row36653Orientation.signs 8 0x532132503150532053a8a342438042103210)) = box36653_8_gram368_run8 := by decide +kernel

private def box36653_8_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram368_run8.bind (run row36653Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36653_8_gram368_run16 : Option (Grid 11) := box36653_8_gram368_run16Rows.map Grid.ofRows
private theorem box36653_8_gram368_run16_eq : (box36653_8_gram368_run8.bind (run row36653Orientation.signs 1 0x5321)) = box36653_8_gram368_run16 := by decide +kernel

private theorem box36653_8_gram368_run : box36653_8_gram367_left.bind (run row36653Orientation.signs 17 0x532132503150532053a8a3424380421032104286a285408564313180825081502150) = box36653_8_gram368_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x532132503150532053a8a3424380421032104286a285408564313180825081502150 box36653_8_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x532132503150532053a8a342438042103210 box36653_8_gram368_run8_eq (box36653_8_gram368_run16_eq))

def box36653_8_gram368 : Tree 11 := .close 17 0x532132503150532053a8a3424380421032104286a285408564313180825081502150
private theorem box36653_8_gram368_checked : box36653_8_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram367_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram368_run (by decide +kernel)

private def box36653_8_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram367_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360a3405320a6854085a054605240516580548031806520))).map Grid.toRows)
private def box36653_8_gram369_run0 : Option (Grid 11) := box36653_8_gram369_run0Rows.map Grid.ofRows
private theorem box36653_8_gram369_run0_eq : (box36653_8_gram367_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360a3405320a6854085a054605240516580548031806520)) = box36653_8_gram369_run0 := by decide +kernel

private def box36653_8_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram369_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360a3405320a685))).map Grid.toRows)
private def box36653_8_gram369_run8 : Option (Grid 11) := box36653_8_gram369_run8Rows.map Grid.ofRows
private theorem box36653_8_gram369_run8_eq : (box36653_8_gram369_run0.bind (run row36653Orientation.signs 8 0x53213250315053a8a3605360a3405320a685)) = box36653_8_gram369_run8 := by decide +kernel

private def box36653_8_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram369_run8.bind (run row36653Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36653_8_gram369_run16 : Option (Grid 11) := box36653_8_gram369_run16Rows.map Grid.ofRows
private theorem box36653_8_gram369_run16_eq : (box36653_8_gram369_run8.bind (run row36653Orientation.signs 1 0x5321)) = box36653_8_gram369_run16 := by decide +kernel

private theorem box36653_8_gram369_run : box36653_8_gram367_right.bind (run row36653Orientation.signs 17 0x53213250315053a8a3605360a3405320a6854085a054605240516580548031806520) = box36653_8_gram369_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53213250315053a8a3605360a3405320a6854085a054605240516580548031806520 box36653_8_gram369_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53213250315053a8a3605360a3405320a685 box36653_8_gram369_run8_eq (box36653_8_gram369_run16_eq))

def box36653_8_gram369 : Tree 11 := .close 17 0x53213250315053a8a3605360a3405320a6854085a054605240516580548031806520
private theorem box36653_8_gram369_checked : box36653_8_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram367_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram369_run (by decide +kernel)

def box36653_8_gram367 : Tree 11 := .split 12 0x64a06184a083a05232606120a685a285a384605265a88150 0 5 (134972278045933) box36653_8_gram368 box36653_8_gram369
private theorem box36653_8_gram367_checked : box36653_8_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram366_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram367_run box36653_8_gram367_left_eq box36653_8_gram367_right_eq box36653_8_gram368_checked box36653_8_gram369_checked

private def box36653_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram366_right.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_8_gram370_run0 : Option (Grid 11) := box36653_8_gram370_run0Rows.map Grid.ofRows
private theorem box36653_8_gram370_run0_eq : (box36653_8_gram366_right.bind (run row36653Orientation.signs 1 0x4251)) = box36653_8_gram370_run0 := by decide +kernel

private theorem box36653_8_gram370_run : box36653_8_gram366_right.bind (run row36653Orientation.signs 1 0x4251) = box36653_8_gram370_run0 :=
  box36653_8_gram370_run0_eq

private def box36653_8_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram370_run0 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram370_left : Option (Grid 11) := box36653_8_gram370_leftRows.map Grid.ofRows
private theorem box36653_8_gram370_left_eq : splitChild? row36653Orientation.signs box36653_8_gram370_run0 0 0 0 5 (134972278045933) false = box36653_8_gram370_left := by decide +kernel

private def box36653_8_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram370_run0 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram370_right : Option (Grid 11) := box36653_8_gram370_rightRows.map Grid.ofRows
private theorem box36653_8_gram370_right_eq : splitChild? row36653Orientation.signs box36653_8_gram370_run0 0 0 0 5 (134972278045933) true = box36653_8_gram370_right := by decide +kernel

private def box36653_8_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram370_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3424231428664a8a685a285658253805320821032103180825081502150))).map Grid.toRows)
private def box36653_8_gram371_run0 : Option (Grid 11) := box36653_8_gram371_run0Rows.map Grid.ofRows
private theorem box36653_8_gram371_run0_eq : (box36653_8_gram370_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3424231428664a8a685a285658253805320821032103180825081502150)) = box36653_8_gram371_run0 := by decide +kernel

private def box36653_8_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram371_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a3424231428664a8a685a2856582))).map Grid.toRows)
private def box36653_8_gram371_run8 : Option (Grid 11) := box36653_8_gram371_run8Rows.map Grid.ofRows
private theorem box36653_8_gram371_run8_eq : (box36653_8_gram371_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a3424231428664a8a685a2856582)) = box36653_8_gram371_run8 := by decide +kernel

private def box36653_8_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram371_run8.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_8_gram371_run16 : Option (Grid 11) := box36653_8_gram371_run16Rows.map Grid.ofRows
private theorem box36653_8_gram371_run16_eq : (box36653_8_gram371_run8.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_8_gram371_run16 := by decide +kernel

private theorem box36653_8_gram371_run : box36653_8_gram370_left.bind (run row36653Orientation.signs 18 0x8350853053a8a3424231428664a8a685a285658253805320821032103180825081502150) = box36653_8_gram371_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8350853053a8a3424231428664a8a685a285658253805320821032103180825081502150 box36653_8_gram371_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a3424231428664a8a685a2856582 box36653_8_gram371_run8_eq (box36653_8_gram371_run16_eq))

def box36653_8_gram371 : Tree 11 := .close 18 0x8350853053a8a3424231428664a8a685a285658253805320821032103180825081502150
private theorem box36653_8_gram371_checked : box36653_8_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram370_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram371_run (by decide +kernel)

private def box36653_8_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram370_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342428664316120a28561846483603242315380438053208210321040513180825081502150))).map Grid.toRows)
private def box36653_8_gram372_run0 : Option (Grid 11) := box36653_8_gram372_run0Rows.map Grid.ofRows
private theorem box36653_8_gram372_run0_eq : (box36653_8_gram370_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342428664316120a28561846483603242315380438053208210321040513180825081502150)) = box36653_8_gram372_run0 := by decide +kernel

private def box36653_8_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram372_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a342428664316120a285618464836032423153804380))).map Grid.toRows)
private def box36653_8_gram372_run8 : Option (Grid 11) := box36653_8_gram372_run8Rows.map Grid.ofRows
private theorem box36653_8_gram372_run8_eq : (box36653_8_gram372_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a342428664316120a285618464836032423153804380)) = box36653_8_gram372_run8 := by decide +kernel

private def box36653_8_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram372_run8.bind (run row36653Orientation.signs 6 0x8350853053a8a34242866431))).map Grid.toRows)
private def box36653_8_gram372_run16 : Option (Grid 11) := box36653_8_gram372_run16Rows.map Grid.ofRows
private theorem box36653_8_gram372_run16_eq : (box36653_8_gram372_run8.bind (run row36653Orientation.signs 6 0x8350853053a8a34242866431)) = box36653_8_gram372_run16 := by decide +kernel

private theorem box36653_8_gram372_run : box36653_8_gram370_right.bind (run row36653Orientation.signs 22 0x8350853053a8a342428664316120a28561846483603242315380438053208210321040513180825081502150) = box36653_8_gram372_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x8350853053a8a342428664316120a28561846483603242315380438053208210321040513180825081502150 box36653_8_gram372_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a342428664316120a285618464836032423153804380 box36653_8_gram372_run8_eq (box36653_8_gram372_run16_eq))

def box36653_8_gram372 : Tree 11 := .close 22 0x8350853053a8a342428664316120a28561846483603242315380438053208210321040513180825081502150
private theorem box36653_8_gram372_checked : box36653_8_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram370_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram372_run (by decide +kernel)

def box36653_8_gram370 : Tree 11 := .split 1 0x4251 0 5 (134972278045933) box36653_8_gram371 box36653_8_gram372
private theorem box36653_8_gram370_checked : box36653_8_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram366_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram370_run box36653_8_gram370_left_eq box36653_8_gram370_right_eq box36653_8_gram371_checked box36653_8_gram372_checked

def box36653_8_gram366 : Tree 11 := .split 1 0x4380 5 8 (-122349429750259) box36653_8_gram367 box36653_8_gram370
private theorem box36653_8_gram366_checked : box36653_8_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram366_run box36653_8_gram366_left_eq box36653_8_gram366_right_eq box36653_8_gram367_checked box36653_8_gram370_checked

private def box36653_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram365_right.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052532065a8a285a384a643438082104083))).map Grid.toRows)
private def box36653_8_gram373_run0 : Option (Grid 11) := box36653_8_gram373_run0Rows.map Grid.ofRows
private theorem box36653_8_gram373_run0_eq : (box36653_8_gram365_right.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052532065a8a285a384a643438082104083)) = box36653_8_gram373_run0 := by decide +kernel

private def box36653_8_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram373_run0.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052))).map Grid.toRows)
private def box36653_8_gram373_run8 : Option (Grid 11) := box36653_8_gram373_run8Rows.map Grid.ofRows
private theorem box36653_8_gram373_run8_eq : (box36653_8_gram373_run0.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052)) = box36653_8_gram373_run8 := by decide +kernel

private def box36653_8_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram373_run8.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a083))).map Grid.toRows)
private def box36653_8_gram373_run16 : Option (Grid 11) := box36653_8_gram373_run16Rows.map Grid.ofRows
private theorem box36653_8_gram373_run16_eq : (box36653_8_gram373_run8.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a083)) = box36653_8_gram373_run16 := by decide +kernel

private def box36653_8_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram373_run16.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a8))).map Grid.toRows)
private def box36653_8_gram373_run24 : Option (Grid 11) := box36653_8_gram373_run24Rows.map Grid.ofRows
private theorem box36653_8_gram373_run24_eq : (box36653_8_gram373_run16.bind (run row36653Orientation.signs 8 0x4086605265306430652053a8a35460524380a36053606520541065a8)) = box36653_8_gram373_run24 := by decide +kernel

private def box36653_8_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram373_run24.bind (run row36653Orientation.signs 6 0x4086605265306430652053a8))).map Grid.toRows)
private def box36653_8_gram373_run32 : Option (Grid 11) := box36653_8_gram373_run32Rows.map Grid.ofRows
private theorem box36653_8_gram373_run32_eq : (box36653_8_gram373_run24.bind (run row36653Orientation.signs 6 0x4086605265306430652053a8)) = box36653_8_gram373_run32 := by decide +kernel

private theorem box36653_8_gram373_run : box36653_8_gram365_right.bind (run row36653Orientation.signs 38 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052532065a8a285a384a643438082104083) = box36653_8_gram373_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052532065a8a285a384a643438082104083 box36653_8_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052 box36653_8_gram373_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a083 box36653_8_gram373_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x4086605265306430652053a8a35460524380a36053606520541065a8 box36653_8_gram373_run24_eq (box36653_8_gram373_run32_eq))))

def box36653_8_gram373 : Tree 11 := .close 38 0x4086605265306430652053a8a35460524380a36053606520541065a853a8a0834063a6434380a360a384a0834063605265a8a64343804063a0526052532065a8a285a384a643438082104083
private theorem box36653_8_gram373_checked : box36653_8_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram365_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram373_run (by decide +kernel)

def box36653_8_gram365 : Tree 11 := .split 2 0x40512150 0 8 (122349429750258) box36653_8_gram366 box36653_8_gram373
private theorem box36653_8_gram365_checked : box36653_8_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram349_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram365_run box36653_8_gram365_left_eq box36653_8_gram365_right_eq box36653_8_gram366_checked box36653_8_gram373_checked

def box36653_8_gram349 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram350 box36653_8_gram365
private theorem box36653_8_gram349_checked : box36653_8_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram349_run box36653_8_gram349_left_eq box36653_8_gram349_right_eq box36653_8_gram350_checked box36653_8_gram365_checked

def box36653_8_gram341 : Tree 11 := .split 0 0x0 5 8 (-147595126341609) box36653_8_gram342 box36653_8_gram349
private theorem box36653_8_gram341_checked : box36653_8_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram341_run box36653_8_gram341_left_eq box36653_8_gram341_right_eq box36653_8_gram342_checked box36653_8_gram349_checked

private def box36653_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram340_right.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_8_gram374_run0 : Option (Grid 11) := box36653_8_gram374_run0Rows.map Grid.ofRows
private theorem box36653_8_gram374_run0_eq : (box36653_8_gram340_right.bind (run row36653Orientation.signs 1 0x8130)) = box36653_8_gram374_run0 := by decide +kernel

private theorem box36653_8_gram374_run : box36653_8_gram340_right.bind (run row36653Orientation.signs 1 0x8130) = box36653_8_gram374_run0 :=
  box36653_8_gram374_run0_eq

private def box36653_8_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram374_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram374_left : Option (Grid 11) := box36653_8_gram374_leftRows.map Grid.ofRows
private theorem box36653_8_gram374_left_eq : splitChild? row36653Orientation.signs box36653_8_gram374_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram374_left := by decide +kernel

private def box36653_8_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram374_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram374_right : Option (Grid 11) := box36653_8_gram374_rightRows.map Grid.ofRows
private theorem box36653_8_gram374_right_eq : splitChild? row36653Orientation.signs box36653_8_gram374_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram374_right := by decide +kernel

private def box36653_8_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram374_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a08682a5a685408553626152605265808150))).map Grid.toRows)
private def box36653_8_gram375_run0 : Option (Grid 11) := box36653_8_gram375_run0Rows.map Grid.ofRows
private theorem box36653_8_gram375_run0_eq : (box36653_8_gram374_left.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a08682a5a685408553626152605265808150)) = box36653_8_gram375_run0 := by decide +kernel

private def box36653_8_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a086))).map Grid.toRows)
private def box36653_8_gram375_run8 : Option (Grid 11) := box36653_8_gram375_run8Rows.map Grid.ofRows
private theorem box36653_8_gram375_run8_eq : (box36653_8_gram375_run0.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a086)) = box36653_8_gram375_run8 := by decide +kernel

private def box36653_8_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a05481524380))).map Grid.toRows)
private def box36653_8_gram375_run16 : Option (Grid 11) := box36653_8_gram375_run16Rows.map Grid.ofRows
private theorem box36653_8_gram375_run16_eq : (box36653_8_gram375_run8.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a05481524380)) = box36653_8_gram375_run16 := by decide +kernel

private def box36653_8_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a3426410))).map Grid.toRows)
private def box36653_8_gram375_run24 : Option (Grid 11) := box36653_8_gram375_run24Rows.map Grid.ofRows
private theorem box36653_8_gram375_run24_eq : (box36653_8_gram375_run16.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a3426410)) = box36653_8_gram375_run24 := by decide +kernel

private def box36653_8_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a8))).map Grid.toRows)
private def box36653_8_gram375_run32 : Option (Grid 11) := box36653_8_gram375_run32Rows.map Grid.ofRows
private theorem box36653_8_gram375_run32_eq : (box36653_8_gram375_run24.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a8)) = box36653_8_gram375_run32 := by decide +kernel

private def box36653_8_gram375_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a0638153))).map Grid.toRows)
private def box36653_8_gram375_run40 : Option (Grid 11) := box36653_8_gram375_run40Rows.map Grid.ofRows
private theorem box36653_8_gram375_run40_eq : (box36653_8_gram375_run32.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a0638153)) = box36653_8_gram375_run40 := by decide +kernel

private def box36653_8_gram375_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a6854385))).map Grid.toRows)
private def box36653_8_gram375_run48 : Option (Grid 11) := box36653_8_gram375_run48Rows.map Grid.ofRows
private theorem box36653_8_gram375_run48_eq : (box36653_8_gram375_run40.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a6854385)) = box36653_8_gram375_run48 := by decide +kernel

private def box36653_8_gram375_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run48.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a680))).map Grid.toRows)
private def box36653_8_gram375_run56 : Option (Grid 11) := box36653_8_gram375_run56Rows.map Grid.ofRows
private theorem box36653_8_gram375_run56_eq : (box36653_8_gram375_run48.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a680)) = box36653_8_gram375_run56 := by decide +kernel

private def box36653_8_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run56.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154))).map Grid.toRows)
private def box36653_8_gram375_run64 : Option (Grid 11) := box36653_8_gram375_run64Rows.map Grid.ofRows
private theorem box36653_8_gram375_run64_eq : (box36653_8_gram375_run56.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154)) = box36653_8_gram375_run64 := by decide +kernel

private def box36653_8_gram375_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run64.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230))).map Grid.toRows)
private def box36653_8_gram375_run72 : Option (Grid 11) := box36653_8_gram375_run72Rows.map Grid.ofRows
private theorem box36653_8_gram375_run72_eq : (box36653_8_gram375_run64.bind (run row36653Orientation.signs 8 0x813081a531a553a4a154a1838153a482a3515431803142a031608230)) = box36653_8_gram375_run72 := by decide +kernel

private def box36653_8_gram375_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram375_run72.bind (run row36653Orientation.signs 6 0x813081a531a553a4a154a183))).map Grid.toRows)
private def box36653_8_gram375_run80 : Option (Grid 11) := box36653_8_gram375_run80Rows.map Grid.ofRows
private theorem box36653_8_gram375_run80_eq : (box36653_8_gram375_run72.bind (run row36653Orientation.signs 6 0x813081a531a553a4a154a183)) = box36653_8_gram375_run80 := by decide +kernel

private theorem box36653_8_gram375_run : box36653_8_gram374_left.bind (run row36653Orientation.signs 86 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a08682a5a685408553626152605265808150) = box36653_8_gram375_run80 :=
  run_from_eq row36653Orientation.signs 8 78 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a08682a5a685408553626152605265808150 box36653_8_gram375_run0_eq (run_from_eq row36653Orientation.signs 8 70 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a086 box36653_8_gram375_run8_eq (run_from_eq row36653Orientation.signs 8 62 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a05481524380 box36653_8_gram375_run16_eq (run_from_eq row36653Orientation.signs 8 54 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a3426410 box36653_8_gram375_run24_eq (run_from_eq row36653Orientation.signs 8 46 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a8 box36653_8_gram375_run32_eq (run_from_eq row36653Orientation.signs 8 38 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a0638153 box36653_8_gram375_run40_eq (run_from_eq row36653Orientation.signs 8 30 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a6854385 box36653_8_gram375_run48_eq (run_from_eq row36653Orientation.signs 8 22 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a680 box36653_8_gram375_run56_eq (run_from_eq row36653Orientation.signs 8 14 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154 box36653_8_gram375_run64_eq (run_from_eq row36653Orientation.signs 8 6 0x813081a531a553a4a154a1838153a482a3515431803142a031608230 box36653_8_gram375_run72_eq (box36653_8_gram375_run80_eq))))))))))

def box36653_8_gram375 : Tree 11 := .close 86 0x813081a531a553a4a154a1838153a482a3515431803142a031608230532032a84286438553a46184a254a154a183a06381536052a05165315431a6803260316082306520532032a8a685438553a46184a354a254a154a183a063815360525431a36031606520532053a832a842866184a354a254a0836052a342641053a84286a2856184a364a054815243805360652061206410541082104210a08682a5a685408553626152605265808150
private theorem box36653_8_gram375_checked : box36653_8_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram374_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram375_run (by decide +kernel)

private theorem box36653_8_gram376_run : box36653_8_gram374_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram374_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram374_right

private def box36653_8_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram374_right 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram376_left : Option (Grid 11) := box36653_8_gram376_leftRows.map Grid.ofRows
private theorem box36653_8_gram376_left_eq : splitChild? row36653Orientation.signs box36653_8_gram374_right 0 0 0 5 (122349429750258) false = box36653_8_gram376_left := by decide +kernel

private def box36653_8_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram374_right 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram376_right : Option (Grid 11) := box36653_8_gram376_rightRows.map Grid.ofRows
private theorem box36653_8_gram376_right_eq : splitChild? row36653Orientation.signs box36653_8_gram374_right 0 0 0 5 (122349429750258) true = box36653_8_gram376_right := by decide +kernel

private def box36653_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram376_left.bind (run row36653Orientation.signs 7 0x8152532082103260605265802150))).map Grid.toRows)
private def box36653_8_gram377_run0 : Option (Grid 11) := box36653_8_gram377_run0Rows.map Grid.ofRows
private theorem box36653_8_gram377_run0_eq : (box36653_8_gram376_left.bind (run row36653Orientation.signs 7 0x8152532082103260605265802150)) = box36653_8_gram377_run0 := by decide +kernel

private theorem box36653_8_gram377_run : box36653_8_gram376_left.bind (run row36653Orientation.signs 7 0x8152532082103260605265802150) = box36653_8_gram377_run0 :=
  box36653_8_gram377_run0_eq

private def box36653_8_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram377_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram377_left : Option (Grid 11) := box36653_8_gram377_leftRows.map Grid.ofRows
private theorem box36653_8_gram377_left_eq : splitChild? row36653Orientation.signs box36653_8_gram377_run0 0 0 0 8 (172840822932959) false = box36653_8_gram377_left := by decide +kernel

private def box36653_8_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram377_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram377_right : Option (Grid 11) := box36653_8_gram377_rightRows.map Grid.ofRows
private theorem box36653_8_gram377_right_eq : splitChild? row36653Orientation.signs box36653_8_gram377_run0 0 0 0 8 (172840822932959) true = box36653_8_gram377_right := by decide +kernel

private def box36653_8_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram377_left.bind (run row36653Orientation.signs 8 0x53a8a342438053606052541042104286a2854083658282108150))).map Grid.toRows)
private def box36653_8_gram378_run0 : Option (Grid 11) := box36653_8_gram378_run0Rows.map Grid.ofRows
private theorem box36653_8_gram378_run0_eq : (box36653_8_gram377_left.bind (run row36653Orientation.signs 8 0x53a8a342438053606052541042104286a2854083658282108150)) = box36653_8_gram378_run0 := by decide +kernel

private def box36653_8_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram378_run0.bind (run row36653Orientation.signs 5 0x53a8a342438053606052))).map Grid.toRows)
private def box36653_8_gram378_run8 : Option (Grid 11) := box36653_8_gram378_run8Rows.map Grid.ofRows
private theorem box36653_8_gram378_run8_eq : (box36653_8_gram378_run0.bind (run row36653Orientation.signs 5 0x53a8a342438053606052)) = box36653_8_gram378_run8 := by decide +kernel

private theorem box36653_8_gram378_run : box36653_8_gram377_left.bind (run row36653Orientation.signs 13 0x53a8a342438053606052541042104286a2854083658282108150) = box36653_8_gram378_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a342438053606052541042104286a2854083658282108150 box36653_8_gram378_run0_eq (box36653_8_gram378_run8_eq)

private def box36653_8_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram378_run8 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram378_left : Option (Grid 11) := box36653_8_gram378_leftRows.map Grid.ofRows
private theorem box36653_8_gram378_left_eq : splitChild? row36653Orientation.signs box36653_8_gram378_run8 0 0 5 8 (-122349429750259) false = box36653_8_gram378_left := by decide +kernel

private def box36653_8_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram378_run8 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram378_right : Option (Grid 11) := box36653_8_gram378_rightRows.map Grid.ofRows
private theorem box36653_8_gram378_right_eq : splitChild? row36653Orientation.signs box36653_8_gram378_run8 0 0 5 8 (-122349429750259) true = box36653_8_gram378_right := by decide +kernel

private def box36653_8_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram378_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_8_gram379_run0 : Option (Grid 11) := box36653_8_gram379_run0Rows.map Grid.ofRows
private theorem box36653_8_gram379_run0_eq : (box36653_8_gram378_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_8_gram379_run0 := by decide +kernel

private theorem box36653_8_gram379_run : box36653_8_gram378_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_8_gram379_run0 :=
  box36653_8_gram379_run0_eq

def box36653_8_gram379 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_8_gram379_checked : box36653_8_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram378_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram379_run (by decide +kernel)

private def box36653_8_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram378_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285))).map Grid.toRows)
private def box36653_8_gram380_run0 : Option (Grid 11) := box36653_8_gram380_run0Rows.map Grid.ofRows
private theorem box36653_8_gram380_run0_eq : (box36653_8_gram378_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285)) = box36653_8_gram380_run0 := by decide +kernel

private def box36653_8_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram380_run0.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_8_gram380_run8 : Option (Grid 11) := box36653_8_gram380_run8Rows.map Grid.ofRows
private theorem box36653_8_gram380_run8_eq : (box36653_8_gram380_run0.bind (run row36653Orientation.signs 1 0x5320)) = box36653_8_gram380_run8 := by decide +kernel

private theorem box36653_8_gram380_run : box36653_8_gram378_right.bind (run row36653Orientation.signs 9 0x532053a832a8a3545431312053a8a2853285) = box36653_8_gram380_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x532053a832a8a3545431312053a8a2853285 box36653_8_gram380_run0_eq (box36653_8_gram380_run8_eq)

def box36653_8_gram380 : Tree 11 := .close 9 0x532053a832a8a3545431312053a8a2853285
private theorem box36653_8_gram380_checked : box36653_8_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram378_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram380_run (by decide +kernel)

def box36653_8_gram378 : Tree 11 := .split 13 0x53a8a342438053606052541042104286a2854083658282108150 5 8 (-122349429750259) box36653_8_gram379 box36653_8_gram380
private theorem box36653_8_gram378_checked : box36653_8_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram377_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram378_run box36653_8_gram378_left_eq box36653_8_gram378_right_eq box36653_8_gram379_checked box36653_8_gram380_checked

private def box36653_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram377_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410421053a84286a2854085605265808210))).map Grid.toRows)
private def box36653_8_gram381_run0 : Option (Grid 11) := box36653_8_gram381_run0Rows.map Grid.ofRows
private theorem box36653_8_gram381_run0_eq : (box36653_8_gram377_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410421053a84286a2854085605265808210)) = box36653_8_gram381_run0 := by decide +kernel

private def box36653_8_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram381_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410))).map Grid.toRows)
private def box36653_8_gram381_run8 : Option (Grid 11) := box36653_8_gram381_run8Rows.map Grid.ofRows
private theorem box36653_8_gram381_run8_eq : (box36653_8_gram381_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410)) = box36653_8_gram381_run8 := by decide +kernel

private theorem box36653_8_gram381_run : box36653_8_gram377_right.bind (run row36653Orientation.signs 16 0x532053a832a8a354a342438053605410421053a84286a2854085605265808210) = box36653_8_gram381_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x532053a832a8a354a342438053605410421053a84286a2854085605265808210 box36653_8_gram381_run0_eq (box36653_8_gram381_run8_eq)

def box36653_8_gram381 : Tree 11 := .close 16 0x532053a832a8a354a342438053605410421053a84286a2854085605265808210
private theorem box36653_8_gram381_checked : box36653_8_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram377_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram381_run (by decide +kernel)

def box36653_8_gram377 : Tree 11 := .split 7 0x8152532082103260605265802150 0 8 (172840822932959) box36653_8_gram378 box36653_8_gram381
private theorem box36653_8_gram377_checked : box36653_8_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram376_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram377_run box36653_8_gram377_left_eq box36653_8_gram377_right_eq box36653_8_gram378_checked box36653_8_gram381_checked

private def box36653_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram376_right.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a1548152438053603260652061205410821042104085605240516580815021505320))).map Grid.toRows)
private def box36653_8_gram382_run0 : Option (Grid 11) := box36653_8_gram382_run0Rows.map Grid.ofRows
private theorem box36653_8_gram382_run0_eq : (box36653_8_gram376_right.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a1548152438053603260652061205410821042104085605240516580815021505320)) = box36653_8_gram382_run0 := by decide +kernel

private def box36653_8_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram382_run0.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a15481524380536032606520612054108210))).map Grid.toRows)
private def box36653_8_gram382_run8 : Option (Grid 11) := box36653_8_gram382_run8Rows.map Grid.ofRows
private theorem box36653_8_gram382_run8_eq : (box36653_8_gram382_run0.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a15481524380536032606520612054108210)) = box36653_8_gram382_run8 := by decide +kernel

private def box36653_8_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram382_run8.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a154))).map Grid.toRows)
private def box36653_8_gram382_run16 : Option (Grid 11) := box36653_8_gram382_run16Rows.map Grid.ofRows
private theorem box36653_8_gram382_run16_eq : (box36653_8_gram382_run8.bind (run row36653Orientation.signs 8 0x53a84286a3213160a285618464308210a154)) = box36653_8_gram382_run16 := by decide +kernel

private def box36653_8_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram382_run16.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram382_run24 : Option (Grid 11) := box36653_8_gram382_run24Rows.map Grid.ofRows
private theorem box36653_8_gram382_run24_eq : (box36653_8_gram382_run16.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram382_run24 := by decide +kernel

private theorem box36653_8_gram382_run : box36653_8_gram376_right.bind (run row36653Orientation.signs 25 0x53a84286a3213160a285618464308210a1548152438053603260652061205410821042104085605240516580815021505320) = box36653_8_gram382_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x53a84286a3213160a285618464308210a1548152438053603260652061205410821042104085605240516580815021505320 box36653_8_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x53a84286a3213160a285618464308210a15481524380536032606520612054108210 box36653_8_gram382_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x53a84286a3213160a285618464308210a154 box36653_8_gram382_run16_eq (box36653_8_gram382_run24_eq)))

private def box36653_8_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram382_run24 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram382_left : Option (Grid 11) := box36653_8_gram382_leftRows.map Grid.ofRows
private theorem box36653_8_gram382_left_eq : splitChild? row36653Orientation.signs box36653_8_gram382_run24 0 0 0 8 (172840822932959) false = box36653_8_gram382_left := by decide +kernel

private def box36653_8_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram382_run24 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram382_right : Option (Grid 11) := box36653_8_gram382_rightRows.map Grid.ofRows
private theorem box36653_8_gram382_right_eq : splitChild? row36653Orientation.signs box36653_8_gram382_run24 0 0 0 8 (172840822932959) true = box36653_8_gram382_right := by decide +kernel

private def box36653_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram382_left.bind (run row36653Orientation.signs 8 0x61406120408640636453215360523160653053a8a3546143a3424380))).map Grid.toRows)
private def box36653_8_gram383_run0 : Option (Grid 11) := box36653_8_gram383_run0Rows.map Grid.ofRows
private theorem box36653_8_gram383_run0_eq : (box36653_8_gram382_left.bind (run row36653Orientation.signs 8 0x61406120408640636453215360523160653053a8a3546143a3424380)) = box36653_8_gram383_run0 := by decide +kernel

private def box36653_8_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram383_run0.bind (run row36653Orientation.signs 6 0x614061204086406364532153))).map Grid.toRows)
private def box36653_8_gram383_run8 : Option (Grid 11) := box36653_8_gram383_run8Rows.map Grid.ofRows
private theorem box36653_8_gram383_run8_eq : (box36653_8_gram383_run0.bind (run row36653Orientation.signs 6 0x614061204086406364532153)) = box36653_8_gram383_run8 := by decide +kernel

private theorem box36653_8_gram383_run : box36653_8_gram382_left.bind (run row36653Orientation.signs 14 0x61406120408640636453215360523160653053a8a3546143a3424380) = box36653_8_gram383_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x61406120408640636453215360523160653053a8a3546143a3424380 box36653_8_gram383_run0_eq (box36653_8_gram383_run8_eq)

def box36653_8_gram383 : Tree 11 := .close 14 0x61406120408640636453215360523160653053a8a3546143a3424380
private theorem box36653_8_gram383_checked : box36653_8_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram382_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram383_run (by decide +kernel)

private def box36653_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram382_right.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a3544063605265805480438081508130))).map Grid.toRows)
private def box36653_8_gram384_run0 : Option (Grid 11) := box36653_8_gram384_run0Rows.map Grid.ofRows
private theorem box36653_8_gram384_run0_eq : (box36653_8_gram382_right.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a3544063605265805480438081508130)) = box36653_8_gram384_run0 := by decide +kernel

private def box36653_8_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram384_run0.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184))).map Grid.toRows)
private def box36653_8_gram384_run8 : Option (Grid 11) := box36653_8_gram384_run8Rows.map Grid.ofRows
private theorem box36653_8_gram384_run8_eq : (box36653_8_gram384_run0.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184)) = box36653_8_gram384_run8 := by decide +kernel

private theorem box36653_8_gram384_run : box36653_8_gram382_right.bind (run row36653Orientation.signs 16 0x64314360316063506520612053a86184a3544063605265805480438081508130) = box36653_8_gram384_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64314360316063506520612053a86184a3544063605265805480438081508130 box36653_8_gram384_run0_eq (box36653_8_gram384_run8_eq)

def box36653_8_gram384 : Tree 11 := .close 16 0x64314360316063506520612053a86184a3544063605265805480438081508130
private theorem box36653_8_gram384_checked : box36653_8_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram382_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram384_run (by decide +kernel)

def box36653_8_gram382 : Tree 11 := .split 25 0x53a84286a3213160a285618464308210a1548152438053603260652061205410821042104085605240516580815021505320 0 8 (172840822932959) box36653_8_gram383 box36653_8_gram384
private theorem box36653_8_gram382_checked : box36653_8_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram376_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram382_run box36653_8_gram382_left_eq box36653_8_gram382_right_eq box36653_8_gram383_checked box36653_8_gram384_checked

def box36653_8_gram376 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram377 box36653_8_gram382
private theorem box36653_8_gram376_checked : box36653_8_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram374_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram376_run box36653_8_gram376_left_eq box36653_8_gram376_right_eq box36653_8_gram377_checked box36653_8_gram382_checked

def box36653_8_gram374 : Tree 11 := .split 1 0x8130 5 8 (-147595126341609) box36653_8_gram375 box36653_8_gram376
private theorem box36653_8_gram374_checked : box36653_8_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram374_run box36653_8_gram374_left_eq box36653_8_gram374_right_eq box36653_8_gram375_checked box36653_8_gram376_checked

def box36653_8_gram340 : Tree 11 := .split 1 0x2150 0 8 (147595126341609) box36653_8_gram341 box36653_8_gram374
private theorem box36653_8_gram340_checked : box36653_8_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram340_run box36653_8_gram340_left_eq box36653_8_gram340_right_eq box36653_8_gram341_checked box36653_8_gram374_checked

private theorem box36653_8_gram385_run : box36653_8_gram339_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram339_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram339_right

private def box36653_8_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram339_right 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram385_left : Option (Grid 11) := box36653_8_gram385_leftRows.map Grid.ofRows
private theorem box36653_8_gram385_left_eq : splitChild? row36653Orientation.signs box36653_8_gram339_right 0 0 0 8 (147595126341609) false = box36653_8_gram385_left := by decide +kernel

private def box36653_8_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram339_right 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram385_right : Option (Grid 11) := box36653_8_gram385_rightRows.map Grid.ofRows
private theorem box36653_8_gram385_right_eq : splitChild? row36653Orientation.signs box36653_8_gram339_right 0 0 0 8 (147595126341609) true = box36653_8_gram385_right := by decide +kernel

private def box36653_8_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram385_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_8_gram386_run0 : Option (Grid 11) := box36653_8_gram386_run0Rows.map Grid.ofRows
private theorem box36653_8_gram386_run0_eq : (box36653_8_gram385_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_8_gram386_run0 := by decide +kernel

private theorem box36653_8_gram386_run : box36653_8_gram385_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_8_gram386_run0 :=
  box36653_8_gram386_run0_eq

private def box36653_8_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram386_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram386_left : Option (Grid 11) := box36653_8_gram386_leftRows.map Grid.ofRows
private theorem box36653_8_gram386_left_eq : splitChild? row36653Orientation.signs box36653_8_gram386_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram386_left := by decide +kernel

private def box36653_8_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram386_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram386_right : Option (Grid 11) := box36653_8_gram386_rightRows.map Grid.ofRows
private theorem box36653_8_gram386_right_eq : splitChild? row36653Orientation.signs box36653_8_gram386_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram386_right := by decide +kernel

private def box36653_8_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram386_left.bind (run row36653Orientation.signs 8 0x504154606430652065a84086a64360524051504143806430652054104085605240516580))).map Grid.toRows)
private def box36653_8_gram387_run0 : Option (Grid 11) := box36653_8_gram387_run0Rows.map Grid.ofRows
private theorem box36653_8_gram387_run0_eq : (box36653_8_gram386_left.bind (run row36653Orientation.signs 8 0x504154606430652065a84086a64360524051504143806430652054104085605240516580)) = box36653_8_gram387_run0 := by decide +kernel

private def box36653_8_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram387_run0.bind (run row36653Orientation.signs 8 0x504154606430652065a84086a643605240515041))).map Grid.toRows)
private def box36653_8_gram387_run8 : Option (Grid 11) := box36653_8_gram387_run8Rows.map Grid.ofRows
private theorem box36653_8_gram387_run8_eq : (box36653_8_gram387_run0.bind (run row36653Orientation.signs 8 0x504154606430652065a84086a643605240515041)) = box36653_8_gram387_run8 := by decide +kernel

private def box36653_8_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram387_run8.bind (run row36653Orientation.signs 2 0x50415460))).map Grid.toRows)
private def box36653_8_gram387_run16 : Option (Grid 11) := box36653_8_gram387_run16Rows.map Grid.ofRows
private theorem box36653_8_gram387_run16_eq : (box36653_8_gram387_run8.bind (run row36653Orientation.signs 2 0x50415460)) = box36653_8_gram387_run16 := by decide +kernel

private theorem box36653_8_gram387_run : box36653_8_gram386_left.bind (run row36653Orientation.signs 18 0x504154606430652065a84086a64360524051504143806430652054104085605240516580) = box36653_8_gram387_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504154606430652065a84086a64360524051504143806430652054104085605240516580 box36653_8_gram387_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x504154606430652065a84086a643605240515041 box36653_8_gram387_run8_eq (box36653_8_gram387_run16_eq))

def box36653_8_gram387 : Tree 11 := .close 18 0x504154606430652065a84086a64360524051504143806430652054104085605240516580
private theorem box36653_8_gram387_checked : box36653_8_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram386_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram387_run (by decide +kernel)

private theorem box36653_8_gram388_run : box36653_8_gram386_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram386_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram386_right

private def box36653_8_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram386_right 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram388_left : Option (Grid 11) := box36653_8_gram388_leftRows.map Grid.ofRows
private theorem box36653_8_gram388_left_eq : splitChild? row36653Orientation.signs box36653_8_gram386_right 0 0 0 5 (172840822932959) false = box36653_8_gram388_left := by decide +kernel

private def box36653_8_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram386_right 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram388_right : Option (Grid 11) := box36653_8_gram388_rightRows.map Grid.ofRows
private theorem box36653_8_gram388_right_eq : splitChild? row36653Orientation.signs box36653_8_gram386_right 0 0 0 5 (172840822932959) true = box36653_8_gram388_right := by decide +kernel

private def box36653_8_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram388_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram389_run0 : Option (Grid 11) := box36653_8_gram389_run0Rows.map Grid.ofRows
private theorem box36653_8_gram389_run0_eq : (box36653_8_gram388_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram389_run0 := by decide +kernel

private theorem box36653_8_gram389_run : box36653_8_gram388_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram389_run0 :=
  box36653_8_gram389_run0_eq

private def box36653_8_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram389_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram389_left : Option (Grid 11) := box36653_8_gram389_leftRows.map Grid.ofRows
private theorem box36653_8_gram389_left_eq : splitChild? row36653Orientation.signs box36653_8_gram389_run0 0 0 0 8 (122349429750258) false = box36653_8_gram389_left := by decide +kernel

private def box36653_8_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram389_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram389_right : Option (Grid 11) := box36653_8_gram389_rightRows.map Grid.ofRows
private theorem box36653_8_gram389_right_eq : splitChild? row36653Orientation.signs box36653_8_gram389_run0 0 0 0 8 (122349429750258) true = box36653_8_gram389_right := by decide +kernel

private def box36653_8_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram389_left.bind (run row36653Orientation.signs 8 0x605265206120a384a083605265a8a6434380405154805310405131808150))).map Grid.toRows)
private def box36653_8_gram390_run0 : Option (Grid 11) := box36653_8_gram390_run0Rows.map Grid.ofRows
private theorem box36653_8_gram390_run0_eq : (box36653_8_gram389_left.bind (run row36653Orientation.signs 8 0x605265206120a384a083605265a8a6434380405154805310405131808150)) = box36653_8_gram390_run0 := by decide +kernel

private def box36653_8_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram390_run0.bind (run row36653Orientation.signs 7 0x605265206120a384a083605265a8))).map Grid.toRows)
private def box36653_8_gram390_run8 : Option (Grid 11) := box36653_8_gram390_run8Rows.map Grid.ofRows
private theorem box36653_8_gram390_run8_eq : (box36653_8_gram390_run0.bind (run row36653Orientation.signs 7 0x605265206120a384a083605265a8)) = box36653_8_gram390_run8 := by decide +kernel

private theorem box36653_8_gram390_run : box36653_8_gram389_left.bind (run row36653Orientation.signs 15 0x605265206120a384a083605265a8a6434380405154805310405131808150) = box36653_8_gram390_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x605265206120a384a083605265a8a6434380405154805310405131808150 box36653_8_gram390_run0_eq (box36653_8_gram390_run8_eq)

private def box36653_8_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram390_run8 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram390_left : Option (Grid 11) := box36653_8_gram390_leftRows.map Grid.ofRows
private theorem box36653_8_gram390_left_eq : splitChild? row36653Orientation.signs box36653_8_gram390_run8 0 0 5 8 (-122349429750259) false = box36653_8_gram390_left := by decide +kernel

private def box36653_8_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram390_run8 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram390_right : Option (Grid 11) := box36653_8_gram390_rightRows.map Grid.ofRows
private theorem box36653_8_gram390_right_eq : splitChild? row36653Orientation.signs box36653_8_gram390_run8 0 0 5 8 (-122349429750259) true = box36653_8_gram390_right := by decide +kernel

private def box36653_8_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram390_left.bind (run row36653Orientation.signs 8 0x50415460654064306520541040864063605264316430652065a861846052658031808150))).map Grid.toRows)
private def box36653_8_gram391_run0 : Option (Grid 11) := box36653_8_gram391_run0Rows.map Grid.ofRows
private theorem box36653_8_gram391_run0_eq : (box36653_8_gram390_left.bind (run row36653Orientation.signs 8 0x50415460654064306520541040864063605264316430652065a861846052658031808150)) = box36653_8_gram391_run0 := by decide +kernel

private def box36653_8_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram391_run0.bind (run row36653Orientation.signs 8 0x5041546065406430652054104086406360526431))).map Grid.toRows)
private def box36653_8_gram391_run8 : Option (Grid 11) := box36653_8_gram391_run8Rows.map Grid.ofRows
private theorem box36653_8_gram391_run8_eq : (box36653_8_gram391_run0.bind (run row36653Orientation.signs 8 0x5041546065406430652054104086406360526431)) = box36653_8_gram391_run8 := by decide +kernel

private def box36653_8_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram391_run8.bind (run row36653Orientation.signs 2 0x50415460))).map Grid.toRows)
private def box36653_8_gram391_run16 : Option (Grid 11) := box36653_8_gram391_run16Rows.map Grid.ofRows
private theorem box36653_8_gram391_run16_eq : (box36653_8_gram391_run8.bind (run row36653Orientation.signs 2 0x50415460)) = box36653_8_gram391_run16 := by decide +kernel

private theorem box36653_8_gram391_run : box36653_8_gram390_left.bind (run row36653Orientation.signs 18 0x50415460654064306520541040864063605264316430652065a861846052658031808150) = box36653_8_gram391_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x50415460654064306520541040864063605264316430652065a861846052658031808150 box36653_8_gram391_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5041546065406430652054104086406360526431 box36653_8_gram391_run8_eq (box36653_8_gram391_run16_eq))

def box36653_8_gram391 : Tree 11 := .close 18 0x50415460654064306520541040864063605264316430652065a861846052658031808150
private theorem box36653_8_gram391_checked : box36653_8_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram390_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram391_run (by decide +kernel)

private def box36653_8_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram390_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_8_gram392_run0 : Option (Grid 11) := box36653_8_gram392_run0Rows.map Grid.ofRows
private theorem box36653_8_gram392_run0_eq : (box36653_8_gram390_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_8_gram392_run0 := by decide +kernel

private theorem box36653_8_gram392_run : box36653_8_gram390_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_8_gram392_run0 :=
  box36653_8_gram392_run0_eq

private def box36653_8_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram392_run0 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram392_left : Option (Grid 11) := box36653_8_gram392_leftRows.map Grid.ofRows
private theorem box36653_8_gram392_left_eq : splitChild? row36653Orientation.signs box36653_8_gram392_run0 0 0 5 8 (-109726581454584) false = box36653_8_gram392_left := by decide +kernel

private def box36653_8_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram392_run0 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram392_right : Option (Grid 11) := box36653_8_gram392_rightRows.map Grid.ofRows
private theorem box36653_8_gram392_right_eq : splitChild? row36653Orientation.signs box36653_8_gram392_run0 0 0 5 8 (-109726581454584) true = box36653_8_gram392_right := by decide +kernel

private def box36653_8_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram392_left.bind (run row36653Orientation.signs 8 0x408660526430652065a84063a6436052438065a84085))).map Grid.toRows)
private def box36653_8_gram393_run0 : Option (Grid 11) := box36653_8_gram393_run0Rows.map Grid.ofRows
private theorem box36653_8_gram393_run0_eq : (box36653_8_gram392_left.bind (run row36653Orientation.signs 8 0x408660526430652065a84063a6436052438065a84085)) = box36653_8_gram393_run0 := by decide +kernel

private def box36653_8_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram393_run0.bind (run row36653Orientation.signs 3 0x408660526430))).map Grid.toRows)
private def box36653_8_gram393_run8 : Option (Grid 11) := box36653_8_gram393_run8Rows.map Grid.ofRows
private theorem box36653_8_gram393_run8_eq : (box36653_8_gram393_run0.bind (run row36653Orientation.signs 3 0x408660526430)) = box36653_8_gram393_run8 := by decide +kernel

private theorem box36653_8_gram393_run : box36653_8_gram392_left.bind (run row36653Orientation.signs 11 0x408660526430652065a84063a6436052438065a84085) = box36653_8_gram393_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x408660526430652065a84063a6436052438065a84085 box36653_8_gram393_run0_eq (box36653_8_gram393_run8_eq)

def box36653_8_gram393 : Tree 11 := .close 11 0x408660526430652065a84063a6436052438065a84085
private theorem box36653_8_gram393_checked : box36653_8_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram392_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram393_run (by decide +kernel)

private def box36653_8_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram392_right.bind (run row36653Orientation.signs 8 0x6184643161846431618464a053a8a6858150))).map Grid.toRows)
private def box36653_8_gram394_run0 : Option (Grid 11) := box36653_8_gram394_run0Rows.map Grid.ofRows
private theorem box36653_8_gram394_run0_eq : (box36653_8_gram392_right.bind (run row36653Orientation.signs 8 0x6184643161846431618464a053a8a6858150)) = box36653_8_gram394_run0 := by decide +kernel

private def box36653_8_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram394_run0.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_8_gram394_run8 : Option (Grid 11) := box36653_8_gram394_run8Rows.map Grid.ofRows
private theorem box36653_8_gram394_run8_eq : (box36653_8_gram394_run0.bind (run row36653Orientation.signs 1 0x6184)) = box36653_8_gram394_run8 := by decide +kernel

private theorem box36653_8_gram394_run : box36653_8_gram392_right.bind (run row36653Orientation.signs 9 0x6184643161846431618464a053a8a6858150) = box36653_8_gram394_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x6184643161846431618464a053a8a6858150 box36653_8_gram394_run0_eq (box36653_8_gram394_run8_eq)

private def box36653_8_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram394_run8 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram394_left : Option (Grid 11) := box36653_8_gram394_leftRows.map Grid.ofRows
private theorem box36653_8_gram394_left_eq : splitChild? row36653Orientation.signs box36653_8_gram394_run8 0 0 0 5 (160217974637284) false = box36653_8_gram394_left := by decide +kernel

private def box36653_8_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram394_run8 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram394_right : Option (Grid 11) := box36653_8_gram394_rightRows.map Grid.ofRows
private theorem box36653_8_gram394_right_eq : splitChild? row36653Orientation.signs box36653_8_gram394_run8 0 0 0 5 (160217974637284) true = box36653_8_gram394_right := by decide +kernel

private def box36653_8_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram394_left.bind (run row36653Orientation.signs 8 0x853053a8a3545431548053803180536081506520))).map Grid.toRows)
private def box36653_8_gram395_run0 : Option (Grid 11) := box36653_8_gram395_run0Rows.map Grid.ofRows
private theorem box36653_8_gram395_run0_eq : (box36653_8_gram394_left.bind (run row36653Orientation.signs 8 0x853053a8a3545431548053803180536081506520)) = box36653_8_gram395_run0 := by decide +kernel

private def box36653_8_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram395_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_8_gram395_run8 : Option (Grid 11) := box36653_8_gram395_run8Rows.map Grid.ofRows
private theorem box36653_8_gram395_run8_eq : (box36653_8_gram395_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_8_gram395_run8 := by decide +kernel

private theorem box36653_8_gram395_run : box36653_8_gram394_left.bind (run row36653Orientation.signs 10 0x853053a8a3545431548053803180536081506520) = box36653_8_gram395_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a3545431548053803180536081506520 box36653_8_gram395_run0_eq (box36653_8_gram395_run8_eq)

def box36653_8_gram395 : Tree 11 := .close 10 0x853053a8a3545431548053803180536081506520
private theorem box36653_8_gram395_checked : box36653_8_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram394_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram395_run (by decide +kernel)

private def box36653_8_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram394_right.bind (run row36653Orientation.signs 8 0x5042405154314231432153804380315053203120421053a842864085a354326164315431318053608250815021506520))).map Grid.toRows)
private def box36653_8_gram396_run0 : Option (Grid 11) := box36653_8_gram396_run0Rows.map Grid.ofRows
private theorem box36653_8_gram396_run0_eq : (box36653_8_gram394_right.bind (run row36653Orientation.signs 8 0x5042405154314231432153804380315053203120421053a842864085a354326164315431318053608250815021506520)) = box36653_8_gram396_run0 := by decide +kernel

private def box36653_8_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram396_run0.bind (run row36653Orientation.signs 8 0x5042405154314231432153804380315053203120421053a842864085a3543261))).map Grid.toRows)
private def box36653_8_gram396_run8 : Option (Grid 11) := box36653_8_gram396_run8Rows.map Grid.ofRows
private theorem box36653_8_gram396_run8_eq : (box36653_8_gram396_run0.bind (run row36653Orientation.signs 8 0x5042405154314231432153804380315053203120421053a842864085a3543261)) = box36653_8_gram396_run8 := by decide +kernel

private def box36653_8_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram396_run8.bind (run row36653Orientation.signs 8 0x50424051543142314321538043803150))).map Grid.toRows)
private def box36653_8_gram396_run16 : Option (Grid 11) := box36653_8_gram396_run16Rows.map Grid.ofRows
private theorem box36653_8_gram396_run16_eq : (box36653_8_gram396_run8.bind (run row36653Orientation.signs 8 0x50424051543142314321538043803150)) = box36653_8_gram396_run16 := by decide +kernel

private theorem box36653_8_gram396_run : box36653_8_gram394_right.bind (run row36653Orientation.signs 24 0x5042405154314231432153804380315053203120421053a842864085a354326164315431318053608250815021506520) = box36653_8_gram396_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5042405154314231432153804380315053203120421053a842864085a354326164315431318053608250815021506520 box36653_8_gram396_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5042405154314231432153804380315053203120421053a842864085a3543261 box36653_8_gram396_run8_eq (box36653_8_gram396_run16_eq))

def box36653_8_gram396 : Tree 11 := .close 24 0x5042405154314231432153804380315053203120421053a842864085a354326164315431318053608250815021506520
private theorem box36653_8_gram396_checked : box36653_8_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram394_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram396_run (by decide +kernel)

def box36653_8_gram394 : Tree 11 := .split 9 0x6184643161846431618464a053a8a6858150 0 5 (160217974637284) box36653_8_gram395 box36653_8_gram396
private theorem box36653_8_gram394_checked : box36653_8_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram392_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram394_run box36653_8_gram394_left_eq box36653_8_gram394_right_eq box36653_8_gram395_checked box36653_8_gram396_checked

def box36653_8_gram392 : Tree 11 := .split 3 0xa052a2858250 5 8 (-109726581454584) box36653_8_gram393 box36653_8_gram394
private theorem box36653_8_gram392_checked : box36653_8_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram390_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram392_run box36653_8_gram392_left_eq box36653_8_gram392_right_eq box36653_8_gram393_checked box36653_8_gram394_checked

def box36653_8_gram390 : Tree 11 := .split 15 0x605265206120a384a083605265a8a6434380405154805310405131808150 5 8 (-122349429750259) box36653_8_gram391 box36653_8_gram392
private theorem box36653_8_gram390_checked : box36653_8_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram389_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram390_run box36653_8_gram390_left_eq box36653_8_gram390_right_eq box36653_8_gram391_checked box36653_8_gram392_checked

private def box36653_8_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram389_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a84063a64360524380408540516580))).map Grid.toRows)
private def box36653_8_gram397_run0 : Option (Grid 11) := box36653_8_gram397_run0Rows.map Grid.ofRows
private theorem box36653_8_gram397_run0_eq : (box36653_8_gram389_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a84063a64360524380408540516580)) = box36653_8_gram397_run0 := by decide +kernel

private def box36653_8_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram397_run0.bind (run row36653Orientation.signs 7 0x4086406360524051643065205410))).map Grid.toRows)
private def box36653_8_gram397_run8 : Option (Grid 11) := box36653_8_gram397_run8Rows.map Grid.ofRows
private theorem box36653_8_gram397_run8_eq : (box36653_8_gram397_run0.bind (run row36653Orientation.signs 7 0x4086406360524051643065205410)) = box36653_8_gram397_run8 := by decide +kernel

private theorem box36653_8_gram397_run : box36653_8_gram389_right.bind (run row36653Orientation.signs 15 0x408640636052405164306520541065a84063a64360524380408540516580) = box36653_8_gram397_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x408640636052405164306520541065a84063a64360524380408540516580 box36653_8_gram397_run0_eq (box36653_8_gram397_run8_eq)

def box36653_8_gram397 : Tree 11 := .close 15 0x408640636052405164306520541065a84063a64360524380408540516580
private theorem box36653_8_gram397_checked : box36653_8_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram389_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram397_run (by decide +kernel)

def box36653_8_gram389 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram390 box36653_8_gram397
private theorem box36653_8_gram389_checked : box36653_8_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram388_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram389_run box36653_8_gram389_left_eq box36653_8_gram389_right_eq box36653_8_gram390_checked box36653_8_gram397_checked

private def box36653_8_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram388_right.bind (run row36653Orientation.signs 8 0x6052405165205410605265204085605240516580))).map Grid.toRows)
private def box36653_8_gram398_run0 : Option (Grid 11) := box36653_8_gram398_run0Rows.map Grid.ofRows
private theorem box36653_8_gram398_run0_eq : (box36653_8_gram388_right.bind (run row36653Orientation.signs 8 0x6052405165205410605265204085605240516580)) = box36653_8_gram398_run0 := by decide +kernel

private def box36653_8_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram398_run0.bind (run row36653Orientation.signs 2 0x60524051))).map Grid.toRows)
private def box36653_8_gram398_run8 : Option (Grid 11) := box36653_8_gram398_run8Rows.map Grid.ofRows
private theorem box36653_8_gram398_run8_eq : (box36653_8_gram398_run0.bind (run row36653Orientation.signs 2 0x60524051)) = box36653_8_gram398_run8 := by decide +kernel

private theorem box36653_8_gram398_run : box36653_8_gram388_right.bind (run row36653Orientation.signs 10 0x6052405165205410605265204085605240516580) = box36653_8_gram398_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052405165205410605265204085605240516580 box36653_8_gram398_run0_eq (box36653_8_gram398_run8_eq)

private def box36653_8_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram398_run8 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram398_left : Option (Grid 11) := box36653_8_gram398_leftRows.map Grid.ofRows
private theorem box36653_8_gram398_left_eq : splitChild? row36653Orientation.signs box36653_8_gram398_run8 0 0 0 8 (122349429750258) false = box36653_8_gram398_left := by decide +kernel

private def box36653_8_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram398_run8 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram398_right : Option (Grid 11) := box36653_8_gram398_rightRows.map Grid.ofRows
private theorem box36653_8_gram398_right_eq : splitChild? row36653Orientation.signs box36653_8_gram398_run8 0 0 0 8 (122349429750258) true = box36653_8_gram398_right := by decide +kernel

private def box36653_8_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram398_left.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a8a64360524051658054804380))).map Grid.toRows)
private def box36653_8_gram399_run0 : Option (Grid 11) := box36653_8_gram399_run0Rows.map Grid.ofRows
private theorem box36653_8_gram399_run0_eq : (box36653_8_gram398_left.bind (run row36653Orientation.signs 8 0x504140864063605243806430652065a8a64360524051658054804380)) = box36653_8_gram399_run0 := by decide +kernel

private def box36653_8_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram399_run0.bind (run row36653Orientation.signs 6 0x504140864063605243806430))).map Grid.toRows)
private def box36653_8_gram399_run8 : Option (Grid 11) := box36653_8_gram399_run8Rows.map Grid.ofRows
private theorem box36653_8_gram399_run8_eq : (box36653_8_gram399_run0.bind (run row36653Orientation.signs 6 0x504140864063605243806430)) = box36653_8_gram399_run8 := by decide +kernel

private theorem box36653_8_gram399_run : box36653_8_gram398_left.bind (run row36653Orientation.signs 14 0x504140864063605243806430652065a8a64360524051658054804380) = box36653_8_gram399_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x504140864063605243806430652065a8a64360524051658054804380 box36653_8_gram399_run0_eq (box36653_8_gram399_run8_eq)

def box36653_8_gram399 : Tree 11 := .close 14 0x504140864063605243806430652065a8a64360524051658054804380
private theorem box36653_8_gram399_checked : box36653_8_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram398_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram399_run (by decide +kernel)

private def box36653_8_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram398_right.bind (run row36653Orientation.signs 8 0x504154606430652065a84085a643605240516580548043806520))).map Grid.toRows)
private def box36653_8_gram400_run0 : Option (Grid 11) := box36653_8_gram400_run0Rows.map Grid.ofRows
private theorem box36653_8_gram400_run0_eq : (box36653_8_gram398_right.bind (run row36653Orientation.signs 8 0x504154606430652065a84085a643605240516580548043806520)) = box36653_8_gram400_run0 := by decide +kernel

private def box36653_8_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram400_run0.bind (run row36653Orientation.signs 5 0x504154606430652065a8))).map Grid.toRows)
private def box36653_8_gram400_run8 : Option (Grid 11) := box36653_8_gram400_run8Rows.map Grid.ofRows
private theorem box36653_8_gram400_run8_eq : (box36653_8_gram400_run0.bind (run row36653Orientation.signs 5 0x504154606430652065a8)) = box36653_8_gram400_run8 := by decide +kernel

private theorem box36653_8_gram400_run : box36653_8_gram398_right.bind (run row36653Orientation.signs 13 0x504154606430652065a84085a643605240516580548043806520) = box36653_8_gram400_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x504154606430652065a84085a643605240516580548043806520 box36653_8_gram400_run0_eq (box36653_8_gram400_run8_eq)

def box36653_8_gram400 : Tree 11 := .close 13 0x504154606430652065a84085a643605240516580548043806520
private theorem box36653_8_gram400_checked : box36653_8_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram398_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram400_run (by decide +kernel)

def box36653_8_gram398 : Tree 11 := .split 10 0x6052405165205410605265204085605240516580 0 8 (122349429750258) box36653_8_gram399 box36653_8_gram400
private theorem box36653_8_gram398_checked : box36653_8_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram388_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram398_run box36653_8_gram398_left_eq box36653_8_gram398_right_eq box36653_8_gram399_checked box36653_8_gram400_checked

def box36653_8_gram388 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram389 box36653_8_gram398
private theorem box36653_8_gram388_checked : box36653_8_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram386_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram388_run box36653_8_gram388_left_eq box36653_8_gram388_right_eq box36653_8_gram389_checked box36653_8_gram398_checked

def box36653_8_gram386 : Tree 11 := .split 1 0x4380 5 8 (-147595126341609) box36653_8_gram387 box36653_8_gram388
private theorem box36653_8_gram386_checked : box36653_8_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram385_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram386_run box36653_8_gram386_left_eq box36653_8_gram386_right_eq box36653_8_gram387_checked box36653_8_gram388_checked

private def box36653_8_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram385_right.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a354645360524051438053608150652061205410408553625062805260524051658082308130))).map Grid.toRows)
private def box36653_8_gram401_run0 : Option (Grid 11) := box36653_8_gram401_run0Rows.map Grid.ofRows
private theorem box36653_8_gram401_run0_eq : (box36653_8_gram385_right.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a354645360524051438053608150652061205410408553625062805260524051658082308130)) = box36653_8_gram401_run0 := by decide +kernel

private def box36653_8_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram401_run0.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a3546453605240514380536081506520612054104085))).map Grid.toRows)
private def box36653_8_gram401_run8 : Option (Grid 11) := box36653_8_gram401_run8Rows.map Grid.ofRows
private theorem box36653_8_gram401_run8_eq : (box36653_8_gram401_run0.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a3546453605240514380536081506520612054104085)) = box36653_8_gram401_run8 := by decide +kernel

private def box36653_8_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram401_run8.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a35464536052))).map Grid.toRows)
private def box36653_8_gram401_run16 : Option (Grid 11) := box36653_8_gram401_run16Rows.map Grid.ofRows
private theorem box36653_8_gram401_run16_eq : (box36653_8_gram401_run8.bind (run row36653Orientation.signs 8 0x105454634063605240515431536043603160652053a46184a35464536052)) = box36653_8_gram401_run16 := by decide +kernel

private def box36653_8_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram401_run16.bind (run row36653Orientation.signs 7 0x1054546340636052405154315360))).map Grid.toRows)
private def box36653_8_gram401_run24 : Option (Grid 11) := box36653_8_gram401_run24Rows.map Grid.ofRows
private theorem box36653_8_gram401_run24_eq : (box36653_8_gram401_run16.bind (run row36653Orientation.signs 7 0x1054546340636052405154315360)) = box36653_8_gram401_run24 := by decide +kernel

private theorem box36653_8_gram401_run : box36653_8_gram385_right.bind (run row36653Orientation.signs 31 0x105454634063605240515431536043603160652053a46184a354645360524051438053608150652061205410408553625062805260524051658082308130) = box36653_8_gram401_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x105454634063605240515431536043603160652053a46184a354645360524051438053608150652061205410408553625062805260524051658082308130 box36653_8_gram401_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x105454634063605240515431536043603160652053a46184a3546453605240514380536081506520612054104085 box36653_8_gram401_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x105454634063605240515431536043603160652053a46184a35464536052 box36653_8_gram401_run16_eq (box36653_8_gram401_run24_eq)))

def box36653_8_gram401 : Tree 11 := .close 31 0x105454634063605240515431536043603160652053a46184a354645360524051438053608150652061205410408553625062805260524051658082308130
private theorem box36653_8_gram401_checked : box36653_8_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram385_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram401_run (by decide +kernel)

def box36653_8_gram385 : Tree 11 := .split 0 0x0 0 8 (147595126341609) box36653_8_gram386 box36653_8_gram401
private theorem box36653_8_gram385_checked : box36653_8_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram385_run box36653_8_gram385_left_eq box36653_8_gram385_right_eq box36653_8_gram386_checked box36653_8_gram401_checked

def box36653_8_gram339 : Tree 11 := .split 0 0x0 0 5 (147595126341609) box36653_8_gram340 box36653_8_gram385
theorem box36653_8_gram339_checked : box36653_8_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram338_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram339_run box36653_8_gram339_left_eq box36653_8_gram339_right_eq box36653_8_gram340_checked box36653_8_gram385_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
