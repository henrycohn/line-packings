module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_7_gram411_run : box27031_7_gram343_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram343_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram343_right

private def box27031_7_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram343_right 0 0 0 7 (88298215806606) false).map Grid.toRows)
private def box27031_7_gram411_left : Option (Grid 12) := box27031_7_gram411_leftRows.map Grid.ofRows
private theorem box27031_7_gram411_left_eq : splitChild? row27031Orientation.signs box27031_7_gram343_right 0 0 0 7 (88298215806606) false = box27031_7_gram411_left := by decide +kernel

private def box27031_7_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram343_right 0 0 0 7 (88298215806606) true).map Grid.toRows)
private def box27031_7_gram411_right : Option (Grid 12) := box27031_7_gram411_rightRows.map Grid.ofRows
private theorem box27031_7_gram411_right_eq : splitChild? row27031Orientation.signs box27031_7_gram343_right 0 0 0 7 (88298215806606) true = box27031_7_gram411_right := by decide +kernel

private def box27031_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram411_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram412_run0 : Option (Grid 12) := box27031_7_gram412_run0Rows.map Grid.ofRows
private theorem box27031_7_gram412_run0_eq : (box27031_7_gram411_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram412_run0 := by decide +kernel

private theorem box27031_7_gram412_run : box27031_7_gram411_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram412_run0 :=
  box27031_7_gram412_run0_eq

private def box27031_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram412_run0 0 0 0 10 (29257607385174) false).map Grid.toRows)
private def box27031_7_gram412_left : Option (Grid 12) := box27031_7_gram412_leftRows.map Grid.ofRows
private theorem box27031_7_gram412_left_eq : splitChild? row27031Orientation.signs box27031_7_gram412_run0 0 0 0 10 (29257607385174) false = box27031_7_gram412_left := by decide +kernel

private def box27031_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram412_run0 0 0 0 10 (29257607385174) true).map Grid.toRows)
private def box27031_7_gram412_right : Option (Grid 12) := box27031_7_gram412_rightRows.map Grid.ofRows
private theorem box27031_7_gram412_right_eq : splitChild? row27031Orientation.signs box27031_7_gram412_run0 0 0 0 10 (29257607385174) true = box27031_7_gram412_right := by decide +kernel

private def box27031_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410))).map Grid.toRows)
private def box27031_7_gram413_run0 : Option (Grid 12) := box27031_7_gram413_run0Rows.map Grid.ofRows
private theorem box27031_7_gram413_run0_eq : (box27031_7_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410)) = box27031_7_gram413_run0 := by decide +kernel

private theorem box27031_7_gram413_run : box27031_7_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410) = box27031_7_gram413_run0 :=
  box27031_7_gram413_run0_eq

private def box27031_7_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram413_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram413_left : Option (Grid 12) := box27031_7_gram413_leftRows.map Grid.ofRows
private theorem box27031_7_gram413_left_eq : splitChild? row27031Orientation.signs box27031_7_gram413_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram413_left := by decide +kernel

private def box27031_7_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram413_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram413_right : Option (Grid 12) := box27031_7_gram413_rightRows.map Grid.ofRows
private theorem box27031_7_gram413_right_eq : splitChild? row27031Orientation.signs box27031_7_gram413_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram413_right := by decide +kernel

private def box27031_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram413_left.bind (run row27031Orientation.signs 32 0x907292a790a470a4a974a274423174a042a0a480a270321090a770a4a974804384a0a480804384a0804384a0847021304210321087a0213080a332a0a340a497a470))).map Grid.toRows)
private def box27031_7_gram414_run0 : Option (Grid 12) := box27031_7_gram414_run0Rows.map Grid.ofRows
private theorem box27031_7_gram414_run0_eq : (box27031_7_gram413_left.bind (run row27031Orientation.signs 32 0x907292a790a470a4a974a274423174a042a0a480a270321090a770a4a974804384a0a480804384a0804384a0847021304210321087a0213080a332a0a340a497a470)) = box27031_7_gram414_run0 := by decide +kernel

private def box27031_7_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram414_run0.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_7_gram414_run32 : Option (Grid 12) := box27031_7_gram414_run32Rows.map Grid.ofRows
private theorem box27031_7_gram414_run32_eq : (box27031_7_gram414_run0.bind (run row27031Orientation.signs 1 0x9072)) = box27031_7_gram414_run32 := by decide +kernel

private theorem box27031_7_gram414_run : box27031_7_gram413_left.bind (run row27031Orientation.signs 33 0x907292a790a470a4a974a274423174a042a0a480a270321090a770a4a974804384a0a480804384a0804384a0847021304210321087a0213080a332a0a340a497a470) = box27031_7_gram414_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x907292a790a470a4a974a274423174a042a0a480a270321090a770a4a974804384a0a480804384a0804384a0847021304210321087a0213080a332a0a340a497a470 box27031_7_gram414_run0_eq (box27031_7_gram414_run32_eq)

def box27031_7_gram414 : Tree 12 := .close 33 0x907292a790a470a4a974a274423174a042a0a480a270321090a770a4a974804384a0a480804384a0804384a0847021304210321087a0213080a332a0a340a497a470
private theorem box27031_7_gram414_checked : box27031_7_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram413_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram414_run (by decide +kernel)

private def box27031_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram413_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470))).map Grid.toRows)
private def box27031_7_gram415_run0 : Option (Grid 12) := box27031_7_gram415_run0Rows.map Grid.ofRows
private theorem box27031_7_gram415_run0_eq : (box27031_7_gram413_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470)) = box27031_7_gram415_run0 := by decide +kernel

private theorem box27031_7_gram415_run : box27031_7_gram413_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470) = box27031_7_gram415_run0 :=
  box27031_7_gram415_run0_eq

def box27031_7_gram415 : Tree 12 := .close 7 0x40a8804384a084708043a4708470
private theorem box27031_7_gram415_checked : box27031_7_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram415_run (by decide +kernel)

def box27031_7_gram413 : Tree 12 := .split 4 0x87a080a3a430a410 4 7 (-67545793703079) box27031_7_gram414 box27031_7_gram415
private theorem box27031_7_gram413_checked : box27031_7_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram412_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram413_run box27031_7_gram413_left_eq box27031_7_gram413_right_eq box27031_7_gram414_checked box27031_7_gram415_checked

private def box27031_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram412_right.bind (run row27031Orientation.signs 10 0x423142103210213032107130213073a032a0a430))).map Grid.toRows)
private def box27031_7_gram416_run0 : Option (Grid 12) := box27031_7_gram416_run0Rows.map Grid.ofRows
private theorem box27031_7_gram416_run0_eq : (box27031_7_gram412_right.bind (run row27031Orientation.signs 10 0x423142103210213032107130213073a032a0a430)) = box27031_7_gram416_run0 := by decide +kernel

private theorem box27031_7_gram416_run : box27031_7_gram412_right.bind (run row27031Orientation.signs 10 0x423142103210213032107130213073a032a0a430) = box27031_7_gram416_run0 :=
  box27031_7_gram416_run0_eq

private def box27031_7_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram416_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram416_left : Option (Grid 12) := box27031_7_gram416_leftRows.map Grid.ofRows
private theorem box27031_7_gram416_left_eq : splitChild? row27031Orientation.signs box27031_7_gram416_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram416_left := by decide +kernel

private def box27031_7_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram416_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram416_right : Option (Grid 12) := box27031_7_gram416_rightRows.map Grid.ofRows
private theorem box27031_7_gram416_right_eq : splitChild? row27031Orientation.signs box27031_7_gram416_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram416_right := by decide +kernel

private def box27031_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram416_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_7_gram417_run0 : Option (Grid 12) := box27031_7_gram417_run0Rows.map Grid.ofRows
private theorem box27031_7_gram417_run0_eq : (box27031_7_gram416_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_7_gram417_run0 := by decide +kernel

private theorem box27031_7_gram417_run : box27031_7_gram416_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_7_gram417_run0 :=
  box27031_7_gram417_run0_eq

private def box27031_7_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram417_run0 0 0 0 7 (54722408639693) false).map Grid.toRows)
private def box27031_7_gram417_left : Option (Grid 12) := box27031_7_gram417_leftRows.map Grid.ofRows
private theorem box27031_7_gram417_left_eq : splitChild? row27031Orientation.signs box27031_7_gram417_run0 0 0 0 7 (54722408639693) false = box27031_7_gram417_left := by decide +kernel

private def box27031_7_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram417_run0 0 0 0 7 (54722408639693) true).map Grid.toRows)
private def box27031_7_gram417_right : Option (Grid 12) := box27031_7_gram417_rightRows.map Grid.ofRows
private theorem box27031_7_gram417_right_eq : splitChild? row27031Orientation.signs box27031_7_gram417_run0 0 0 0 7 (54722408639693) true = box27031_7_gram417_right := by decide +kernel

private def box27031_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram417_left.bind (run row27031Orientation.signs 23 0x40324231324021404297927442317420321042979274423121303210429792744231213032102130427032707340))).map Grid.toRows)
private def box27031_7_gram418_run0 : Option (Grid 12) := box27031_7_gram418_run0Rows.map Grid.ofRows
private theorem box27031_7_gram418_run0_eq : (box27031_7_gram417_left.bind (run row27031Orientation.signs 23 0x40324231324021404297927442317420321042979274423121303210429792744231213032102130427032707340)) = box27031_7_gram418_run0 := by decide +kernel

private theorem box27031_7_gram418_run : box27031_7_gram417_left.bind (run row27031Orientation.signs 23 0x40324231324021404297927442317420321042979274423121303210429792744231213032102130427032707340) = box27031_7_gram418_run0 :=
  box27031_7_gram418_run0_eq

def box27031_7_gram418 : Tree 12 := .close 23 0x40324231324021404297927442317420321042979274423121303210429792744231213032102130427032707340
private theorem box27031_7_gram418_checked : box27031_7_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram417_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram418_run (by decide +kernel)

private def box27031_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram417_right.bind (run row27031Orientation.signs 9 0x321021303210213032102130427032707340))).map Grid.toRows)
private def box27031_7_gram419_run0 : Option (Grid 12) := box27031_7_gram419_run0Rows.map Grid.ofRows
private theorem box27031_7_gram419_run0_eq : (box27031_7_gram417_right.bind (run row27031Orientation.signs 9 0x321021303210213032102130427032707340)) = box27031_7_gram419_run0 := by decide +kernel

private theorem box27031_7_gram419_run : box27031_7_gram417_right.bind (run row27031Orientation.signs 9 0x321021303210213032102130427032707340) = box27031_7_gram419_run0 :=
  box27031_7_gram419_run0_eq

private def box27031_7_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram419_run0 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram419_left : Option (Grid 12) := box27031_7_gram419_leftRows.map Grid.ofRows
private theorem box27031_7_gram419_left_eq : splitChild? row27031Orientation.signs box27031_7_gram419_run0 0 0 0 10 (52857705163089) false = box27031_7_gram419_left := by decide +kernel

private def box27031_7_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram419_run0 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram419_right : Option (Grid 12) := box27031_7_gram419_rightRows.map Grid.ofRows
private theorem box27031_7_gram419_right_eq : splitChild? row27031Orientation.signs box27031_7_gram419_run0 0 0 0 10 (52857705163089) true = box27031_7_gram419_right := by decide +kernel

private def box27031_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram419_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram420_run0 : Option (Grid 12) := box27031_7_gram420_run0Rows.map Grid.ofRows
private theorem box27031_7_gram420_run0_eq : (box27031_7_gram419_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram420_run0 := by decide +kernel

private theorem box27031_7_gram420_run : box27031_7_gram419_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram420_run0 :=
  box27031_7_gram420_run0_eq

private def box27031_7_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram420_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box27031_7_gram420_left : Option (Grid 12) := box27031_7_gram420_leftRows.map Grid.ofRows
private theorem box27031_7_gram420_left_eq : splitChild? row27031Orientation.signs box27031_7_gram420_run0 0 0 4 7 (-90745389818229) false = box27031_7_gram420_left := by decide +kernel

private def box27031_7_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram420_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box27031_7_gram420_right : Option (Grid 12) := box27031_7_gram420_rightRows.map Grid.ofRows
private theorem box27031_7_gram420_right_eq : splitChild? row27031Orientation.signs box27031_7_gram420_run0 0 0 4 7 (-90745389818229) true = box27031_7_gram420_right := by decide +kernel

private def box27031_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram420_left.bind (run row27031Orientation.signs 11 0x709490749043907292a19341a140a9749174a4707140))).map Grid.toRows)
private def box27031_7_gram421_run0 : Option (Grid 12) := box27031_7_gram421_run0Rows.map Grid.ofRows
private theorem box27031_7_gram421_run0_eq : (box27031_7_gram420_left.bind (run row27031Orientation.signs 11 0x709490749043907292a19341a140a9749174a4707140)) = box27031_7_gram421_run0 := by decide +kernel

private theorem box27031_7_gram421_run : box27031_7_gram420_left.bind (run row27031Orientation.signs 11 0x709490749043907292a19341a140a9749174a4707140) = box27031_7_gram421_run0 :=
  box27031_7_gram421_run0_eq

def box27031_7_gram421 : Tree 12 := .close 11 0x709490749043907292a19341a140a9749174a4707140
private theorem box27031_7_gram421_checked : box27031_7_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram421_run (by decide +kernel)

private def box27031_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram420_right.bind (run row27031Orientation.signs 9 0x40324231324021404297927442a0a4704270))).map Grid.toRows)
private def box27031_7_gram422_run0 : Option (Grid 12) := box27031_7_gram422_run0Rows.map Grid.ofRows
private theorem box27031_7_gram422_run0_eq : (box27031_7_gram420_right.bind (run row27031Orientation.signs 9 0x40324231324021404297927442a0a4704270)) = box27031_7_gram422_run0 := by decide +kernel

private theorem box27031_7_gram422_run : box27031_7_gram420_right.bind (run row27031Orientation.signs 9 0x40324231324021404297927442a0a4704270) = box27031_7_gram422_run0 :=
  box27031_7_gram422_run0_eq

def box27031_7_gram422 : Tree 12 := .close 9 0x40324231324021404297927442a0a4704270
private theorem box27031_7_gram422_checked : box27031_7_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram422_run (by decide +kernel)

def box27031_7_gram420 : Tree 12 := .split 1 0xa270 4 7 (-90745389818229) box27031_7_gram421 box27031_7_gram422
private theorem box27031_7_gram420_checked : box27031_7_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram419_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram420_run box27031_7_gram420_left_eq box27031_7_gram420_right_eq box27031_7_gram421_checked box27031_7_gram422_checked

private def box27031_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram419_right.bind (run row27031Orientation.signs 21 0xa051504154a050a454a1a45154a0a140a4515021a14021404297a451a14092a7a974a451a470a270a120))).map Grid.toRows)
private def box27031_7_gram423_run0 : Option (Grid 12) := box27031_7_gram423_run0Rows.map Grid.ofRows
private theorem box27031_7_gram423_run0_eq : (box27031_7_gram419_right.bind (run row27031Orientation.signs 21 0xa051504154a050a454a1a45154a0a140a4515021a14021404297a451a14092a7a974a451a470a270a120)) = box27031_7_gram423_run0 := by decide +kernel

private theorem box27031_7_gram423_run : box27031_7_gram419_right.bind (run row27031Orientation.signs 21 0xa051504154a050a454a1a45154a0a140a4515021a14021404297a451a14092a7a974a451a470a270a120) = box27031_7_gram423_run0 :=
  box27031_7_gram423_run0_eq

def box27031_7_gram423 : Tree 12 := .close 21 0xa051504154a050a454a1a45154a0a140a4515021a14021404297a451a14092a7a974a451a470a270a120
private theorem box27031_7_gram423_checked : box27031_7_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram419_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram423_run (by decide +kernel)

def box27031_7_gram419 : Tree 12 := .split 9 0x321021303210213032102130427032707340 0 10 (52857705163089) box27031_7_gram420 box27031_7_gram423
private theorem box27031_7_gram419_checked : box27031_7_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram417_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram419_run box27031_7_gram419_left_eq box27031_7_gram419_right_eq box27031_7_gram420_checked box27031_7_gram423_checked

def box27031_7_gram417 : Tree 12 := .split 2 0x73417140 0 7 (54722408639693) box27031_7_gram418 box27031_7_gram419
private theorem box27031_7_gram417_checked : box27031_7_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram416_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram417_run box27031_7_gram417_left_eq box27031_7_gram417_right_eq box27031_7_gram418_checked box27031_7_gram419_checked

private def box27031_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram416_right.bind (run row27031Orientation.signs 18 0x914393419143934190312130914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_7_gram424_run0 : Option (Grid 12) := box27031_7_gram424_run0Rows.map Grid.ofRows
private theorem box27031_7_gram424_run0_eq : (box27031_7_gram416_right.bind (run row27031Orientation.signs 18 0x914393419143934190312130914393419143904393419143934132707340917473417140)) = box27031_7_gram424_run0 := by decide +kernel

private theorem box27031_7_gram424_run : box27031_7_gram416_right.bind (run row27031Orientation.signs 18 0x914393419143934190312130914393419143904393419143934132707340917473417140) = box27031_7_gram424_run0 :=
  box27031_7_gram424_run0_eq

private def box27031_7_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram424_run0 0 0 0 7 (54722408639693) false).map Grid.toRows)
private def box27031_7_gram424_left : Option (Grid 12) := box27031_7_gram424_leftRows.map Grid.ofRows
private theorem box27031_7_gram424_left_eq : splitChild? row27031Orientation.signs box27031_7_gram424_run0 0 0 0 7 (54722408639693) false = box27031_7_gram424_left := by decide +kernel

private def box27031_7_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram424_run0 0 0 0 7 (54722408639693) true).map Grid.toRows)
private def box27031_7_gram424_right : Option (Grid 12) := box27031_7_gram424_rightRows.map Grid.ofRows
private theorem box27031_7_gram424_right_eq : splitChild? row27031Orientation.signs box27031_7_gram424_run0 0 0 0 7 (54722408639693) true = box27031_7_gram424_right := by decide +kernel

private def box27031_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram424_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210))).map Grid.toRows)
private def box27031_7_gram425_run0 : Option (Grid 12) := box27031_7_gram425_run0Rows.map Grid.ofRows
private theorem box27031_7_gram425_run0_eq : (box27031_7_gram424_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210)) = box27031_7_gram425_run0 := by decide +kernel

private theorem box27031_7_gram425_run : box27031_7_gram424_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210) = box27031_7_gram425_run0 :=
  box27031_7_gram425_run0_eq

def box27031_7_gram425 : Tree 12 := .close 10 0x9043937290727032904192313270734073203210
private theorem box27031_7_gram425_checked : box27031_7_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram424_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram425_run (by decide +kernel)

private def box27031_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram424_right.bind (run row27031Orientation.signs 7 0x9140914390729341904192313210))).map Grid.toRows)
private def box27031_7_gram426_run0 : Option (Grid 12) := box27031_7_gram426_run0Rows.map Grid.ofRows
private theorem box27031_7_gram426_run0_eq : (box27031_7_gram424_right.bind (run row27031Orientation.signs 7 0x9140914390729341904192313210)) = box27031_7_gram426_run0 := by decide +kernel

private theorem box27031_7_gram426_run : box27031_7_gram424_right.bind (run row27031Orientation.signs 7 0x9140914390729341904192313210) = box27031_7_gram426_run0 :=
  box27031_7_gram426_run0_eq

def box27031_7_gram426 : Tree 12 := .close 7 0x9140914390729341904192313210
private theorem box27031_7_gram426_checked : box27031_7_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram424_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram426_run (by decide +kernel)

def box27031_7_gram424 : Tree 12 := .split 18 0x914393419143934190312130914393419143904393419143934132707340917473417140 0 7 (54722408639693) box27031_7_gram425 box27031_7_gram426
private theorem box27031_7_gram424_checked : box27031_7_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram416_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram424_run box27031_7_gram424_left_eq box27031_7_gram424_right_eq box27031_7_gram425_checked box27031_7_gram426_checked

def box27031_7_gram416 : Tree 12 := .split 10 0x423142103210213032107130213073a032a0a430 4 7 (-67545793703079) box27031_7_gram417 box27031_7_gram424
private theorem box27031_7_gram416_checked : box27031_7_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram412_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram416_run box27031_7_gram416_left_eq box27031_7_gram416_right_eq box27031_7_gram417_checked box27031_7_gram424_checked

def box27031_7_gram412 : Tree 12 := .split 1 0x7340 0 10 (29257607385174) box27031_7_gram413 box27031_7_gram416
private theorem box27031_7_gram412_checked : box27031_7_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram411_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram412_run box27031_7_gram412_left_eq box27031_7_gram412_right_eq box27031_7_gram413_checked box27031_7_gram416_checked

private theorem box27031_7_gram427_run : box27031_7_gram411_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram411_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram411_right

private def box27031_7_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram411_right 0 0 0 10 (29257607385174) false).map Grid.toRows)
private def box27031_7_gram427_left : Option (Grid 12) := box27031_7_gram427_leftRows.map Grid.ofRows
private theorem box27031_7_gram427_left_eq : splitChild? row27031Orientation.signs box27031_7_gram411_right 0 0 0 10 (29257607385174) false = box27031_7_gram427_left := by decide +kernel

private def box27031_7_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram411_right 0 0 0 10 (29257607385174) true).map Grid.toRows)
private def box27031_7_gram427_right : Option (Grid 12) := box27031_7_gram427_rightRows.map Grid.ofRows
private theorem box27031_7_gram427_right_eq : splitChild? row27031Orientation.signs box27031_7_gram411_right 0 0 0 10 (29257607385174) true = box27031_7_gram427_right := by decide +kernel

private def box27031_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram427_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310))).map Grid.toRows)
private def box27031_7_gram428_run0 : Option (Grid 12) := box27031_7_gram428_run0Rows.map Grid.ofRows
private theorem box27031_7_gram428_run0_eq : (box27031_7_gram427_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310)) = box27031_7_gram428_run0 := by decide +kernel

private theorem box27031_7_gram428_run : box27031_7_gram427_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310) = box27031_7_gram428_run0 :=
  box27031_7_gram428_run0_eq

private def box27031_7_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram428_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram428_left : Option (Grid 12) := box27031_7_gram428_leftRows.map Grid.ofRows
private theorem box27031_7_gram428_left_eq : splitChild? row27031Orientation.signs box27031_7_gram428_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram428_left := by decide +kernel

private def box27031_7_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram428_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram428_right : Option (Grid 12) := box27031_7_gram428_rightRows.map Grid.ofRows
private theorem box27031_7_gram428_right_eq : splitChild? row27031Orientation.signs box27031_7_gram428_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram428_right := by decide +kernel

private def box27031_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram428_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_7_gram429_run0 : Option (Grid 12) := box27031_7_gram429_run0Rows.map Grid.ofRows
private theorem box27031_7_gram429_run0_eq : (box27031_7_gram428_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_7_gram429_run0 := by decide +kernel

private theorem box27031_7_gram429_run : box27031_7_gram428_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_7_gram429_run0 :=
  box27031_7_gram429_run0_eq

private def box27031_7_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram429_run0 0 0 0 7 (121212893144646) false).map Grid.toRows)
private def box27031_7_gram429_left : Option (Grid 12) := box27031_7_gram429_leftRows.map Grid.ofRows
private theorem box27031_7_gram429_left_eq : splitChild? row27031Orientation.signs box27031_7_gram429_run0 0 0 0 7 (121212893144646) false = box27031_7_gram429_left := by decide +kernel

private def box27031_7_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram429_run0 0 0 0 7 (121212893144646) true).map Grid.toRows)
private def box27031_7_gram429_right : Option (Grid 12) := box27031_7_gram429_rightRows.map Grid.ofRows
private theorem box27031_7_gram429_right_eq : splitChild? row27031Orientation.signs box27031_7_gram429_run0 0 0 0 7 (121212893144646) true = box27031_7_gram429_right := by decide +kernel

private def box27031_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram429_left.bind (run row27031Orientation.signs 4 0x9174a47071407130))).map Grid.toRows)
private def box27031_7_gram430_run0 : Option (Grid 12) := box27031_7_gram430_run0Rows.map Grid.ofRows
private theorem box27031_7_gram430_run0_eq : (box27031_7_gram429_left.bind (run row27031Orientation.signs 4 0x9174a47071407130)) = box27031_7_gram430_run0 := by decide +kernel

private theorem box27031_7_gram430_run : box27031_7_gram429_left.bind (run row27031Orientation.signs 4 0x9174a47071407130) = box27031_7_gram430_run0 :=
  box27031_7_gram430_run0_eq

private def box27031_7_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram430_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram430_left : Option (Grid 12) := box27031_7_gram430_leftRows.map Grid.ofRows
private theorem box27031_7_gram430_left_eq : splitChild? row27031Orientation.signs box27031_7_gram430_run0 0 0 0 10 (5657509607259) false = box27031_7_gram430_left := by decide +kernel

private def box27031_7_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram430_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram430_right : Option (Grid 12) := box27031_7_gram430_rightRows.map Grid.ofRows
private theorem box27031_7_gram430_right_eq : splitChild? row27031Orientation.signs box27031_7_gram430_run0 0 0 0 10 (5657509607259) true = box27031_7_gram430_right := by decide +kernel

private def box27031_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram430_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_7_gram431_run0 : Option (Grid 12) := box27031_7_gram431_run0Rows.map Grid.ofRows
private theorem box27031_7_gram431_run0_eq : (box27031_7_gram430_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_7_gram431_run0 := by decide +kernel

private theorem box27031_7_gram431_run : box27031_7_gram430_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_7_gram431_run0 :=
  box27031_7_gram431_run0_eq

def box27031_7_gram431 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_7_gram431_checked : box27031_7_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram430_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram431_run (by decide +kernel)

private def box27031_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram430_right.bind (run row27031Orientation.signs 22 0x7420429792a1a97171407420429792a1a97121a0a180804384a0804384a080a342a0a470a270a340a140a310))).map Grid.toRows)
private def box27031_7_gram432_run0 : Option (Grid 12) := box27031_7_gram432_run0Rows.map Grid.ofRows
private theorem box27031_7_gram432_run0_eq : (box27031_7_gram430_right.bind (run row27031Orientation.signs 22 0x7420429792a1a97171407420429792a1a97121a0a180804384a0804384a080a342a0a470a270a340a140a310)) = box27031_7_gram432_run0 := by decide +kernel

private theorem box27031_7_gram432_run : box27031_7_gram430_right.bind (run row27031Orientation.signs 22 0x7420429792a1a97171407420429792a1a97121a0a180804384a0804384a080a342a0a470a270a340a140a310) = box27031_7_gram432_run0 :=
  box27031_7_gram432_run0_eq

def box27031_7_gram432 : Tree 12 := .close 22 0x7420429792a1a97171407420429792a1a97121a0a180804384a0804384a080a342a0a470a270a340a140a310
private theorem box27031_7_gram432_checked : box27031_7_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram430_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram432_run (by decide +kernel)

def box27031_7_gram430 : Tree 12 := .split 4 0x9174a47071407130 0 10 (5657509607259) box27031_7_gram431 box27031_7_gram432
private theorem box27031_7_gram430_checked : box27031_7_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram429_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram430_run box27031_7_gram430_left_eq box27031_7_gram430_right_eq box27031_7_gram431_checked box27031_7_gram432_checked

private def box27031_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram429_right.bind (run row27031Orientation.signs 12 0x42a0a4704230a2703270734070a273417140713073a0a270))).map Grid.toRows)
private def box27031_7_gram433_run0 : Option (Grid 12) := box27031_7_gram433_run0Rows.map Grid.ofRows
private theorem box27031_7_gram433_run0_eq : (box27031_7_gram429_right.bind (run row27031Orientation.signs 12 0x42a0a4704230a2703270734070a273417140713073a0a270)) = box27031_7_gram433_run0 := by decide +kernel

private theorem box27031_7_gram433_run : box27031_7_gram429_right.bind (run row27031Orientation.signs 12 0x42a0a4704230a2703270734070a273417140713073a0a270) = box27031_7_gram433_run0 :=
  box27031_7_gram433_run0_eq

private def box27031_7_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram433_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram433_left : Option (Grid 12) := box27031_7_gram433_leftRows.map Grid.ofRows
private theorem box27031_7_gram433_left_eq : splitChild? row27031Orientation.signs box27031_7_gram433_run0 0 0 0 10 (5657509607259) false = box27031_7_gram433_left := by decide +kernel

private def box27031_7_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram433_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram433_right : Option (Grid 12) := box27031_7_gram433_rightRows.map Grid.ofRows
private theorem box27031_7_gram433_right_eq : splitChild? row27031Orientation.signs box27031_7_gram433_run0 0 0 0 10 (5657509607259) true = box27031_7_gram433_right := by decide +kernel

private def box27031_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram433_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97121a0a140a4204297927491744297927442a0a470a270))).map Grid.toRows)
private def box27031_7_gram434_run0 : Option (Grid 12) := box27031_7_gram434_run0Rows.map Grid.ofRows
private theorem box27031_7_gram434_run0_eq : (box27031_7_gram433_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97121a0a140a4204297927491744297927442a0a470a270)) = box27031_7_gram434_run0 := by decide +kernel

private theorem box27031_7_gram434_run : box27031_7_gram433_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97121a0a140a4204297927491744297927442a0a470a270) = box27031_7_gram434_run0 :=
  box27031_7_gram434_run0_eq

def box27031_7_gram434 : Tree 12 := .close 15 0x7420429792a1a97121a0a140a4204297927491744297927442a0a470a270
private theorem box27031_7_gram434_checked : box27031_7_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram433_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram434_run (by decide +kernel)

private def box27031_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram433_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2))).map Grid.toRows)
private def box27031_7_gram435_run0 : Option (Grid 12) := box27031_7_gram435_run0Rows.map Grid.ofRows
private theorem box27031_7_gram435_run0_eq : (box27031_7_gram433_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2)) = box27031_7_gram435_run0 := by decide +kernel

private theorem box27031_7_gram435_run : box27031_7_gram433_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2) = box27031_7_gram435_run0 :=
  box27031_7_gram435_run0_eq

def box27031_7_gram435 : Tree 12 := .close 5 0x742042979274427070a2
private theorem box27031_7_gram435_checked : box27031_7_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram435_run (by decide +kernel)

def box27031_7_gram433 : Tree 12 := .split 12 0x42a0a4704230a2703270734070a273417140713073a0a270 0 10 (5657509607259) box27031_7_gram434 box27031_7_gram435
private theorem box27031_7_gram433_checked : box27031_7_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram429_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram433_run box27031_7_gram433_left_eq box27031_7_gram433_right_eq box27031_7_gram434_checked box27031_7_gram435_checked

def box27031_7_gram429 : Tree 12 := .split 2 0x42977340 0 7 (121212893144646) box27031_7_gram430 box27031_7_gram433
private theorem box27031_7_gram429_checked : box27031_7_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram428_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram429_run box27031_7_gram429_left_eq box27031_7_gram429_right_eq box27031_7_gram430_checked box27031_7_gram433_checked

private def box27031_7_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram428_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_7_gram436_run0 : Option (Grid 12) := box27031_7_gram436_run0Rows.map Grid.ofRows
private theorem box27031_7_gram436_run0_eq : (box27031_7_gram428_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_7_gram436_run0 := by decide +kernel

private theorem box27031_7_gram436_run : box27031_7_gram428_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_7_gram436_run0 :=
  box27031_7_gram436_run0_eq

private def box27031_7_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram436_run0 0 0 0 7 (121212893144646) false).map Grid.toRows)
private def box27031_7_gram436_left : Option (Grid 12) := box27031_7_gram436_leftRows.map Grid.ofRows
private theorem box27031_7_gram436_left_eq : splitChild? row27031Orientation.signs box27031_7_gram436_run0 0 0 0 7 (121212893144646) false = box27031_7_gram436_left := by decide +kernel

private def box27031_7_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram436_run0 0 0 0 7 (121212893144646) true).map Grid.toRows)
private def box27031_7_gram436_right : Option (Grid 12) := box27031_7_gram436_rightRows.map Grid.ofRows
private theorem box27031_7_gram436_right_eq : splitChild? row27031Orientation.signs box27031_7_gram436_run0 0 0 0 7 (121212893144646) true = box27031_7_gram436_right := by decide +kernel

private def box27031_7_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram436_left.bind (run row27031Orientation.signs 32 0x807484937042934187a074a042a0a48091809840742042979874a27492749174a074907481438043907284a074a0a480847087409274804387a084a04270a4838073847187a042a0a470a4308073a37073407341a27071407130))).map Grid.toRows)
private def box27031_7_gram437_run0 : Option (Grid 12) := box27031_7_gram437_run0Rows.map Grid.ofRows
private theorem box27031_7_gram437_run0_eq : (box27031_7_gram436_left.bind (run row27031Orientation.signs 32 0x807484937042934187a074a042a0a48091809840742042979874a27492749174a074907481438043907284a074a0a480847087409274804387a084a04270a4838073847187a042a0a470a4308073a37073407341a27071407130)) = box27031_7_gram437_run0 := by decide +kernel

private def box27031_7_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram437_run0.bind (run row27031Orientation.signs 13 0x807484937042934187a074a042a0a48091809840742042979874))).map Grid.toRows)
private def box27031_7_gram437_run32 : Option (Grid 12) := box27031_7_gram437_run32Rows.map Grid.ofRows
private theorem box27031_7_gram437_run32_eq : (box27031_7_gram437_run0.bind (run row27031Orientation.signs 13 0x807484937042934187a074a042a0a48091809840742042979874)) = box27031_7_gram437_run32 := by decide +kernel

private theorem box27031_7_gram437_run : box27031_7_gram436_left.bind (run row27031Orientation.signs 45 0x807484937042934187a074a042a0a48091809840742042979874a27492749174a074907481438043907284a074a0a480847087409274804387a084a04270a4838073847187a042a0a470a4308073a37073407341a27071407130) = box27031_7_gram437_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x807484937042934187a074a042a0a48091809840742042979874a27492749174a074907481438043907284a074a0a480847087409274804387a084a04270a4838073847187a042a0a470a4308073a37073407341a27071407130 box27031_7_gram437_run0_eq (box27031_7_gram437_run32_eq)

def box27031_7_gram437 : Tree 12 := .close 45 0x807484937042934187a074a042a0a48091809840742042979874a27492749174a074907481438043907284a074a0a480847087409274804387a084a04270a4838073847187a042a0a470a4308073a37073407341a27071407130
private theorem box27031_7_gram437_checked : box27031_7_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram437_run (by decide +kernel)

private def box27031_7_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram436_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320))).map Grid.toRows)
private def box27031_7_gram438_run0 : Option (Grid 12) := box27031_7_gram438_run0Rows.map Grid.ofRows
private theorem box27031_7_gram438_run0_eq : (box27031_7_gram436_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320)) = box27031_7_gram438_run0 := by decide +kernel

private theorem box27031_7_gram438_run : box27031_7_gram436_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320) = box27031_7_gram438_run0 :=
  box27031_7_gram438_run0_eq

private def box27031_7_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram438_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram438_left : Option (Grid 12) := box27031_7_gram438_leftRows.map Grid.ofRows
private theorem box27031_7_gram438_left_eq : splitChild? row27031Orientation.signs box27031_7_gram438_run0 0 0 0 10 (5657509607259) false = box27031_7_gram438_left := by decide +kernel

private def box27031_7_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram438_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram438_right : Option (Grid 12) := box27031_7_gram438_rightRows.map Grid.ofRows
private theorem box27031_7_gram438_right_eq : splitChild? row27031Orientation.signs box27031_7_gram438_run0 0 0 0 10 (5657509607259) true = box27031_7_gram438_right := by decide +kernel

private def box27031_7_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram438_left.bind (run row27031Orientation.signs 21 0x409790a4a974907274a0a4809274804370a284a042a0a480804384a0a470a43080a38471a370a270a410))).map Grid.toRows)
private def box27031_7_gram439_run0 : Option (Grid 12) := box27031_7_gram439_run0Rows.map Grid.ofRows
private theorem box27031_7_gram439_run0_eq : (box27031_7_gram438_left.bind (run row27031Orientation.signs 21 0x409790a4a974907274a0a4809274804370a284a042a0a480804384a0a470a43080a38471a370a270a410)) = box27031_7_gram439_run0 := by decide +kernel

private theorem box27031_7_gram439_run : box27031_7_gram438_left.bind (run row27031Orientation.signs 21 0x409790a4a974907274a0a4809274804370a284a042a0a480804384a0a470a43080a38471a370a270a410) = box27031_7_gram439_run0 :=
  box27031_7_gram439_run0_eq

def box27031_7_gram439 : Tree 12 := .close 21 0x409790a4a974907274a0a4809274804370a284a042a0a480804384a0a470a43080a38471a370a270a410
private theorem box27031_7_gram439_checked : box27031_7_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram438_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram439_run (by decide +kernel)

private def box27031_7_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram438_right.bind (run row27031Orientation.signs 32 0x9072904192319180327098409143814380439072934198a084a0a480a9709274914380439172907284a021a0a470a2704270a14093749274807370a28471a470a2704270734070a242a0a470a270a430))).map Grid.toRows)
private def box27031_7_gram440_run0 : Option (Grid 12) := box27031_7_gram440_run0Rows.map Grid.ofRows
private theorem box27031_7_gram440_run0_eq : (box27031_7_gram438_right.bind (run row27031Orientation.signs 32 0x9072904192319180327098409143814380439072934198a084a0a480a9709274914380439172907284a021a0a470a2704270a14093749274807370a28471a470a2704270734070a242a0a470a270a430)) = box27031_7_gram440_run0 := by decide +kernel

private def box27031_7_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram440_run0.bind (run row27031Orientation.signs 8 0x90729041923191803270984091438143))).map Grid.toRows)
private def box27031_7_gram440_run32 : Option (Grid 12) := box27031_7_gram440_run32Rows.map Grid.ofRows
private theorem box27031_7_gram440_run32_eq : (box27031_7_gram440_run0.bind (run row27031Orientation.signs 8 0x90729041923191803270984091438143)) = box27031_7_gram440_run32 := by decide +kernel

private theorem box27031_7_gram440_run : box27031_7_gram438_right.bind (run row27031Orientation.signs 40 0x9072904192319180327098409143814380439072934198a084a0a480a9709274914380439172907284a021a0a470a2704270a14093749274807370a28471a470a2704270734070a242a0a470a270a430) = box27031_7_gram440_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x9072904192319180327098409143814380439072934198a084a0a480a9709274914380439172907284a021a0a470a2704270a14093749274807370a28471a470a2704270734070a242a0a470a270a430 box27031_7_gram440_run0_eq (box27031_7_gram440_run32_eq)

def box27031_7_gram440 : Tree 12 := .close 40 0x9072904192319180327098409143814380439072934198a084a0a480a9709274914380439172907284a021a0a470a2704270a14093749274807370a28471a470a2704270734070a242a0a470a270a430
private theorem box27031_7_gram440_checked : box27031_7_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram438_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram440_run (by decide +kernel)

def box27031_7_gram438 : Tree 12 := .split 8 0x42303270734090747341714071307320 0 10 (5657509607259) box27031_7_gram439 box27031_7_gram440
private theorem box27031_7_gram438_checked : box27031_7_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram436_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram438_run box27031_7_gram438_left_eq box27031_7_gram438_right_eq box27031_7_gram439_checked box27031_7_gram440_checked

def box27031_7_gram436 : Tree 12 := .split 1 0x4297 0 7 (121212893144646) box27031_7_gram437 box27031_7_gram438
private theorem box27031_7_gram436_checked : box27031_7_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram428_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram436_run box27031_7_gram436_left_eq box27031_7_gram436_right_eq box27031_7_gram437_checked box27031_7_gram438_checked

def box27031_7_gram428 : Tree 12 := .split 6 0x70a2a27070a273a0a430a310 4 7 (-67545793703079) box27031_7_gram429 box27031_7_gram436
private theorem box27031_7_gram428_checked : box27031_7_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram427_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram428_run box27031_7_gram428_left_eq box27031_7_gram428_right_eq box27031_7_gram429_checked box27031_7_gram436_checked

private def box27031_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram427_right.bind (run row27031Orientation.signs 11 0x4231421032107130213032107340213070a273a032a0))).map Grid.toRows)
private def box27031_7_gram441_run0 : Option (Grid 12) := box27031_7_gram441_run0Rows.map Grid.ofRows
private theorem box27031_7_gram441_run0_eq : (box27031_7_gram427_right.bind (run row27031Orientation.signs 11 0x4231421032107130213032107340213070a273a032a0)) = box27031_7_gram441_run0 := by decide +kernel

private theorem box27031_7_gram441_run : box27031_7_gram427_right.bind (run row27031Orientation.signs 11 0x4231421032107130213032107340213070a273a032a0) = box27031_7_gram441_run0 :=
  box27031_7_gram441_run0_eq

private def box27031_7_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram441_left : Option (Grid 12) := box27031_7_gram441_leftRows.map Grid.ofRows
private theorem box27031_7_gram441_left_eq : splitChild? row27031Orientation.signs box27031_7_gram441_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram441_left := by decide +kernel

private def box27031_7_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram441_right : Option (Grid 12) := box27031_7_gram441_rightRows.map Grid.ofRows
private theorem box27031_7_gram441_right_eq : splitChild? row27031Orientation.signs box27031_7_gram441_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram441_right := by decide +kernel

private theorem box27031_7_gram442_run : box27031_7_gram441_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram441_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram441_left

private def box27031_7_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_left 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram442_left : Option (Grid 12) := box27031_7_gram442_leftRows.map Grid.ofRows
private theorem box27031_7_gram442_left_eq : splitChild? row27031Orientation.signs box27031_7_gram441_left 0 0 0 10 (52857705163089) false = box27031_7_gram442_left := by decide +kernel

private def box27031_7_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_left 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram442_right : Option (Grid 12) := box27031_7_gram442_rightRows.map Grid.ofRows
private theorem box27031_7_gram442_right_eq : splitChild? row27031Orientation.signs box27031_7_gram441_left 0 0 0 10 (52857705163089) true = box27031_7_gram442_right := by decide +kernel

private def box27031_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram442_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_7_gram443_run0 : Option (Grid 12) := box27031_7_gram443_run0Rows.map Grid.ofRows
private theorem box27031_7_gram443_run0_eq : (box27031_7_gram442_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430)) = box27031_7_gram443_run0 := by decide +kernel

private theorem box27031_7_gram443_run : box27031_7_gram442_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430) = box27031_7_gram443_run0 :=
  box27031_7_gram443_run0_eq

private def box27031_7_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram443_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box27031_7_gram443_left : Option (Grid 12) := box27031_7_gram443_leftRows.map Grid.ofRows
private theorem box27031_7_gram443_left_eq : splitChild? row27031Orientation.signs box27031_7_gram443_run0 0 0 4 7 (-90745389818229) false = box27031_7_gram443_left := by decide +kernel

private def box27031_7_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram443_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box27031_7_gram443_right : Option (Grid 12) := box27031_7_gram443_rightRows.map Grid.ofRows
private theorem box27031_7_gram443_right_eq : splitChild? row27031Orientation.signs box27031_7_gram443_run0 0 0 4 7 (-90745389818229) true = box27031_7_gram443_right := by decide +kernel

private def box27031_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_7_gram444_run0 : Option (Grid 12) := box27031_7_gram444_run0Rows.map Grid.ofRows
private theorem box27031_7_gram444_run0_eq : (box27031_7_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_7_gram444_run0 := by decide +kernel

private theorem box27031_7_gram444_run : box27031_7_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_7_gram444_run0 :=
  box27031_7_gram444_run0_eq

def box27031_7_gram444 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_7_gram444_checked : box27031_7_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram443_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram444_run (by decide +kernel)

private def box27031_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram443_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_7_gram445_run0 : Option (Grid 12) := box27031_7_gram445_run0Rows.map Grid.ofRows
private theorem box27031_7_gram445_run0_eq : (box27031_7_gram443_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_7_gram445_run0 := by decide +kernel

private theorem box27031_7_gram445_run : box27031_7_gram443_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_7_gram445_run0 :=
  box27031_7_gram445_run0_eq

def box27031_7_gram445 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_7_gram445_checked : box27031_7_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram443_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram445_run (by decide +kernel)

def box27031_7_gram443 : Tree 12 := .split 7 0x70a2a27070a2a27070a2a270a430 4 7 (-90745389818229) box27031_7_gram444 box27031_7_gram445
private theorem box27031_7_gram443_checked : box27031_7_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram442_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram443_run box27031_7_gram443_left_eq box27031_7_gram443_right_eq box27031_7_gram444_checked box27031_7_gram445_checked

private def box27031_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram442_right.bind (run row27031Orientation.signs 27 0x4297927442707420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a430a230))).map Grid.toRows)
private def box27031_7_gram446_run0 : Option (Grid 12) := box27031_7_gram446_run0Rows.map Grid.ofRows
private theorem box27031_7_gram446_run0_eq : (box27031_7_gram442_right.bind (run row27031Orientation.signs 27 0x4297927442707420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a430a230)) = box27031_7_gram446_run0 := by decide +kernel

private theorem box27031_7_gram446_run : box27031_7_gram442_right.bind (run row27031Orientation.signs 27 0x4297927442707420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a430a230) = box27031_7_gram446_run0 :=
  box27031_7_gram446_run0_eq

def box27031_7_gram446 : Tree 12 := .close 27 0x4297927442707420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a430a230
private theorem box27031_7_gram446_checked : box27031_7_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram442_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram446_run (by decide +kernel)

def box27031_7_gram442 : Tree 12 := .split 0 0x0 0 10 (52857705163089) box27031_7_gram443 box27031_7_gram446
private theorem box27031_7_gram442_checked : box27031_7_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram441_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram442_run box27031_7_gram442_left_eq box27031_7_gram442_right_eq box27031_7_gram443_checked box27031_7_gram446_checked

private theorem box27031_7_gram447_run : box27031_7_gram441_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram441_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram441_right

private def box27031_7_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_right 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram447_left : Option (Grid 12) := box27031_7_gram447_leftRows.map Grid.ofRows
private theorem box27031_7_gram447_left_eq : splitChild? row27031Orientation.signs box27031_7_gram441_right 0 0 0 10 (52857705163089) false = box27031_7_gram447_left := by decide +kernel

private def box27031_7_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram441_right 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram447_right : Option (Grid 12) := box27031_7_gram447_rightRows.map Grid.ofRows
private theorem box27031_7_gram447_right_eq : splitChild? row27031Orientation.signs box27031_7_gram441_right 0 0 0 10 (52857705163089) true = box27031_7_gram447_right := by decide +kernel

private def box27031_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram447_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270))).map Grid.toRows)
private def box27031_7_gram448_run0 : Option (Grid 12) := box27031_7_gram448_run0Rows.map Grid.ofRows
private theorem box27031_7_gram448_run0_eq : (box27031_7_gram447_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270)) = box27031_7_gram448_run0 := by decide +kernel

private theorem box27031_7_gram448_run : box27031_7_gram447_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270) = box27031_7_gram448_run0 :=
  box27031_7_gram448_run0_eq

private def box27031_7_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram448_run0 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box27031_7_gram448_left : Option (Grid 12) := box27031_7_gram448_leftRows.map Grid.ofRows
private theorem box27031_7_gram448_left_eq : splitChild? row27031Orientation.signs box27031_7_gram448_run0 0 0 4 7 (-44346197587930) false = box27031_7_gram448_left := by decide +kernel

private def box27031_7_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram448_run0 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box27031_7_gram448_right : Option (Grid 12) := box27031_7_gram448_rightRows.map Grid.ofRows
private theorem box27031_7_gram448_right_eq : splitChild? row27031Orientation.signs box27031_7_gram448_run0 0 0 4 7 (-44346197587930) true = box27031_7_gram448_right := by decide +kernel

private def box27031_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram448_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_7_gram449_run0 : Option (Grid 12) := box27031_7_gram449_run0Rows.map Grid.ofRows
private theorem box27031_7_gram449_run0_eq : (box27031_7_gram448_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_7_gram449_run0 := by decide +kernel

private theorem box27031_7_gram449_run : box27031_7_gram448_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_7_gram449_run0 :=
  box27031_7_gram449_run0_eq

def box27031_7_gram449 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_7_gram449_checked : box27031_7_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram448_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram449_run (by decide +kernel)

private def box27031_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram448_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140))).map Grid.toRows)
private def box27031_7_gram450_run0 : Option (Grid 12) := box27031_7_gram450_run0Rows.map Grid.ofRows
private theorem box27031_7_gram450_run0_eq : (box27031_7_gram448_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140)) = box27031_7_gram450_run0 := by decide +kernel

private theorem box27031_7_gram450_run : box27031_7_gram448_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140) = box27031_7_gram450_run0 :=
  box27031_7_gram450_run0_eq

def box27031_7_gram450 : Tree 12 := .close 12 0x931091439341904190319143907293419274917442707140
private theorem box27031_7_gram450_checked : box27031_7_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram448_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram450_run (by decide +kernel)

def box27031_7_gram448 : Tree 12 := .split 4 0x70a2a27070a2a270 4 7 (-44346197587930) box27031_7_gram449 box27031_7_gram450
private theorem box27031_7_gram448_checked : box27031_7_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram447_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram448_run box27031_7_gram448_left_eq box27031_7_gram448_right_eq box27031_7_gram449_checked box27031_7_gram450_checked

private def box27031_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram447_right.bind (run row27031Orientation.signs 32 0xa051504154a050a454a1a451502154a0a470a1402130321070a2a4515021a1402130a451a470a27032707340a140321070a2a451a270a140a451a1202130321070a2a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_7_gram451_run0 : Option (Grid 12) := box27031_7_gram451_run0Rows.map Grid.ofRows
private theorem box27031_7_gram451_run0_eq : (box27031_7_gram447_right.bind (run row27031Orientation.signs 32 0xa051504154a050a454a1a451502154a0a470a1402130321070a2a4515021a1402130a451a470a27032707340a140321070a2a451a270a140a451a1202130321070a2a270213070a232a0a270a430)) = box27031_7_gram451_run0 := by decide +kernel

private def box27031_7_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram451_run0.bind (run row27031Orientation.signs 7 0xa051504154a050a454a1a4515021))).map Grid.toRows)
private def box27031_7_gram451_run32 : Option (Grid 12) := box27031_7_gram451_run32Rows.map Grid.ofRows
private theorem box27031_7_gram451_run32_eq : (box27031_7_gram451_run0.bind (run row27031Orientation.signs 7 0xa051504154a050a454a1a4515021)) = box27031_7_gram451_run32 := by decide +kernel

private theorem box27031_7_gram451_run : box27031_7_gram447_right.bind (run row27031Orientation.signs 39 0xa051504154a050a454a1a451502154a0a470a1402130321070a2a4515021a1402130a451a470a27032707340a140321070a2a451a270a140a451a1202130321070a2a270213070a232a0a270a430) = box27031_7_gram451_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0xa051504154a050a454a1a451502154a0a470a1402130321070a2a4515021a1402130a451a470a27032707340a140321070a2a451a270a140a451a1202130321070a2a270213070a232a0a270a430 box27031_7_gram451_run0_eq (box27031_7_gram451_run32_eq)

def box27031_7_gram451 : Tree 12 := .close 39 0xa051504154a050a454a1a451502154a0a470a1402130321070a2a4515021a1402130a451a470a27032707340a140321070a2a451a270a140a451a1202130321070a2a270213070a232a0a270a430
private theorem box27031_7_gram451_checked : box27031_7_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram447_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram451_run (by decide +kernel)

def box27031_7_gram447 : Tree 12 := .split 0 0x0 0 10 (52857705163089) box27031_7_gram448 box27031_7_gram451
private theorem box27031_7_gram447_checked : box27031_7_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram441_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram447_run box27031_7_gram447_left_eq box27031_7_gram447_right_eq box27031_7_gram448_checked box27031_7_gram451_checked

def box27031_7_gram441 : Tree 12 := .split 11 0x4231421032107130213032107340213070a273a032a0 4 7 (-67545793703079) box27031_7_gram442 box27031_7_gram447
private theorem box27031_7_gram441_checked : box27031_7_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram427_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram441_run box27031_7_gram441_left_eq box27031_7_gram441_right_eq box27031_7_gram442_checked box27031_7_gram447_checked

def box27031_7_gram427 : Tree 12 := .split 0 0x0 0 10 (29257607385174) box27031_7_gram428 box27031_7_gram441
private theorem box27031_7_gram427_checked : box27031_7_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram427_run box27031_7_gram427_left_eq box27031_7_gram427_right_eq box27031_7_gram428_checked box27031_7_gram441_checked

def box27031_7_gram411 : Tree 12 := .split 0 0x0 0 7 (88298215806606) box27031_7_gram412 box27031_7_gram427
theorem box27031_7_gram411_checked : box27031_7_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram343_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram411_run box27031_7_gram411_left_eq box27031_7_gram411_right_eq box27031_7_gram412_checked box27031_7_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
