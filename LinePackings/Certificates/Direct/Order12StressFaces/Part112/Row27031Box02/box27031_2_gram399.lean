module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_2_gram399_run : box27031_2_gram345_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram345_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram345_right

private def box27031_2_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram345_right 0 0 0 7 (84406824437179) false).map Grid.toRows)
private def box27031_2_gram399_left : Option (Grid 12) := box27031_2_gram399_leftRows.map Grid.ofRows
private theorem box27031_2_gram399_left_eq : splitChild? row27031Orientation.signs box27031_2_gram345_right 0 0 0 7 (84406824437179) false = box27031_2_gram399_left := by decide +kernel

private def box27031_2_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram345_right 0 0 0 7 (84406824437179) true).map Grid.toRows)
private def box27031_2_gram399_right : Option (Grid 12) := box27031_2_gram399_rightRows.map Grid.ofRows
private theorem box27031_2_gram399_right_eq : splitChild? row27031Orientation.signs box27031_2_gram345_right 0 0 0 7 (84406824437179) true = box27031_2_gram399_right := by decide +kernel

private def box27031_2_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram399_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_2_gram400_run0 : Option (Grid 12) := box27031_2_gram400_run0Rows.map Grid.ofRows
private theorem box27031_2_gram400_run0_eq : (box27031_2_gram399_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_2_gram400_run0 := by decide +kernel

private theorem box27031_2_gram400_run : box27031_2_gram399_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_2_gram400_run0 :=
  box27031_2_gram400_run0_eq

private def box27031_2_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram400_run0 0 0 0 10 (33573543856891) false).map Grid.toRows)
private def box27031_2_gram400_left : Option (Grid 12) := box27031_2_gram400_leftRows.map Grid.ofRows
private theorem box27031_2_gram400_left_eq : splitChild? row27031Orientation.signs box27031_2_gram400_run0 0 0 0 10 (33573543856891) false = box27031_2_gram400_left := by decide +kernel

private def box27031_2_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram400_run0 0 0 0 10 (33573543856891) true).map Grid.toRows)
private def box27031_2_gram400_right : Option (Grid 12) := box27031_2_gram400_rightRows.map Grid.ofRows
private theorem box27031_2_gram400_right_eq : splitChild? row27031Orientation.signs box27031_2_gram400_run0 0 0 0 10 (33573543856891) true = box27031_2_gram400_right := by decide +kernel

private def box27031_2_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram400_left.bind (run row27031Orientation.signs 5 0x847087a080a3a430a310))).map Grid.toRows)
private def box27031_2_gram401_run0 : Option (Grid 12) := box27031_2_gram401_run0Rows.map Grid.ofRows
private theorem box27031_2_gram401_run0_eq : (box27031_2_gram400_left.bind (run row27031Orientation.signs 5 0x847087a080a3a430a310)) = box27031_2_gram401_run0 := by decide +kernel

private theorem box27031_2_gram401_run : box27031_2_gram400_left.bind (run row27031Orientation.signs 5 0x847087a080a3a430a310) = box27031_2_gram401_run0 :=
  box27031_2_gram401_run0_eq

private def box27031_2_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram401_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram401_left : Option (Grid 12) := box27031_2_gram401_leftRows.map Grid.ofRows
private theorem box27031_2_gram401_left_eq : splitChild? row27031Orientation.signs box27031_2_gram401_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram401_left := by decide +kernel

private def box27031_2_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram401_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram401_right : Option (Grid 12) := box27031_2_gram401_rightRows.map Grid.ofRows
private theorem box27031_2_gram401_right_eq : splitChild? row27031Orientation.signs box27031_2_gram401_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram401_right := by decide +kernel

private def box27031_2_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram401_left.bind (run row27031Orientation.signs 15 0xa084a074804384a0a480804384a0a480804384a0847080a3a340a497a470))).map Grid.toRows)
private def box27031_2_gram402_run0 : Option (Grid 12) := box27031_2_gram402_run0Rows.map Grid.ofRows
private theorem box27031_2_gram402_run0_eq : (box27031_2_gram401_left.bind (run row27031Orientation.signs 15 0xa084a074804384a0a480804384a0a480804384a0847080a3a340a497a470)) = box27031_2_gram402_run0 := by decide +kernel

private theorem box27031_2_gram402_run : box27031_2_gram401_left.bind (run row27031Orientation.signs 15 0xa084a074804384a0a480804384a0a480804384a0847080a3a340a497a470) = box27031_2_gram402_run0 :=
  box27031_2_gram402_run0_eq

def box27031_2_gram402 : Tree 12 := .close 15 0xa084a074804384a0a480804384a0a480804384a0847080a3a340a497a470
private theorem box27031_2_gram402_checked : box27031_2_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram401_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram402_run (by decide +kernel)

private def box27031_2_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram401_right.bind (run row27031Orientation.signs 9 0xa0877084807487a084708740804384708740))).map Grid.toRows)
private def box27031_2_gram403_run0 : Option (Grid 12) := box27031_2_gram403_run0Rows.map Grid.ofRows
private theorem box27031_2_gram403_run0_eq : (box27031_2_gram401_right.bind (run row27031Orientation.signs 9 0xa0877084807487a084708740804384708740)) = box27031_2_gram403_run0 := by decide +kernel

private theorem box27031_2_gram403_run : box27031_2_gram401_right.bind (run row27031Orientation.signs 9 0xa0877084807487a084708740804384708740) = box27031_2_gram403_run0 :=
  box27031_2_gram403_run0_eq

def box27031_2_gram403 : Tree 12 := .close 9 0xa0877084807487a084708740804384708740
private theorem box27031_2_gram403_checked : box27031_2_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram401_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram403_run (by decide +kernel)

def box27031_2_gram401 : Tree 12 := .split 5 0x847087a080a3a430a310 4 7 (-63039195157743) box27031_2_gram402 box27031_2_gram403
private theorem box27031_2_gram401_checked : box27031_2_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram400_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram401_run box27031_2_gram401_left_eq box27031_2_gram401_right_eq box27031_2_gram402_checked box27031_2_gram403_checked

private def box27031_2_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram400_right.bind (run row27031Orientation.signs 3 0x713073a0a430))).map Grid.toRows)
private def box27031_2_gram404_run0 : Option (Grid 12) := box27031_2_gram404_run0Rows.map Grid.ofRows
private theorem box27031_2_gram404_run0_eq : (box27031_2_gram400_right.bind (run row27031Orientation.signs 3 0x713073a0a430)) = box27031_2_gram404_run0 := by decide +kernel

private theorem box27031_2_gram404_run : box27031_2_gram400_right.bind (run row27031Orientation.signs 3 0x713073a0a430) = box27031_2_gram404_run0 :=
  box27031_2_gram404_run0_eq

private def box27031_2_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram404_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram404_left : Option (Grid 12) := box27031_2_gram404_leftRows.map Grid.ofRows
private theorem box27031_2_gram404_left_eq : splitChild? row27031Orientation.signs box27031_2_gram404_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram404_left := by decide +kernel

private def box27031_2_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram404_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram404_right : Option (Grid 12) := box27031_2_gram404_rightRows.map Grid.ofRows
private theorem box27031_2_gram404_right_eq : splitChild? row27031Orientation.signs box27031_2_gram404_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram404_right := by decide +kernel

private def box27031_2_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram404_left.bind (run row27031Orientation.signs 6 0x321021303270734073417140))).map Grid.toRows)
private def box27031_2_gram405_run0 : Option (Grid 12) := box27031_2_gram405_run0Rows.map Grid.ofRows
private theorem box27031_2_gram405_run0_eq : (box27031_2_gram404_left.bind (run row27031Orientation.signs 6 0x321021303270734073417140)) = box27031_2_gram405_run0 := by decide +kernel

private theorem box27031_2_gram405_run : box27031_2_gram404_left.bind (run row27031Orientation.signs 6 0x321021303270734073417140) = box27031_2_gram405_run0 :=
  box27031_2_gram405_run0_eq

private def box27031_2_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram405_run0 0 0 0 7 (50080177180532) false).map Grid.toRows)
private def box27031_2_gram405_left : Option (Grid 12) := box27031_2_gram405_leftRows.map Grid.ofRows
private theorem box27031_2_gram405_left_eq : splitChild? row27031Orientation.signs box27031_2_gram405_run0 0 0 0 7 (50080177180532) false = box27031_2_gram405_left := by decide +kernel

private def box27031_2_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram405_run0 0 0 0 7 (50080177180532) true).map Grid.toRows)
private def box27031_2_gram405_right : Option (Grid 12) := box27031_2_gram405_rightRows.map Grid.ofRows
private theorem box27031_2_gram405_right_eq : splitChild? row27031Orientation.signs box27031_2_gram405_run0 0 0 0 7 (50080177180532) true = box27031_2_gram405_right := by decide +kernel

private def box27031_2_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram405_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340))).map Grid.toRows)
private def box27031_2_gram406_run0 : Option (Grid 12) := box27031_2_gram406_run0Rows.map Grid.ofRows
private theorem box27031_2_gram406_run0_eq : (box27031_2_gram405_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340)) = box27031_2_gram406_run0 := by decide +kernel

private theorem box27031_2_gram406_run : box27031_2_gram405_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340) = box27031_2_gram406_run0 :=
  box27031_2_gram406_run0_eq

def box27031_2_gram406 : Tree 12 := .close 10 0x3240321042979274423121303210213032707340
private theorem box27031_2_gram406_checked : box27031_2_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram405_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram406_run (by decide +kernel)

private def box27031_2_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram405_right.bind (run row27031Orientation.signs 15 0x42315021a4512130a1203210213032102130321021309174327073407140))).map Grid.toRows)
private def box27031_2_gram407_run0 : Option (Grid 12) := box27031_2_gram407_run0Rows.map Grid.ofRows
private theorem box27031_2_gram407_run0_eq : (box27031_2_gram405_right.bind (run row27031Orientation.signs 15 0x42315021a4512130a1203210213032102130321021309174327073407140)) = box27031_2_gram407_run0 := by decide +kernel

private theorem box27031_2_gram407_run : box27031_2_gram405_right.bind (run row27031Orientation.signs 15 0x42315021a4512130a1203210213032102130321021309174327073407140) = box27031_2_gram407_run0 :=
  box27031_2_gram407_run0_eq

private def box27031_2_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram407_run0 0 0 0 10 (57420517328511) false).map Grid.toRows)
private def box27031_2_gram407_left : Option (Grid 12) := box27031_2_gram407_leftRows.map Grid.ofRows
private theorem box27031_2_gram407_left_eq : splitChild? row27031Orientation.signs box27031_2_gram407_run0 0 0 0 10 (57420517328511) false = box27031_2_gram407_left := by decide +kernel

private def box27031_2_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram407_run0 0 0 0 10 (57420517328511) true).map Grid.toRows)
private def box27031_2_gram407_right : Option (Grid 12) := box27031_2_gram407_rightRows.map Grid.ofRows
private theorem box27031_2_gram407_right_eq : splitChild? row27031Orientation.signs box27031_2_gram407_run0 0 0 0 10 (57420517328511) true = box27031_2_gram407_right := by decide +kernel

private def box27031_2_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram407_left.bind (run row27031Orientation.signs 11 0x32403210429792a12140429792a1a140a974a470a270))).map Grid.toRows)
private def box27031_2_gram408_run0 : Option (Grid 12) := box27031_2_gram408_run0Rows.map Grid.ofRows
private theorem box27031_2_gram408_run0_eq : (box27031_2_gram407_left.bind (run row27031Orientation.signs 11 0x32403210429792a12140429792a1a140a974a470a270)) = box27031_2_gram408_run0 := by decide +kernel

private theorem box27031_2_gram408_run : box27031_2_gram407_left.bind (run row27031Orientation.signs 11 0x32403210429792a12140429792a1a140a974a470a270) = box27031_2_gram408_run0 :=
  box27031_2_gram408_run0_eq

def box27031_2_gram408 : Tree 12 := .close 11 0x32403210429792a12140429792a1a140a974a470a270
private theorem box27031_2_gram408_checked : box27031_2_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram407_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram408_run (by decide +kernel)

private def box27031_2_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram407_right.bind (run row27031Orientation.signs 13 0xa094a9749072a45154a0a14092a790a7a974a451a470a270a120))).map Grid.toRows)
private def box27031_2_gram409_run0 : Option (Grid 12) := box27031_2_gram409_run0Rows.map Grid.ofRows
private theorem box27031_2_gram409_run0_eq : (box27031_2_gram407_right.bind (run row27031Orientation.signs 13 0xa094a9749072a45154a0a14092a790a7a974a451a470a270a120)) = box27031_2_gram409_run0 := by decide +kernel

private theorem box27031_2_gram409_run : box27031_2_gram407_right.bind (run row27031Orientation.signs 13 0xa094a9749072a45154a0a14092a790a7a974a451a470a270a120) = box27031_2_gram409_run0 :=
  box27031_2_gram409_run0_eq

def box27031_2_gram409 : Tree 12 := .close 13 0xa094a9749072a45154a0a14092a790a7a974a451a470a270a120
private theorem box27031_2_gram409_checked : box27031_2_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram409_run (by decide +kernel)

def box27031_2_gram407 : Tree 12 := .split 15 0x42315021a4512130a1203210213032102130321021309174327073407140 0 10 (57420517328511) box27031_2_gram408 box27031_2_gram409
private theorem box27031_2_gram407_checked : box27031_2_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram405_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram407_run box27031_2_gram407_left_eq box27031_2_gram407_right_eq box27031_2_gram408_checked box27031_2_gram409_checked

def box27031_2_gram405 : Tree 12 := .split 6 0x321021303270734073417140 0 7 (50080177180532) box27031_2_gram406 box27031_2_gram407
private theorem box27031_2_gram405_checked : box27031_2_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram404_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram405_run box27031_2_gram405_left_eq box27031_2_gram405_right_eq box27031_2_gram406_checked box27031_2_gram407_checked

private def box27031_2_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram404_right.bind (run row27031Orientation.signs 20 0x91439341213032109143934191439341903121309143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_2_gram410_run0 : Option (Grid 12) := box27031_2_gram410_run0Rows.map Grid.ofRows
private theorem box27031_2_gram410_run0_eq : (box27031_2_gram404_right.bind (run row27031Orientation.signs 20 0x91439341213032109143934191439341903121309143904393419143934132707340917473417140)) = box27031_2_gram410_run0 := by decide +kernel

private theorem box27031_2_gram410_run : box27031_2_gram404_right.bind (run row27031Orientation.signs 20 0x91439341213032109143934191439341903121309143904393419143934132707340917473417140) = box27031_2_gram410_run0 :=
  box27031_2_gram410_run0_eq

private def box27031_2_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram410_run0 0 0 0 7 (50080177180532) false).map Grid.toRows)
private def box27031_2_gram410_left : Option (Grid 12) := box27031_2_gram410_leftRows.map Grid.ofRows
private theorem box27031_2_gram410_left_eq : splitChild? row27031Orientation.signs box27031_2_gram410_run0 0 0 0 7 (50080177180532) false = box27031_2_gram410_left := by decide +kernel

private def box27031_2_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram410_run0 0 0 0 7 (50080177180532) true).map Grid.toRows)
private def box27031_2_gram410_right : Option (Grid 12) := box27031_2_gram410_rightRows.map Grid.ofRows
private theorem box27031_2_gram410_right_eq : splitChild? row27031Orientation.signs box27031_2_gram410_run0 0 0 0 7 (50080177180532) true = box27031_2_gram410_right := by decide +kernel

private def box27031_2_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram410_left.bind (run row27031Orientation.signs 7 0x9072703290419231327073403210))).map Grid.toRows)
private def box27031_2_gram411_run0 : Option (Grid 12) := box27031_2_gram411_run0Rows.map Grid.ofRows
private theorem box27031_2_gram411_run0_eq : (box27031_2_gram410_left.bind (run row27031Orientation.signs 7 0x9072703290419231327073403210)) = box27031_2_gram411_run0 := by decide +kernel

private theorem box27031_2_gram411_run : box27031_2_gram410_left.bind (run row27031Orientation.signs 7 0x9072703290419231327073403210) = box27031_2_gram411_run0 :=
  box27031_2_gram411_run0_eq

def box27031_2_gram411 : Tree 12 := .close 7 0x9072703290419231327073403210
private theorem box27031_2_gram411_checked : box27031_2_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram410_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram411_run (by decide +kernel)

private def box27031_2_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram410_right.bind (run row27031Orientation.signs 3 0x907290419231))).map Grid.toRows)
private def box27031_2_gram412_run0 : Option (Grid 12) := box27031_2_gram412_run0Rows.map Grid.ofRows
private theorem box27031_2_gram412_run0_eq : (box27031_2_gram410_right.bind (run row27031Orientation.signs 3 0x907290419231)) = box27031_2_gram412_run0 := by decide +kernel

private theorem box27031_2_gram412_run : box27031_2_gram410_right.bind (run row27031Orientation.signs 3 0x907290419231) = box27031_2_gram412_run0 :=
  box27031_2_gram412_run0_eq

def box27031_2_gram412 : Tree 12 := .close 3 0x907290419231
private theorem box27031_2_gram412_checked : box27031_2_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram410_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram412_run (by decide +kernel)

def box27031_2_gram410 : Tree 12 := .split 20 0x91439341213032109143934191439341903121309143904393419143934132707340917473417140 0 7 (50080177180532) box27031_2_gram411 box27031_2_gram412
private theorem box27031_2_gram410_checked : box27031_2_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram404_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram410_run box27031_2_gram410_left_eq box27031_2_gram410_right_eq box27031_2_gram411_checked box27031_2_gram412_checked

def box27031_2_gram404 : Tree 12 := .split 3 0x713073a0a430 4 7 (-63039195157743) box27031_2_gram405 box27031_2_gram410
private theorem box27031_2_gram404_checked : box27031_2_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram400_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram404_run box27031_2_gram404_left_eq box27031_2_gram404_right_eq box27031_2_gram405_checked box27031_2_gram410_checked

def box27031_2_gram400 : Tree 12 := .split 1 0x7340 0 10 (33573543856891) box27031_2_gram401 box27031_2_gram404
private theorem box27031_2_gram400_checked : box27031_2_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram400_run box27031_2_gram400_left_eq box27031_2_gram400_right_eq box27031_2_gram401_checked box27031_2_gram404_checked

private theorem box27031_2_gram413_run : box27031_2_gram399_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram399_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram399_right

private def box27031_2_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram399_right 0 0 0 10 (33573543856891) false).map Grid.toRows)
private def box27031_2_gram413_left : Option (Grid 12) := box27031_2_gram413_leftRows.map Grid.ofRows
private theorem box27031_2_gram413_left_eq : splitChild? row27031Orientation.signs box27031_2_gram399_right 0 0 0 10 (33573543856891) false = box27031_2_gram413_left := by decide +kernel

private def box27031_2_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram399_right 0 0 0 10 (33573543856891) true).map Grid.toRows)
private def box27031_2_gram413_right : Option (Grid 12) := box27031_2_gram413_rightRows.map Grid.ofRows
private theorem box27031_2_gram413_right_eq : splitChild? row27031Orientation.signs box27031_2_gram399_right 0 0 0 10 (33573543856891) true = box27031_2_gram413_right := by decide +kernel

private def box27031_2_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram413_left.bind (run row27031Orientation.signs 7 0x712070a2a270734080a370a2a430))).map Grid.toRows)
private def box27031_2_gram414_run0 : Option (Grid 12) := box27031_2_gram414_run0Rows.map Grid.ofRows
private theorem box27031_2_gram414_run0_eq : (box27031_2_gram413_left.bind (run row27031Orientation.signs 7 0x712070a2a270734080a370a2a430)) = box27031_2_gram414_run0 := by decide +kernel

private theorem box27031_2_gram414_run : box27031_2_gram413_left.bind (run row27031Orientation.signs 7 0x712070a2a270734080a370a2a430) = box27031_2_gram414_run0 :=
  box27031_2_gram414_run0_eq

private def box27031_2_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram414_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram414_left : Option (Grid 12) := box27031_2_gram414_leftRows.map Grid.ofRows
private theorem box27031_2_gram414_left_eq : splitChild? row27031Orientation.signs box27031_2_gram414_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram414_left := by decide +kernel

private def box27031_2_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram414_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram414_right : Option (Grid 12) := box27031_2_gram414_rightRows.map Grid.ofRows
private theorem box27031_2_gram414_right_eq : splitChild? row27031Orientation.signs box27031_2_gram414_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram414_right := by decide +kernel

private def box27031_2_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram414_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram415_run0 : Option (Grid 12) := box27031_2_gram415_run0Rows.map Grid.ofRows
private theorem box27031_2_gram415_run0_eq : (box27031_2_gram414_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram415_run0 := by decide +kernel

private theorem box27031_2_gram415_run : box27031_2_gram414_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram415_run0 :=
  box27031_2_gram415_run0_eq

private def box27031_2_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram415_run0 0 0 0 7 (118009117570237) false).map Grid.toRows)
private def box27031_2_gram415_left : Option (Grid 12) := box27031_2_gram415_leftRows.map Grid.ofRows
private theorem box27031_2_gram415_left_eq : splitChild? row27031Orientation.signs box27031_2_gram415_run0 0 0 0 7 (118009117570237) false = box27031_2_gram415_left := by decide +kernel

private def box27031_2_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram415_run0 0 0 0 7 (118009117570237) true).map Grid.toRows)
private def box27031_2_gram415_right : Option (Grid 12) := box27031_2_gram415_rightRows.map Grid.ofRows
private theorem box27031_2_gram415_right_eq : splitChild? row27031Orientation.signs box27031_2_gram415_run0 0 0 0 7 (118009117570237) true = box27031_2_gram415_right := by decide +kernel

private def box27031_2_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram415_left.bind (run row27031Orientation.signs 14 0x4297927442707420429792744297927442979274427042a0a470a270))).map Grid.toRows)
private def box27031_2_gram416_run0 : Option (Grid 12) := box27031_2_gram416_run0Rows.map Grid.ofRows
private theorem box27031_2_gram416_run0_eq : (box27031_2_gram415_left.bind (run row27031Orientation.signs 14 0x4297927442707420429792744297927442979274427042a0a470a270)) = box27031_2_gram416_run0 := by decide +kernel

private theorem box27031_2_gram416_run : box27031_2_gram415_left.bind (run row27031Orientation.signs 14 0x4297927442707420429792744297927442979274427042a0a470a270) = box27031_2_gram416_run0 :=
  box27031_2_gram416_run0_eq

def box27031_2_gram416 : Tree 12 := .close 14 0x4297927442707420429792744297927442979274427042a0a470a270
private theorem box27031_2_gram416_checked : box27031_2_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram415_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram416_run (by decide +kernel)

private def box27031_2_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram415_right.bind (run row27031Orientation.signs 15 0x742042979274427042314230213070a2a270327073417140713073a07340))).map Grid.toRows)
private def box27031_2_gram417_run0 : Option (Grid 12) := box27031_2_gram417_run0Rows.map Grid.ofRows
private theorem box27031_2_gram417_run0_eq : (box27031_2_gram415_right.bind (run row27031Orientation.signs 15 0x742042979274427042314230213070a2a270327073417140713073a07340)) = box27031_2_gram417_run0 := by decide +kernel

private theorem box27031_2_gram417_run : box27031_2_gram415_right.bind (run row27031Orientation.signs 15 0x742042979274427042314230213070a2a270327073417140713073a07340) = box27031_2_gram417_run0 :=
  box27031_2_gram417_run0_eq

def box27031_2_gram417 : Tree 12 := .close 15 0x742042979274427042314230213070a2a270327073417140713073a07340
private theorem box27031_2_gram417_checked : box27031_2_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram415_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram417_run (by decide +kernel)

def box27031_2_gram415 : Tree 12 := .split 1 0x4297 0 7 (118009117570237) box27031_2_gram416 box27031_2_gram417
private theorem box27031_2_gram415_checked : box27031_2_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram414_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram415_run box27031_2_gram415_left_eq box27031_2_gram415_right_eq box27031_2_gram416_checked box27031_2_gram417_checked

private def box27031_2_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram414_right.bind (run row27031Orientation.signs 9 0x734171307341713073417130429773417140))).map Grid.toRows)
private def box27031_2_gram418_run0 : Option (Grid 12) := box27031_2_gram418_run0Rows.map Grid.ofRows
private theorem box27031_2_gram418_run0_eq : (box27031_2_gram414_right.bind (run row27031Orientation.signs 9 0x734171307341713073417130429773417140)) = box27031_2_gram418_run0 := by decide +kernel

private theorem box27031_2_gram418_run : box27031_2_gram414_right.bind (run row27031Orientation.signs 9 0x734171307341713073417130429773417140) = box27031_2_gram418_run0 :=
  box27031_2_gram418_run0_eq

private def box27031_2_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram418_run0 0 0 0 7 (118009117570237) false).map Grid.toRows)
private def box27031_2_gram418_left : Option (Grid 12) := box27031_2_gram418_leftRows.map Grid.ofRows
private theorem box27031_2_gram418_left_eq : splitChild? row27031Orientation.signs box27031_2_gram418_run0 0 0 0 7 (118009117570237) false = box27031_2_gram418_left := by decide +kernel

private def box27031_2_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram418_run0 0 0 0 7 (118009117570237) true).map Grid.toRows)
private def box27031_2_gram418_right : Option (Grid 12) := box27031_2_gram418_rightRows.map Grid.ofRows
private theorem box27031_2_gram418_right_eq : splitChild? row27031Orientation.signs box27031_2_gram418_run0 0 0 0 7 (118009117570237) true = box27031_2_gram418_right := by decide +kernel

private def box27031_2_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram418_left.bind (run row27031Orientation.signs 13 0x40a8804384a0a4838073847187a0a470a4308073a37073407140))).map Grid.toRows)
private def box27031_2_gram419_run0 : Option (Grid 12) := box27031_2_gram419_run0Rows.map Grid.ofRows
private theorem box27031_2_gram419_run0_eq : (box27031_2_gram418_left.bind (run row27031Orientation.signs 13 0x40a8804384a0a4838073847187a0a470a4308073a37073407140)) = box27031_2_gram419_run0 := by decide +kernel

private theorem box27031_2_gram419_run : box27031_2_gram418_left.bind (run row27031Orientation.signs 13 0x40a8804384a0a4838073847187a0a470a4308073a37073407140) = box27031_2_gram419_run0 :=
  box27031_2_gram419_run0_eq

def box27031_2_gram419 : Tree 12 := .close 13 0x40a8804384a0a4838073847187a0a470a4308073a37073407140
private theorem box27031_2_gram419_checked : box27031_2_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram419_run (by decide +kernel)

private def box27031_2_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram418_right.bind (run row27031Orientation.signs 6 0x423080438471327073407140))).map Grid.toRows)
private def box27031_2_gram420_run0 : Option (Grid 12) := box27031_2_gram420_run0Rows.map Grid.ofRows
private theorem box27031_2_gram420_run0_eq : (box27031_2_gram418_right.bind (run row27031Orientation.signs 6 0x423080438471327073407140)) = box27031_2_gram420_run0 := by decide +kernel

private theorem box27031_2_gram420_run : box27031_2_gram418_right.bind (run row27031Orientation.signs 6 0x423080438471327073407140) = box27031_2_gram420_run0 :=
  box27031_2_gram420_run0_eq

private def box27031_2_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram420_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram420_left : Option (Grid 12) := box27031_2_gram420_leftRows.map Grid.ofRows
private theorem box27031_2_gram420_left_eq : splitChild? row27031Orientation.signs box27031_2_gram420_run0 0 0 0 10 (9726570385271) false = box27031_2_gram420_left := by decide +kernel

private def box27031_2_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram420_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram420_right : Option (Grid 12) := box27031_2_gram420_rightRows.map Grid.ofRows
private theorem box27031_2_gram420_right_eq : splitChild? row27031Orientation.signs box27031_2_gram420_run0 0 0 0 10 (9726570385271) true = box27031_2_gram420_right := by decide +kernel

private def box27031_2_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram420_left.bind (run row27031Orientation.signs 24 0x9084907498439072704284a074a0a4809374804384a0a470a4309274a483804370a2847187a042a0a370a270a410a310))).map Grid.toRows)
private def box27031_2_gram421_run0 : Option (Grid 12) := box27031_2_gram421_run0Rows.map Grid.ofRows
private theorem box27031_2_gram421_run0_eq : (box27031_2_gram420_left.bind (run row27031Orientation.signs 24 0x9084907498439072704284a074a0a4809374804384a0a470a4309274a483804370a2847187a042a0a370a270a410a310)) = box27031_2_gram421_run0 := by decide +kernel

private theorem box27031_2_gram421_run : box27031_2_gram420_left.bind (run row27031Orientation.signs 24 0x9084907498439072704284a074a0a4809374804384a0a470a4309274a483804370a2847187a042a0a370a270a410a310) = box27031_2_gram421_run0 :=
  box27031_2_gram421_run0_eq

def box27031_2_gram421 : Tree 12 := .close 24 0x9084907498439072704284a074a0a4809374804384a0a470a4309274a483804370a2847187a042a0a370a270a410a310
private theorem box27031_2_gram421_checked : box27031_2_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram421_run (by decide +kernel)

private def box27031_2_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram420_right.bind (run row27031Orientation.signs 24 0x109491439043917290729341214092749143917221a0a2704270a14071409374927470a242a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_2_gram422_run0 : Option (Grid 12) := box27031_2_gram422_run0Rows.map Grid.ofRows
private theorem box27031_2_gram422_run0_eq : (box27031_2_gram420_right.bind (run row27031Orientation.signs 24 0x109491439043917290729341214092749143917221a0a2704270a14071409374927470a242a0a470a27070a2a270a430)) = box27031_2_gram422_run0 := by decide +kernel

private theorem box27031_2_gram422_run : box27031_2_gram420_right.bind (run row27031Orientation.signs 24 0x109491439043917290729341214092749143917221a0a2704270a14071409374927470a242a0a470a27070a2a270a430) = box27031_2_gram422_run0 :=
  box27031_2_gram422_run0_eq

def box27031_2_gram422 : Tree 12 := .close 24 0x109491439043917290729341214092749143917221a0a2704270a14071409374927470a242a0a470a27070a2a270a430
private theorem box27031_2_gram422_checked : box27031_2_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram422_run (by decide +kernel)

def box27031_2_gram420 : Tree 12 := .split 6 0x423080438471327073407140 0 10 (9726570385271) box27031_2_gram421 box27031_2_gram422
private theorem box27031_2_gram420_checked : box27031_2_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram418_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram420_run box27031_2_gram420_left_eq box27031_2_gram420_right_eq box27031_2_gram421_checked box27031_2_gram422_checked

def box27031_2_gram418 : Tree 12 := .split 9 0x734171307341713073417130429773417140 0 7 (118009117570237) box27031_2_gram419 box27031_2_gram420
private theorem box27031_2_gram418_checked : box27031_2_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram414_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram418_run box27031_2_gram418_left_eq box27031_2_gram418_right_eq box27031_2_gram419_checked box27031_2_gram420_checked

def box27031_2_gram414 : Tree 12 := .split 7 0x712070a2a270734080a370a2a430 4 7 (-63039195157743) box27031_2_gram415 box27031_2_gram418
private theorem box27031_2_gram414_checked : box27031_2_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram413_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram414_run box27031_2_gram414_left_eq box27031_2_gram414_right_eq box27031_2_gram415_checked box27031_2_gram418_checked

private def box27031_2_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram413_right.bind (run row27031Orientation.signs 9 0x42107130213070a2a27070a273a032a0a230))).map Grid.toRows)
private def box27031_2_gram423_run0 : Option (Grid 12) := box27031_2_gram423_run0Rows.map Grid.ofRows
private theorem box27031_2_gram423_run0_eq : (box27031_2_gram413_right.bind (run row27031Orientation.signs 9 0x42107130213070a2a27070a273a032a0a230)) = box27031_2_gram423_run0 := by decide +kernel

private theorem box27031_2_gram423_run : box27031_2_gram413_right.bind (run row27031Orientation.signs 9 0x42107130213070a2a27070a273a032a0a230) = box27031_2_gram423_run0 :=
  box27031_2_gram423_run0_eq

private def box27031_2_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram423_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram423_left : Option (Grid 12) := box27031_2_gram423_leftRows.map Grid.ofRows
private theorem box27031_2_gram423_left_eq : splitChild? row27031Orientation.signs box27031_2_gram423_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram423_left := by decide +kernel

private def box27031_2_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram423_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram423_right : Option (Grid 12) := box27031_2_gram423_rightRows.map Grid.ofRows
private theorem box27031_2_gram423_right_eq : splitChild? row27031Orientation.signs box27031_2_gram423_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram423_right := by decide +kernel

private def box27031_2_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram423_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram424_run0 : Option (Grid 12) := box27031_2_gram424_run0Rows.map Grid.ofRows
private theorem box27031_2_gram424_run0_eq : (box27031_2_gram423_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram424_run0 := by decide +kernel

private theorem box27031_2_gram424_run : box27031_2_gram423_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram424_run0 :=
  box27031_2_gram424_run0_eq

private def box27031_2_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram424_run0 0 0 0 10 (57420517328511) false).map Grid.toRows)
private def box27031_2_gram424_left : Option (Grid 12) := box27031_2_gram424_leftRows.map Grid.ofRows
private theorem box27031_2_gram424_left_eq : splitChild? row27031Orientation.signs box27031_2_gram424_run0 0 0 0 10 (57420517328511) false = box27031_2_gram424_left := by decide +kernel

private def box27031_2_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram424_run0 0 0 0 10 (57420517328511) true).map Grid.toRows)
private def box27031_2_gram424_right : Option (Grid 12) := box27031_2_gram424_rightRows.map Grid.ofRows
private theorem box27031_2_gram424_right_eq : splitChild? row27031Orientation.signs box27031_2_gram424_run0 0 0 0 10 (57420517328511) true = box27031_2_gram424_right := by decide +kernel

private def box27031_2_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram424_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_2_gram425_run0 : Option (Grid 12) := box27031_2_gram425_run0Rows.map Grid.ofRows
private theorem box27031_2_gram425_run0_eq : (box27031_2_gram424_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430)) = box27031_2_gram425_run0 := by decide +kernel

private theorem box27031_2_gram425_run : box27031_2_gram424_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430) = box27031_2_gram425_run0 :=
  box27031_2_gram425_run0_eq

private def box27031_2_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram425_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box27031_2_gram425_left : Option (Grid 12) := box27031_2_gram425_leftRows.map Grid.ofRows
private theorem box27031_2_gram425_left_eq : splitChild? row27031Orientation.signs box27031_2_gram425_run0 0 0 4 7 (-86682027774671) false = box27031_2_gram425_left := by decide +kernel

private def box27031_2_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram425_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box27031_2_gram425_right : Option (Grid 12) := box27031_2_gram425_rightRows.map Grid.ofRows
private theorem box27031_2_gram425_right_eq : splitChild? row27031Orientation.signs box27031_2_gram425_run0 0 0 4 7 (-86682027774671) true = box27031_2_gram425_right := by decide +kernel

private def box27031_2_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram425_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_2_gram426_run0 : Option (Grid 12) := box27031_2_gram426_run0Rows.map Grid.ofRows
private theorem box27031_2_gram426_run0_eq : (box27031_2_gram425_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_2_gram426_run0 := by decide +kernel

private theorem box27031_2_gram426_run : box27031_2_gram425_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_2_gram426_run0 :=
  box27031_2_gram426_run0_eq

def box27031_2_gram426 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_2_gram426_checked : box27031_2_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram425_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram426_run (by decide +kernel)

private def box27031_2_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram425_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_2_gram427_run0 : Option (Grid 12) := box27031_2_gram427_run0Rows.map Grid.ofRows
private theorem box27031_2_gram427_run0_eq : (box27031_2_gram425_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_2_gram427_run0 := by decide +kernel

private theorem box27031_2_gram427_run : box27031_2_gram425_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_2_gram427_run0 :=
  box27031_2_gram427_run0_eq

def box27031_2_gram427 : Tree 12 := .close 3 0x429792744270
private theorem box27031_2_gram427_checked : box27031_2_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram425_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram427_run (by decide +kernel)

def box27031_2_gram425 : Tree 12 := .split 6 0x42a0a470a27070a2a270a430 4 7 (-86682027774671) box27031_2_gram426 box27031_2_gram427
private theorem box27031_2_gram425_checked : box27031_2_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram424_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram425_run box27031_2_gram425_left_eq box27031_2_gram425_right_eq box27031_2_gram426_checked box27031_2_gram427_checked

private def box27031_2_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram424_right.bind (run row27031Orientation.signs 16 0x742042979274742042979274427070a24231a27032707340213070a232a0a270))).map Grid.toRows)
private def box27031_2_gram428_run0 : Option (Grid 12) := box27031_2_gram428_run0Rows.map Grid.ofRows
private theorem box27031_2_gram428_run0_eq : (box27031_2_gram424_right.bind (run row27031Orientation.signs 16 0x742042979274742042979274427070a24231a27032707340213070a232a0a270)) = box27031_2_gram428_run0 := by decide +kernel

private theorem box27031_2_gram428_run : box27031_2_gram424_right.bind (run row27031Orientation.signs 16 0x742042979274742042979274427070a24231a27032707340213070a232a0a270) = box27031_2_gram428_run0 :=
  box27031_2_gram428_run0_eq

def box27031_2_gram428 : Tree 12 := .close 16 0x742042979274742042979274427070a24231a27032707340213070a232a0a270
private theorem box27031_2_gram428_checked : box27031_2_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram424_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram428_run (by decide +kernel)

def box27031_2_gram424 : Tree 12 := .split 1 0x4297 0 10 (57420517328511) box27031_2_gram425 box27031_2_gram428
private theorem box27031_2_gram424_checked : box27031_2_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram423_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram424_run box27031_2_gram424_left_eq box27031_2_gram424_right_eq box27031_2_gram425_checked box27031_2_gram428_checked

private def box27031_2_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram423_right.bind (run row27031Orientation.signs 3 0x321073417140))).map Grid.toRows)
private def box27031_2_gram429_run0 : Option (Grid 12) := box27031_2_gram429_run0Rows.map Grid.ofRows
private theorem box27031_2_gram429_run0_eq : (box27031_2_gram423_right.bind (run row27031Orientation.signs 3 0x321073417140)) = box27031_2_gram429_run0 := by decide +kernel

private theorem box27031_2_gram429_run : box27031_2_gram423_right.bind (run row27031Orientation.signs 3 0x321073417140) = box27031_2_gram429_run0 :=
  box27031_2_gram429_run0_eq

private def box27031_2_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram429_run0 0 0 0 10 (57420517328511) false).map Grid.toRows)
private def box27031_2_gram429_left : Option (Grid 12) := box27031_2_gram429_leftRows.map Grid.ofRows
private theorem box27031_2_gram429_left_eq : splitChild? row27031Orientation.signs box27031_2_gram429_run0 0 0 0 10 (57420517328511) false = box27031_2_gram429_left := by decide +kernel

private def box27031_2_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram429_run0 0 0 0 10 (57420517328511) true).map Grid.toRows)
private def box27031_2_gram429_right : Option (Grid 12) := box27031_2_gram429_rightRows.map Grid.ofRows
private theorem box27031_2_gram429_right_eq : splitChild? row27031Orientation.signs box27031_2_gram429_run0 0 0 0 10 (57420517328511) true = box27031_2_gram429_right := by decide +kernel

private def box27031_2_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram429_left.bind (run row27031Orientation.signs 32 0x9143934132109143934121a0a140a12091749143934121a0a470a1407140a12091439341914370a29341a2709174914370a29341a270714091439341914370a29341a270914370a29341917442a0a470a270714070a2a270a430))).map Grid.toRows)
private def box27031_2_gram430_run0 : Option (Grid 12) := box27031_2_gram430_run0Rows.map Grid.ofRows
private theorem box27031_2_gram430_run0_eq : (box27031_2_gram429_left.bind (run row27031Orientation.signs 32 0x9143934132109143934121a0a140a12091749143934121a0a470a1407140a12091439341914370a29341a2709174914370a29341a270714091439341914370a29341a270914370a29341917442a0a470a270714070a2a270a430)) = box27031_2_gram430_run0 := by decide +kernel

private def box27031_2_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram430_run0.bind (run row27031Orientation.signs 13 0x9143934132109143934121a0a140a12091749143934121a0a470))).map Grid.toRows)
private def box27031_2_gram430_run32 : Option (Grid 12) := box27031_2_gram430_run32Rows.map Grid.ofRows
private theorem box27031_2_gram430_run32_eq : (box27031_2_gram430_run0.bind (run row27031Orientation.signs 13 0x9143934132109143934121a0a140a12091749143934121a0a470)) = box27031_2_gram430_run32 := by decide +kernel

private theorem box27031_2_gram430_run : box27031_2_gram429_left.bind (run row27031Orientation.signs 45 0x9143934132109143934121a0a140a12091749143934121a0a470a1407140a12091439341914370a29341a2709174914370a29341a270714091439341914370a29341a270914370a29341917442a0a470a270714070a2a270a430) = box27031_2_gram430_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x9143934132109143934121a0a140a12091749143934121a0a470a1407140a12091439341914370a29341a2709174914370a29341a270714091439341914370a29341a270914370a29341917442a0a470a270714070a2a270a430 box27031_2_gram430_run0_eq (box27031_2_gram430_run32_eq)

private def box27031_2_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram430_run32 0 0 4 7 (-39396362540815) false).map Grid.toRows)
private def box27031_2_gram430_left : Option (Grid 12) := box27031_2_gram430_leftRows.map Grid.ofRows
private theorem box27031_2_gram430_left_eq : splitChild? row27031Orientation.signs box27031_2_gram430_run32 0 0 4 7 (-39396362540815) false = box27031_2_gram430_left := by decide +kernel

private def box27031_2_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram430_run32 0 0 4 7 (-39396362540815) true).map Grid.toRows)
private def box27031_2_gram430_right : Option (Grid 12) := box27031_2_gram430_rightRows.map Grid.ofRows
private theorem box27031_2_gram430_right_eq : splitChild? row27031Orientation.signs box27031_2_gram430_run32 0 0 4 7 (-39396362540815) true = box27031_2_gram430_right := by decide +kernel

private def box27031_2_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram430_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_2_gram431_run0 : Option (Grid 12) := box27031_2_gram431_run0Rows.map Grid.ofRows
private theorem box27031_2_gram431_run0_eq : (box27031_2_gram430_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_2_gram431_run0 := by decide +kernel

private theorem box27031_2_gram431_run : box27031_2_gram430_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_2_gram431_run0 :=
  box27031_2_gram431_run0_eq

def box27031_2_gram431 : Tree 12 := .close 3 0x429792744270
private theorem box27031_2_gram431_checked : box27031_2_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram430_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram431_run (by decide +kernel)

private def box27031_2_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram430_right.bind (run row27031Orientation.signs 19 0x1094914391729072704293414231903121404297937492749174907491439341427073407140))).map Grid.toRows)
private def box27031_2_gram432_run0 : Option (Grid 12) := box27031_2_gram432_run0Rows.map Grid.ofRows
private theorem box27031_2_gram432_run0_eq : (box27031_2_gram430_right.bind (run row27031Orientation.signs 19 0x1094914391729072704293414231903121404297937492749174907491439341427073407140)) = box27031_2_gram432_run0 := by decide +kernel

private theorem box27031_2_gram432_run : box27031_2_gram430_right.bind (run row27031Orientation.signs 19 0x1094914391729072704293414231903121404297937492749174907491439341427073407140) = box27031_2_gram432_run0 :=
  box27031_2_gram432_run0_eq

def box27031_2_gram432 : Tree 12 := .close 19 0x1094914391729072704293414231903121404297937492749174907491439341427073407140
private theorem box27031_2_gram432_checked : box27031_2_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram430_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram432_run (by decide +kernel)

def box27031_2_gram430 : Tree 12 := .split 45 0x9143934132109143934121a0a140a12091749143934121a0a470a1407140a12091439341914370a29341a2709174914370a29341a270714091439341914370a29341a270914370a29341917442a0a470a270714070a2a270a430 4 7 (-39396362540815) box27031_2_gram431 box27031_2_gram432
private theorem box27031_2_gram430_checked : box27031_2_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram429_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram430_run box27031_2_gram430_left_eq box27031_2_gram430_right_eq box27031_2_gram431_checked box27031_2_gram432_checked

private def box27031_2_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram429_right.bind (run row27031Orientation.signs 32 0x10a5a17575a450a454a1a451754154a0a470a140714070a2a4515021a470a270a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_2_gram433_run0 : Option (Grid 12) := box27031_2_gram433_run0Rows.map Grid.ofRows
private theorem box27031_2_gram433_run0_eq : (box27031_2_gram429_right.bind (run row27031Orientation.signs 32 0x10a5a17575a450a454a1a451754154a0a470a140714070a2a4515021a470a270a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430)) = box27031_2_gram433_run0 := by decide +kernel

private theorem box27031_2_gram433_run : box27031_2_gram429_right.bind (run row27031Orientation.signs 32 0x10a5a17575a450a454a1a451754154a0a470a140714070a2a4515021a470a270a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430) = box27031_2_gram433_run0 :=
  box27031_2_gram433_run0_eq

def box27031_2_gram433 : Tree 12 := .close 32 0x10a5a17575a450a454a1a451754154a0a470a140714070a2a4515021a470a270a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430
private theorem box27031_2_gram433_checked : box27031_2_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram429_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram433_run (by decide +kernel)

def box27031_2_gram429 : Tree 12 := .split 3 0x321073417140 0 10 (57420517328511) box27031_2_gram430 box27031_2_gram433
private theorem box27031_2_gram429_checked : box27031_2_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram423_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram429_run box27031_2_gram429_left_eq box27031_2_gram429_right_eq box27031_2_gram430_checked box27031_2_gram433_checked

def box27031_2_gram423 : Tree 12 := .split 9 0x42107130213070a2a27070a273a032a0a230 4 7 (-63039195157743) box27031_2_gram424 box27031_2_gram429
private theorem box27031_2_gram423_checked : box27031_2_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram413_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram423_run box27031_2_gram423_left_eq box27031_2_gram423_right_eq box27031_2_gram424_checked box27031_2_gram429_checked

def box27031_2_gram413 : Tree 12 := .split 0 0x0 0 10 (33573543856891) box27031_2_gram414 box27031_2_gram423
private theorem box27031_2_gram413_checked : box27031_2_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram399_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram413_run box27031_2_gram413_left_eq box27031_2_gram413_right_eq box27031_2_gram414_checked box27031_2_gram423_checked

def box27031_2_gram399 : Tree 12 := .split 0 0x0 0 7 (84406824437179) box27031_2_gram400 box27031_2_gram413
theorem box27031_2_gram399_checked : box27031_2_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram345_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram399_run box27031_2_gram399_left_eq box27031_2_gram399_right_eq box27031_2_gram400_checked box27031_2_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
