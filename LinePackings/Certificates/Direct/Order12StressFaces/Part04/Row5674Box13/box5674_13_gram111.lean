module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram53_right.bind (run row5674Orientation.signs 8 0x3210603221305320321021303210213032109362506260322130321021303296b293))).map Grid.toRows)
private def box5674_13_gram111_run0 : Option (Grid 12) := box5674_13_gram111_run0Rows.map Grid.ofRows
private theorem box5674_13_gram111_run0_eq : (box5674_13_gram53_right.bind (run row5674Orientation.signs 8 0x3210603221305320321021303210213032109362506260322130321021303296b293)) = box5674_13_gram111_run0 := by decide +kernel

private def box5674_13_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram111_run0.bind (run row5674Orientation.signs 8 0x321060322130532032102130321021303210))).map Grid.toRows)
private def box5674_13_gram111_run8 : Option (Grid 12) := box5674_13_gram111_run8Rows.map Grid.ofRows
private theorem box5674_13_gram111_run8_eq : (box5674_13_gram111_run0.bind (run row5674Orientation.signs 8 0x321060322130532032102130321021303210)) = box5674_13_gram111_run8 := by decide +kernel

private def box5674_13_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram111_run8.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_13_gram111_run16 : Option (Grid 12) := box5674_13_gram111_run16Rows.map Grid.ofRows
private theorem box5674_13_gram111_run16_eq : (box5674_13_gram111_run8.bind (run row5674Orientation.signs 1 0x3210)) = box5674_13_gram111_run16 := by decide +kernel

private theorem box5674_13_gram111_run : box5674_13_gram53_right.bind (run row5674Orientation.signs 17 0x3210603221305320321021303210213032109362506260322130321021303296b293) = box5674_13_gram111_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x3210603221305320321021303210213032109362506260322130321021303296b293 box5674_13_gram111_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x321060322130532032102130321021303210 box5674_13_gram111_run8_eq (box5674_13_gram111_run16_eq))

private def box5674_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram111_run16 0 0 7 9 (-73001715535640) false).map Grid.toRows)
private def box5674_13_gram111_left : Option (Grid 12) := box5674_13_gram111_leftRows.map Grid.ofRows
private theorem box5674_13_gram111_left_eq : splitChild? row5674Orientation.signs box5674_13_gram111_run16 0 0 7 9 (-73001715535640) false = box5674_13_gram111_left := by decide +kernel

private def box5674_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram111_run16 0 0 7 9 (-73001715535640) true).map Grid.toRows)
private def box5674_13_gram111_right : Option (Grid 12) := box5674_13_gram111_rightRows.map Grid.ofRows
private theorem box5674_13_gram111_right_eq : splitChild? row5674Orientation.signs box5674_13_gram111_run16 0 0 7 9 (-73001715535640) true = box5674_13_gram111_right := by decide +kernel

private def box5674_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram111_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_13_gram112_run0 : Option (Grid 12) := box5674_13_gram112_run0Rows.map Grid.ofRows
private theorem box5674_13_gram112_run0_eq : (box5674_13_gram111_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_13_gram112_run0 := by decide +kernel

private theorem box5674_13_gram112_run : box5674_13_gram111_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_13_gram112_run0 :=
  box5674_13_gram112_run0_eq

private def box5674_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_run0 0 0 1 9 (70131484118791) false).map Grid.toRows)
private def box5674_13_gram112_left : Option (Grid 12) := box5674_13_gram112_leftRows.map Grid.ofRows
private theorem box5674_13_gram112_left_eq : splitChild? row5674Orientation.signs box5674_13_gram112_run0 0 0 1 9 (70131484118791) false = box5674_13_gram112_left := by decide +kernel

private def box5674_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_run0 0 0 1 9 (70131484118791) true).map Grid.toRows)
private def box5674_13_gram112_right : Option (Grid 12) := box5674_13_gram112_rightRows.map Grid.ofRows
private theorem box5674_13_gram112_right_eq : splitChild? row5674Orientation.signs box5674_13_gram112_run0 0 0 1 9 (70131484118791) true = box5674_13_gram112_right := by decide +kernel

private theorem box5674_13_gram113_run : box5674_13_gram112_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram112_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram112_left

private def box5674_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_left 0 0 7 9 (-95661427252296) false).map Grid.toRows)
private def box5674_13_gram113_left : Option (Grid 12) := box5674_13_gram113_leftRows.map Grid.ofRows
private theorem box5674_13_gram113_left_eq : splitChild? row5674Orientation.signs box5674_13_gram112_left 0 0 7 9 (-95661427252296) false = box5674_13_gram113_left := by decide +kernel

private def box5674_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_left 0 0 7 9 (-95661427252296) true).map Grid.toRows)
private def box5674_13_gram113_right : Option (Grid 12) := box5674_13_gram113_rightRows.map Grid.ofRows
private theorem box5674_13_gram113_right_eq : splitChild? row5674Orientation.signs box5674_13_gram112_left 0 0 7 9 (-95661427252296) true = box5674_13_gram113_right := by decide +kernel

private theorem box5674_13_gram114_run : box5674_13_gram113_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram113_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram113_left

private def box5674_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram113_left 0 0 1 9 (51372241977787) false).map Grid.toRows)
private def box5674_13_gram114_left : Option (Grid 12) := box5674_13_gram114_leftRows.map Grid.ofRows
private theorem box5674_13_gram114_left_eq : splitChild? row5674Orientation.signs box5674_13_gram113_left 0 0 1 9 (51372241977787) false = box5674_13_gram114_left := by decide +kernel

private def box5674_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram113_left 0 0 1 9 (51372241977787) true).map Grid.toRows)
private def box5674_13_gram114_right : Option (Grid 12) := box5674_13_gram114_rightRows.map Grid.ofRows
private theorem box5674_13_gram114_right_eq : splitChild? row5674Orientation.signs box5674_13_gram113_left 0 0 1 9 (51372241977787) true = box5674_13_gram114_right := by decide +kernel

private def box5674_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram114_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_13_gram115_run0 : Option (Grid 12) := box5674_13_gram115_run0Rows.map Grid.ofRows
private theorem box5674_13_gram115_run0_eq : (box5674_13_gram114_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_13_gram115_run0 := by decide +kernel

private theorem box5674_13_gram115_run : box5674_13_gram114_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_13_gram115_run0 :=
  box5674_13_gram115_run0_eq

def box5674_13_gram115 : Tree 12 := .close 1 0x9231
private theorem box5674_13_gram115_checked : box5674_13_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram114_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram115_run (by decide +kernel)

private def box5674_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram114_right.bind (run row5674Orientation.signs 8 0x759095b6b396b932a397b29390639321))).map Grid.toRows)
private def box5674_13_gram116_run0 : Option (Grid 12) := box5674_13_gram116_run0Rows.map Grid.ofRows
private theorem box5674_13_gram116_run0_eq : (box5674_13_gram114_right.bind (run row5674Orientation.signs 8 0x759095b6b396b932a397b29390639321)) = box5674_13_gram116_run0 := by decide +kernel

private theorem box5674_13_gram116_run : box5674_13_gram114_right.bind (run row5674Orientation.signs 8 0x759095b6b396b932a397b29390639321) = box5674_13_gram116_run0 :=
  box5674_13_gram116_run0_eq

private def box5674_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram116_run0 0 0 3 9 (-114587969614502) false).map Grid.toRows)
private def box5674_13_gram116_left : Option (Grid 12) := box5674_13_gram116_leftRows.map Grid.ofRows
private theorem box5674_13_gram116_left_eq : splitChild? row5674Orientation.signs box5674_13_gram116_run0 0 0 3 9 (-114587969614502) false = box5674_13_gram116_left := by decide +kernel

private def box5674_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram116_run0 0 0 3 9 (-114587969614502) true).map Grid.toRows)
private def box5674_13_gram116_right : Option (Grid 12) := box5674_13_gram116_rightRows.map Grid.ofRows
private theorem box5674_13_gram116_right_eq : splitChild? row5674Orientation.signs box5674_13_gram116_run0 0 0 3 9 (-114587969614502) true = box5674_13_gram116_right := by decide +kernel

private def box5674_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram116_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7a397b396a295a2b3ba9372939063b932))).map Grid.toRows)
private def box5674_13_gram117_run0 : Option (Grid 12) := box5674_13_gram117_run0Rows.map Grid.ofRows
private theorem box5674_13_gram117_run0_eq : (box5674_13_gram116_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7a397b396a295a2b3ba9372939063b932)) = box5674_13_gram117_run0 := by decide +kernel

private def box5674_13_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram117_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7))).map Grid.toRows)
private def box5674_13_gram117_run8 : Option (Grid 12) := box5674_13_gram117_run8Rows.map Grid.ofRows
private theorem box5674_13_gram117_run8_eq : (box5674_13_gram117_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7)) = box5674_13_gram117_run8 := by decide +kernel

private def box5674_13_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram117_run8.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_13_gram117_run16 : Option (Grid 12) := box5674_13_gram117_run16Rows.map Grid.ofRows
private theorem box5674_13_gram117_run16_eq : (box5674_13_gram117_run8.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_13_gram117_run16 := by decide +kernel

private theorem box5674_13_gram117_run : box5674_13_gram116_left.bind (run row5674Orientation.signs 18 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7a397b396a295a2b3ba9372939063b932) = box5674_13_gram117_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7a397b396a295a2b3ba9372939063b932 box5674_13_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7 box5674_13_gram117_run8_eq (box5674_13_gram117_run16_eq))

def box5674_13_gram117 : Tree 12 := .close 18 0x72a5a29595b3a2b3b2a3b3a2ba32759095ba53a7a397b396a295a2b3ba9372939063b932
private theorem box5674_13_gram117_checked : box5674_13_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram117_run (by decide +kernel)

private def box5674_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram116_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_13_gram118_run0 : Option (Grid 12) := box5674_13_gram118_run0Rows.map Grid.ofRows
private theorem box5674_13_gram118_run0_eq : (box5674_13_gram116_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_13_gram118_run0 := by decide +kernel

private theorem box5674_13_gram118_run : box5674_13_gram116_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_13_gram118_run0 :=
  box5674_13_gram118_run0_eq

def box5674_13_gram118 : Tree 12 := .close 1 0x9231
private theorem box5674_13_gram118_checked : box5674_13_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram118_run (by decide +kernel)

def box5674_13_gram116 : Tree 12 := .split 8 0x759095b6b396b932a397b29390639321 3 9 (-114587969614502) box5674_13_gram117 box5674_13_gram118
private theorem box5674_13_gram116_checked : box5674_13_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram116_run box5674_13_gram116_left_eq box5674_13_gram116_right_eq box5674_13_gram117_checked box5674_13_gram118_checked

def box5674_13_gram114 : Tree 12 := .split 0 0x0 1 9 (51372241977787) box5674_13_gram115 box5674_13_gram116
private theorem box5674_13_gram114_checked : box5674_13_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram114_run box5674_13_gram114_left_eq box5674_13_gram114_right_eq box5674_13_gram115_checked box5674_13_gram116_checked

private def box5674_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram113_right.bind (run row5674Orientation.signs 5 0xa397b396b293b9329321))).map Grid.toRows)
private def box5674_13_gram119_run0 : Option (Grid 12) := box5674_13_gram119_run0Rows.map Grid.ofRows
private theorem box5674_13_gram119_run0_eq : (box5674_13_gram113_right.bind (run row5674Orientation.signs 5 0xa397b396b293b9329321)) = box5674_13_gram119_run0 := by decide +kernel

private theorem box5674_13_gram119_run : box5674_13_gram113_right.bind (run row5674Orientation.signs 5 0xa397b396b293b9329321) = box5674_13_gram119_run0 :=
  box5674_13_gram119_run0_eq

private def box5674_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram119_run0 0 0 3 9 (-114535472172133) false).map Grid.toRows)
private def box5674_13_gram119_left : Option (Grid 12) := box5674_13_gram119_leftRows.map Grid.ofRows
private theorem box5674_13_gram119_left_eq : splitChild? row5674Orientation.signs box5674_13_gram119_run0 0 0 3 9 (-114535472172133) false = box5674_13_gram119_left := by decide +kernel

private def box5674_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram119_run0 0 0 3 9 (-114535472172133) true).map Grid.toRows)
private def box5674_13_gram119_right : Option (Grid 12) := box5674_13_gram119_rightRows.map Grid.ofRows
private theorem box5674_13_gram119_right_eq : splitChild? row5674Orientation.signs box5674_13_gram119_run0 0 0 3 9 (-114535472172133) true = box5674_13_gram119_right := by decide +kernel

private def box5674_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram119_left.bind (run row5674Orientation.signs 8 0x9732329772a5a295a2b3ba93b932759095bab396ba93b29372939063b932))).map Grid.toRows)
private def box5674_13_gram120_run0 : Option (Grid 12) := box5674_13_gram120_run0Rows.map Grid.ofRows
private theorem box5674_13_gram120_run0_eq : (box5674_13_gram119_left.bind (run row5674Orientation.signs 8 0x9732329772a5a295a2b3ba93b932759095bab396ba93b29372939063b932)) = box5674_13_gram120_run0 := by decide +kernel

private def box5674_13_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram120_run0.bind (run row5674Orientation.signs 7 0x9732329772a5a295a2b3ba93b932))).map Grid.toRows)
private def box5674_13_gram120_run8 : Option (Grid 12) := box5674_13_gram120_run8Rows.map Grid.ofRows
private theorem box5674_13_gram120_run8_eq : (box5674_13_gram120_run0.bind (run row5674Orientation.signs 7 0x9732329772a5a295a2b3ba93b932)) = box5674_13_gram120_run8 := by decide +kernel

private theorem box5674_13_gram120_run : box5674_13_gram119_left.bind (run row5674Orientation.signs 15 0x9732329772a5a295a2b3ba93b932759095bab396ba93b29372939063b932) = box5674_13_gram120_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x9732329772a5a295a2b3ba93b932759095bab396ba93b29372939063b932 box5674_13_gram120_run0_eq (box5674_13_gram120_run8_eq)

def box5674_13_gram120 : Tree 12 := .close 15 0x9732329772a5a295a2b3ba93b932759095bab396ba93b29372939063b932
private theorem box5674_13_gram120_checked : box5674_13_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram120_run (by decide +kernel)

private def box5674_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram119_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_13_gram121_run0 : Option (Grid 12) := box5674_13_gram121_run0Rows.map Grid.ofRows
private theorem box5674_13_gram121_run0_eq : (box5674_13_gram119_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_13_gram121_run0 := by decide +kernel

private theorem box5674_13_gram121_run : box5674_13_gram119_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_13_gram121_run0 :=
  box5674_13_gram121_run0_eq

def box5674_13_gram121 : Tree 12 := .close 1 0x9231
private theorem box5674_13_gram121_checked : box5674_13_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram121_run (by decide +kernel)

def box5674_13_gram119 : Tree 12 := .split 5 0xa397b396b293b9329321 3 9 (-114535472172133) box5674_13_gram120 box5674_13_gram121
private theorem box5674_13_gram119_checked : box5674_13_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram119_run box5674_13_gram119_left_eq box5674_13_gram119_right_eq box5674_13_gram120_checked box5674_13_gram121_checked

def box5674_13_gram113 : Tree 12 := .split 0 0x0 7 9 (-95661427252296) box5674_13_gram114 box5674_13_gram119
private theorem box5674_13_gram113_checked : box5674_13_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram113_run box5674_13_gram113_left_eq box5674_13_gram113_right_eq box5674_13_gram114_checked box5674_13_gram119_checked

private theorem box5674_13_gram122_run : box5674_13_gram112_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram112_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram112_right

private def box5674_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_right 0 0 3 9 (-98232667013803) false).map Grid.toRows)
private def box5674_13_gram122_left : Option (Grid 12) := box5674_13_gram122_leftRows.map Grid.ofRows
private theorem box5674_13_gram122_left_eq : splitChild? row5674Orientation.signs box5674_13_gram112_right 0 0 3 9 (-98232667013803) false = box5674_13_gram122_left := by decide +kernel

private def box5674_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram112_right 0 0 3 9 (-98232667013803) true).map Grid.toRows)
private def box5674_13_gram122_right : Option (Grid 12) := box5674_13_gram122_rightRows.map Grid.ofRows
private theorem box5674_13_gram122_right_eq : splitChild? row5674Orientation.signs box5674_13_gram112_right 0 0 3 9 (-98232667013803) true = box5674_13_gram122_right := by decide +kernel

private def box5674_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram122_left.bind (run row5674Orientation.signs 8 0xa29595b6b396b162b062b9324091b2939063))).map Grid.toRows)
private def box5674_13_gram123_run0 : Option (Grid 12) := box5674_13_gram123_run0Rows.map Grid.ofRows
private theorem box5674_13_gram123_run0_eq : (box5674_13_gram122_left.bind (run row5674Orientation.signs 8 0xa29595b6b396b162b062b9324091b2939063)) = box5674_13_gram123_run0 := by decide +kernel

private def box5674_13_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram123_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_13_gram123_run8 : Option (Grid 12) := box5674_13_gram123_run8Rows.map Grid.ofRows
private theorem box5674_13_gram123_run8_eq : (box5674_13_gram123_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_13_gram123_run8 := by decide +kernel

private theorem box5674_13_gram123_run : box5674_13_gram122_left.bind (run row5674Orientation.signs 9 0xa29595b6b396b162b062b9324091b2939063) = box5674_13_gram123_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa29595b6b396b162b062b9324091b2939063 box5674_13_gram123_run0_eq (box5674_13_gram123_run8_eq)

private def box5674_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram123_run8 0 0 7 9 (-95661427252296) false).map Grid.toRows)
private def box5674_13_gram123_left : Option (Grid 12) := box5674_13_gram123_leftRows.map Grid.ofRows
private theorem box5674_13_gram123_left_eq : splitChild? row5674Orientation.signs box5674_13_gram123_run8 0 0 7 9 (-95661427252296) false = box5674_13_gram123_left := by decide +kernel

private def box5674_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram123_run8 0 0 7 9 (-95661427252296) true).map Grid.toRows)
private def box5674_13_gram123_right : Option (Grid 12) := box5674_13_gram123_rightRows.map Grid.ofRows
private theorem box5674_13_gram123_right_eq : splitChild? row5674Orientation.signs box5674_13_gram123_run8 0 0 7 9 (-95661427252296) true = box5674_13_gram123_right := by decide +kernel

private def box5674_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram123_left.bind (run row5674Orientation.signs 5 0xb470a397b79676937490))).map Grid.toRows)
private def box5674_13_gram124_run0 : Option (Grid 12) := box5674_13_gram124_run0Rows.map Grid.ofRows
private theorem box5674_13_gram124_run0_eq : (box5674_13_gram123_left.bind (run row5674Orientation.signs 5 0xb470a397b79676937490)) = box5674_13_gram124_run0 := by decide +kernel

private theorem box5674_13_gram124_run : box5674_13_gram123_left.bind (run row5674Orientation.signs 5 0xb470a397b79676937490) = box5674_13_gram124_run0 :=
  box5674_13_gram124_run0_eq

private def box5674_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram124_run0 0 0 1 9 (89519459289584) false).map Grid.toRows)
private def box5674_13_gram124_left : Option (Grid 12) := box5674_13_gram124_leftRows.map Grid.ofRows
private theorem box5674_13_gram124_left_eq : splitChild? row5674Orientation.signs box5674_13_gram124_run0 0 0 1 9 (89519459289584) false = box5674_13_gram124_left := by decide +kernel

private def box5674_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram124_run0 0 0 1 9 (89519459289584) true).map Grid.toRows)
private def box5674_13_gram124_right : Option (Grid 12) := box5674_13_gram124_rightRows.map Grid.ofRows
private theorem box5674_13_gram124_right_eq : splitChild? row5674Orientation.signs box5674_13_gram124_run0 0 0 1 9 (89519459289584) true = box5674_13_gram124_right := by decide +kernel

private theorem box5674_13_gram125_run : box5674_13_gram124_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram124_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram124_left

private def box5674_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram124_left 0 0 3 9 (-114037284214794) false).map Grid.toRows)
private def box5674_13_gram125_left : Option (Grid 12) := box5674_13_gram125_leftRows.map Grid.ofRows
private theorem box5674_13_gram125_left_eq : splitChild? row5674Orientation.signs box5674_13_gram124_left 0 0 3 9 (-114037284214794) false = box5674_13_gram125_left := by decide +kernel

private def box5674_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram124_left 0 0 3 9 (-114037284214794) true).map Grid.toRows)
private def box5674_13_gram125_right : Option (Grid 12) := box5674_13_gram125_rightRows.map Grid.ofRows
private theorem box5674_13_gram125_right_eq : splitChild? row5674Orientation.signs box5674_13_gram124_left 0 0 3 9 (-114037284214794) true = box5674_13_gram125_right := by decide +kernel

private def box5674_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram125_left.bind (run row5674Orientation.signs 8 0x3120329792a572a5a295a2b3b2a3ba32759095baa397b396a2b3ba93b29372939063b932))).map Grid.toRows)
private def box5674_13_gram126_run0 : Option (Grid 12) := box5674_13_gram126_run0Rows.map Grid.ofRows
private theorem box5674_13_gram126_run0_eq : (box5674_13_gram125_left.bind (run row5674Orientation.signs 8 0x3120329792a572a5a295a2b3b2a3ba32759095baa397b396a2b3ba93b29372939063b932)) = box5674_13_gram126_run0 := by decide +kernel

private def box5674_13_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram126_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a295a2b3b2a3ba32759095ba))).map Grid.toRows)
private def box5674_13_gram126_run8 : Option (Grid 12) := box5674_13_gram126_run8Rows.map Grid.ofRows
private theorem box5674_13_gram126_run8_eq : (box5674_13_gram126_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a295a2b3b2a3ba32759095ba)) = box5674_13_gram126_run8 := by decide +kernel

private def box5674_13_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram126_run8.bind (run row5674Orientation.signs 2 0x31203297))).map Grid.toRows)
private def box5674_13_gram126_run16 : Option (Grid 12) := box5674_13_gram126_run16Rows.map Grid.ofRows
private theorem box5674_13_gram126_run16_eq : (box5674_13_gram126_run8.bind (run row5674Orientation.signs 2 0x31203297)) = box5674_13_gram126_run16 := by decide +kernel

private theorem box5674_13_gram126_run : box5674_13_gram125_left.bind (run row5674Orientation.signs 18 0x3120329792a572a5a295a2b3b2a3ba32759095baa397b396a2b3ba93b29372939063b932) = box5674_13_gram126_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x3120329792a572a5a295a2b3b2a3ba32759095baa397b396a2b3ba93b29372939063b932 box5674_13_gram126_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x3120329792a572a5a295a2b3b2a3ba32759095ba box5674_13_gram126_run8_eq (box5674_13_gram126_run16_eq))

def box5674_13_gram126 : Tree 12 := .close 18 0x3120329792a572a5a295a2b3b2a3ba32759095baa397b396a2b3ba93b29372939063b932
private theorem box5674_13_gram126_checked : box5674_13_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram126_run (by decide +kernel)

private def box5674_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram125_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b3a2759095baa2b3ba93b293729392639063b932))).map Grid.toRows)
private def box5674_13_gram127_run0 : Option (Grid 12) := box5674_13_gram127_run0Rows.map Grid.ofRows
private theorem box5674_13_gram127_run0_eq : (box5674_13_gram125_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b3a2759095baa2b3ba93b293729392639063b932)) = box5674_13_gram127_run0 := by decide +kernel

private def box5674_13_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram127_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b3a27590))).map Grid.toRows)
private def box5674_13_gram127_run8 : Option (Grid 12) := box5674_13_gram127_run8Rows.map Grid.ofRows
private theorem box5674_13_gram127_run8_eq : (box5674_13_gram127_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b3a27590)) = box5674_13_gram127_run8 := by decide +kernel

private theorem box5674_13_gram127_run : box5674_13_gram125_right.bind (run row5674Orientation.signs 13 0x72a5a295a2b3b3a2759095baa2b3ba93b293729392639063b932) = box5674_13_gram127_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a295a2b3b3a2759095baa2b3ba93b293729392639063b932 box5674_13_gram127_run0_eq (box5674_13_gram127_run8_eq)

def box5674_13_gram127 : Tree 12 := .close 13 0x72a5a295a2b3b3a2759095baa2b3ba93b293729392639063b932
private theorem box5674_13_gram127_checked : box5674_13_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram127_run (by decide +kernel)

def box5674_13_gram125 : Tree 12 := .split 0 0x0 3 9 (-114037284214794) box5674_13_gram126 box5674_13_gram127
private theorem box5674_13_gram125_checked : box5674_13_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram125_run box5674_13_gram125_left_eq box5674_13_gram125_right_eq box5674_13_gram126_checked box5674_13_gram127_checked

private def box5674_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram124_right.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932b29142914210b194b932439140919261))).map Grid.toRows)
private def box5674_13_gram128_run0 : Option (Grid 12) := box5674_13_gram128_run0Rows.map Grid.ofRows
private theorem box5674_13_gram128_run0_eq : (box5674_13_gram124_right.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932b29142914210b194b932439140919261)) = box5674_13_gram128_run0 := by decide +kernel

private def box5674_13_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram128_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932))).map Grid.toRows)
private def box5674_13_gram128_run8 : Option (Grid 12) := box5674_13_gram128_run8Rows.map Grid.ofRows
private theorem box5674_13_gram128_run8_eq : (box5674_13_gram128_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932)) = box5674_13_gram128_run8 := by decide +kernel

private def box5674_13_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram128_run8.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062))).map Grid.toRows)
private def box5674_13_gram128_run16 : Option (Grid 12) := box5674_13_gram128_run16Rows.map Grid.ofRows
private theorem box5674_13_gram128_run16_eq : (box5674_13_gram128_run8.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062)) = box5674_13_gram128_run16 := by decide +kernel

private def box5674_13_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram128_run16.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194))).map Grid.toRows)
private def box5674_13_gram128_run24 : Option (Grid 12) := box5674_13_gram128_run24Rows.map Grid.ofRows
private theorem box5674_13_gram128_run24_eq : (box5674_13_gram128_run16.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b932b291b430b194)) = box5674_13_gram128_run24 := by decide +kernel

private def box5674_13_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram128_run24.bind (run row5674Orientation.signs 2 0xb194b491))).map Grid.toRows)
private def box5674_13_gram128_run32 : Option (Grid 12) := box5674_13_gram128_run32Rows.map Grid.ofRows
private theorem box5674_13_gram128_run32_eq : (box5674_13_gram128_run24.bind (run row5674Orientation.signs 2 0xb194b491)) = box5674_13_gram128_run32 := by decide +kernel

private theorem box5674_13_gram128_run : box5674_13_gram124_right.bind (run row5674Orientation.signs 34 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932b29142914210b194b932439140919261) = box5674_13_gram128_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932b29142914210b194b932439140919261 box5674_13_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932 box5674_13_gram128_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062 box5674_13_gram128_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb194b491b941b921b194b162b932b291b430b194 box5674_13_gram128_run24_eq (box5674_13_gram128_run32_eq))))

def box5674_13_gram128 : Tree 12 := .close 34 0xb194b491b941b921b194b162b932b291b430b194b062b291b031b430b396b194b162b062b932b291b0314021b396b194b162b932b29142914210b194b932439140919261
private theorem box5674_13_gram128_checked : box5674_13_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram128_run (by decide +kernel)

def box5674_13_gram124 : Tree 12 := .split 5 0xb470a397b79676937490 1 9 (89519459289584) box5674_13_gram125 box5674_13_gram128
private theorem box5674_13_gram124_checked : box5674_13_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram124_run box5674_13_gram124_left_eq box5674_13_gram124_right_eq box5674_13_gram125_checked box5674_13_gram128_checked

private def box5674_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram123_right.bind (run row5674Orientation.signs 2 0xa3977590))).map Grid.toRows)
private def box5674_13_gram129_run0 : Option (Grid 12) := box5674_13_gram129_run0Rows.map Grid.ofRows
private theorem box5674_13_gram129_run0_eq : (box5674_13_gram123_right.bind (run row5674Orientation.signs 2 0xa3977590)) = box5674_13_gram129_run0 := by decide +kernel

private theorem box5674_13_gram129_run : box5674_13_gram123_right.bind (run row5674Orientation.signs 2 0xa3977590) = box5674_13_gram129_run0 :=
  box5674_13_gram129_run0_eq

private def box5674_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram129_run0 0 0 1 9 (89519459289584) false).map Grid.toRows)
private def box5674_13_gram129_left : Option (Grid 12) := box5674_13_gram129_leftRows.map Grid.ofRows
private theorem box5674_13_gram129_left_eq : splitChild? row5674Orientation.signs box5674_13_gram129_run0 0 0 1 9 (89519459289584) false = box5674_13_gram129_left := by decide +kernel

private def box5674_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram129_run0 0 0 1 9 (89519459289584) true).map Grid.toRows)
private def box5674_13_gram129_right : Option (Grid 12) := box5674_13_gram129_rightRows.map Grid.ofRows
private theorem box5674_13_gram129_right_eq : splitChild? row5674Orientation.signs box5674_13_gram129_run0 0 0 1 9 (89519459289584) true = box5674_13_gram129_right := by decide +kernel

private theorem box5674_13_gram130_run : box5674_13_gram129_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram129_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram129_left

private def box5674_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram129_left 0 0 3 9 (-114037284214794) false).map Grid.toRows)
private def box5674_13_gram130_left : Option (Grid 12) := box5674_13_gram130_leftRows.map Grid.ofRows
private theorem box5674_13_gram130_left_eq : splitChild? row5674Orientation.signs box5674_13_gram129_left 0 0 3 9 (-114037284214794) false = box5674_13_gram130_left := by decide +kernel

private def box5674_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram129_left 0 0 3 9 (-114037284214794) true).map Grid.toRows)
private def box5674_13_gram130_right : Option (Grid 12) := box5674_13_gram130_rightRows.map Grid.ofRows
private theorem box5674_13_gram130_right_eq : splitChild? row5674Orientation.signs box5674_13_gram129_left 0 0 3 9 (-114037284214794) true = box5674_13_gram130_right := by decide +kernel

private def box5674_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram130_left.bind (run row5674Orientation.signs 8 0x9732329772a5a29595b3a2b3ba93759095ba53a7a397b396ba93b29372939063b932))).map Grid.toRows)
private def box5674_13_gram131_run0 : Option (Grid 12) := box5674_13_gram131_run0Rows.map Grid.ofRows
private theorem box5674_13_gram131_run0_eq : (box5674_13_gram130_left.bind (run row5674Orientation.signs 8 0x9732329772a5a29595b3a2b3ba93759095ba53a7a397b396ba93b29372939063b932)) = box5674_13_gram131_run0 := by decide +kernel

private def box5674_13_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram131_run0.bind (run row5674Orientation.signs 8 0x9732329772a5a29595b3a2b3ba93759095ba))).map Grid.toRows)
private def box5674_13_gram131_run8 : Option (Grid 12) := box5674_13_gram131_run8Rows.map Grid.ofRows
private theorem box5674_13_gram131_run8_eq : (box5674_13_gram131_run0.bind (run row5674Orientation.signs 8 0x9732329772a5a29595b3a2b3ba93759095ba)) = box5674_13_gram131_run8 := by decide +kernel

private def box5674_13_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram131_run8.bind (run row5674Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5674_13_gram131_run16 : Option (Grid 12) := box5674_13_gram131_run16Rows.map Grid.ofRows
private theorem box5674_13_gram131_run16_eq : (box5674_13_gram131_run8.bind (run row5674Orientation.signs 1 0x9732)) = box5674_13_gram131_run16 := by decide +kernel

private theorem box5674_13_gram131_run : box5674_13_gram130_left.bind (run row5674Orientation.signs 17 0x9732329772a5a29595b3a2b3ba93759095ba53a7a397b396ba93b29372939063b932) = box5674_13_gram131_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x9732329772a5a29595b3a2b3ba93759095ba53a7a397b396ba93b29372939063b932 box5674_13_gram131_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x9732329772a5a29595b3a2b3ba93759095ba box5674_13_gram131_run8_eq (box5674_13_gram131_run16_eq))

def box5674_13_gram131 : Tree 12 := .close 17 0x9732329772a5a29595b3a2b3ba93759095ba53a7a397b396ba93b29372939063b932
private theorem box5674_13_gram131_checked : box5674_13_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram131_run (by decide +kernel)

private def box5674_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram130_right.bind (run row5674Orientation.signs 8 0x72a5759353b253a73296a2b3ba93b29372939263))).map Grid.toRows)
private def box5674_13_gram132_run0 : Option (Grid 12) := box5674_13_gram132_run0Rows.map Grid.ofRows
private theorem box5674_13_gram132_run0_eq : (box5674_13_gram130_right.bind (run row5674Orientation.signs 8 0x72a5759353b253a73296a2b3ba93b29372939263)) = box5674_13_gram132_run0 := by decide +kernel

private def box5674_13_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram132_run0.bind (run row5674Orientation.signs 2 0x72a57593))).map Grid.toRows)
private def box5674_13_gram132_run8 : Option (Grid 12) := box5674_13_gram132_run8Rows.map Grid.ofRows
private theorem box5674_13_gram132_run8_eq : (box5674_13_gram132_run0.bind (run row5674Orientation.signs 2 0x72a57593)) = box5674_13_gram132_run8 := by decide +kernel

private theorem box5674_13_gram132_run : box5674_13_gram130_right.bind (run row5674Orientation.signs 10 0x72a5759353b253a73296a2b3ba93b29372939263) = box5674_13_gram132_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a5759353b253a73296a2b3ba93b29372939263 box5674_13_gram132_run0_eq (box5674_13_gram132_run8_eq)

def box5674_13_gram132 : Tree 12 := .close 10 0x72a5759353b253a73296a2b3ba93b29372939263
private theorem box5674_13_gram132_checked : box5674_13_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram132_run (by decide +kernel)

def box5674_13_gram130 : Tree 12 := .split 0 0x0 3 9 (-114037284214794) box5674_13_gram131 box5674_13_gram132
private theorem box5674_13_gram130_checked : box5674_13_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram129_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram130_run box5674_13_gram130_left_eq box5674_13_gram130_right_eq box5674_13_gram131_checked box5674_13_gram132_checked

private def box5674_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram129_right.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021b194b9324291b4304210439140919261))).map Grid.toRows)
private def box5674_13_gram133_run0 : Option (Grid 12) := box5674_13_gram133_run0Rows.map Grid.ofRows
private theorem box5674_13_gram133_run0_eq : (box5674_13_gram129_right.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021b194b9324291b4304210439140919261)) = box5674_13_gram133_run0 := by decide +kernel

private def box5674_13_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram133_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021))).map Grid.toRows)
private def box5674_13_gram133_run8 : Option (Grid 12) := box5674_13_gram133_run8Rows.map Grid.ofRows
private theorem box5674_13_gram133_run8_eq : (box5674_13_gram133_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021)) = box5674_13_gram133_run8 := by decide +kernel

private def box5674_13_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram133_run8.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932))).map Grid.toRows)
private def box5674_13_gram133_run16 : Option (Grid 12) := box5674_13_gram133_run16Rows.map Grid.ofRows
private theorem box5674_13_gram133_run16_eq : (box5674_13_gram133_run8.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932)) = box5674_13_gram133_run16 := by decide +kernel

private def box5674_13_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram133_run16.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062))).map Grid.toRows)
private def box5674_13_gram133_run24 : Option (Grid 12) := box5674_13_gram133_run24Rows.map Grid.ofRows
private theorem box5674_13_gram133_run24_eq : (box5674_13_gram133_run16.bind (run row5674Orientation.signs 8 0xb194b491b941b921b194b162b291b921b430b194b162b062)) = box5674_13_gram133_run24 := by decide +kernel

private def box5674_13_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram133_run24.bind (run row5674Orientation.signs 4 0xb194b491b941b921))).map Grid.toRows)
private def box5674_13_gram133_run32 : Option (Grid 12) := box5674_13_gram133_run32Rows.map Grid.ofRows
private theorem box5674_13_gram133_run32_eq : (box5674_13_gram133_run24.bind (run row5674Orientation.signs 4 0xb194b491b941b921)) = box5674_13_gram133_run32 := by decide +kernel

private theorem box5674_13_gram133_run : box5674_13_gram129_right.bind (run row5674Orientation.signs 36 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021b194b9324291b4304210439140919261) = box5674_13_gram133_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021b194b9324291b4304210439140919261 box5674_13_gram133_run0_eq (run_from_eq row5674Orientation.signs 8 20 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021 box5674_13_gram133_run8_eq (run_from_eq row5674Orientation.signs 8 12 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932 box5674_13_gram133_run16_eq (run_from_eq row5674Orientation.signs 8 4 0xb194b491b941b921b194b162b291b921b430b194b162b062 box5674_13_gram133_run24_eq (box5674_13_gram133_run32_eq))))

def box5674_13_gram133 : Tree 12 := .close 36 0xb194b491b941b921b194b162b291b921b430b194b162b062b291b031b430b396b194b162b062b932b291b031b396b194b162b932b2914021b194b9324291b4304210439140919261
private theorem box5674_13_gram133_checked : box5674_13_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram133_run (by decide +kernel)

def box5674_13_gram129 : Tree 12 := .split 2 0xa3977590 1 9 (89519459289584) box5674_13_gram130 box5674_13_gram133
private theorem box5674_13_gram129_checked : box5674_13_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram129_run box5674_13_gram129_left_eq box5674_13_gram129_right_eq box5674_13_gram130_checked box5674_13_gram133_checked

def box5674_13_gram123 : Tree 12 := .split 9 0xa29595b6b396b162b062b9324091b2939063 7 9 (-95661427252296) box5674_13_gram124 box5674_13_gram129
private theorem box5674_13_gram123_checked : box5674_13_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram123_run box5674_13_gram123_left_eq box5674_13_gram123_right_eq box5674_13_gram124_checked box5674_13_gram129_checked

private def box5674_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram122_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29362b93295baa39753963296ba93b2939263b932))).map Grid.toRows)
private def box5674_13_gram134_run0 : Option (Grid 12) := box5674_13_gram134_run0Rows.map Grid.ofRows
private theorem box5674_13_gram134_run0_eq : (box5674_13_gram122_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29362b93295baa39753963296ba93b2939263b932)) = box5674_13_gram134_run0 := by decide +kernel

private def box5674_13_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram134_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29362b932))).map Grid.toRows)
private def box5674_13_gram134_run8 : Option (Grid 12) := box5674_13_gram134_run8Rows.map Grid.ofRows
private theorem box5674_13_gram134_run8_eq : (box5674_13_gram134_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29362b932)) = box5674_13_gram134_run8 := by decide +kernel

private def box5674_13_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram134_run8.bind (run row5674Orientation.signs 3 0x72a5a29595b3))).map Grid.toRows)
private def box5674_13_gram134_run16 : Option (Grid 12) := box5674_13_gram134_run16Rows.map Grid.ofRows
private theorem box5674_13_gram134_run16_eq : (box5674_13_gram134_run8.bind (run row5674Orientation.signs 3 0x72a5a29595b3)) = box5674_13_gram134_run16 := by decide +kernel

private theorem box5674_13_gram134_run : box5674_13_gram122_right.bind (run row5674Orientation.signs 19 0x72a5a29595b3a2b37593b2937293926353b29362b93295baa39753963296ba93b2939263b932) = box5674_13_gram134_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a5a29595b3a2b37593b2937293926353b29362b93295baa39753963296ba93b2939263b932 box5674_13_gram134_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a29595b3a2b37593b2937293926353b29362b932 box5674_13_gram134_run8_eq (box5674_13_gram134_run16_eq))

def box5674_13_gram134 : Tree 12 := .close 19 0x72a5a29595b3a2b37593b2937293926353b29362b93295baa39753963296ba93b2939263b932
private theorem box5674_13_gram134_checked : box5674_13_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram122_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram134_run (by decide +kernel)

def box5674_13_gram122 : Tree 12 := .split 0 0x0 3 9 (-98232667013803) box5674_13_gram123 box5674_13_gram134
private theorem box5674_13_gram122_checked : box5674_13_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram122_run box5674_13_gram122_left_eq box5674_13_gram122_right_eq box5674_13_gram123_checked box5674_13_gram134_checked

def box5674_13_gram112 : Tree 12 := .split 1 0xa397 1 9 (70131484118791) box5674_13_gram113 box5674_13_gram122
private theorem box5674_13_gram112_checked : box5674_13_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram112_run box5674_13_gram112_left_eq box5674_13_gram112_right_eq box5674_13_gram113_checked box5674_13_gram122_checked

private theorem box5674_13_gram135_run : box5674_13_gram111_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram111_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram111_right

private def box5674_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram111_right 0 0 1 9 (70131484118791) false).map Grid.toRows)
private def box5674_13_gram135_left : Option (Grid 12) := box5674_13_gram135_leftRows.map Grid.ofRows
private theorem box5674_13_gram135_left_eq : splitChild? row5674Orientation.signs box5674_13_gram111_right 0 0 1 9 (70131484118791) false = box5674_13_gram135_left := by decide +kernel

private def box5674_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram111_right 0 0 1 9 (70131484118791) true).map Grid.toRows)
private def box5674_13_gram135_right : Option (Grid 12) := box5674_13_gram135_rightRows.map Grid.ofRows
private theorem box5674_13_gram135_right_eq : splitChild? row5674Orientation.signs box5674_13_gram111_right 0 0 1 9 (70131484118791) true = box5674_13_gram135_right := by decide +kernel

private def box5674_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram135_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321))).map Grid.toRows)
private def box5674_13_gram136_run0 : Option (Grid 12) := box5674_13_gram136_run0Rows.map Grid.ofRows
private theorem box5674_13_gram136_run0_eq : (box5674_13_gram135_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321)) = box5674_13_gram136_run0 := by decide +kernel

private theorem box5674_13_gram136_run : box5674_13_gram135_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321) = box5674_13_gram136_run0 :=
  box5674_13_gram136_run0_eq

private def box5674_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram136_run0 0 0 7 9 (-50342003818984) false).map Grid.toRows)
private def box5674_13_gram136_left : Option (Grid 12) := box5674_13_gram136_leftRows.map Grid.ofRows
private theorem box5674_13_gram136_left_eq : splitChild? row5674Orientation.signs box5674_13_gram136_run0 0 0 7 9 (-50342003818984) false = box5674_13_gram136_left := by decide +kernel

private def box5674_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram136_run0 0 0 7 9 (-50342003818984) true).map Grid.toRows)
private def box5674_13_gram136_right : Option (Grid 12) := box5674_13_gram136_rightRows.map Grid.ofRows
private theorem box5674_13_gram136_right_eq : splitChild? row5674Orientation.signs box5674_13_gram136_run0 0 0 7 9 (-50342003818984) true = box5674_13_gram136_right := by decide +kernel

private def box5674_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram136_left.bind (run row5674Orientation.signs 8 0x506265a77590a697a39795b6b39676939063b932))).map Grid.toRows)
private def box5674_13_gram137_run0 : Option (Grid 12) := box5674_13_gram137_run0Rows.map Grid.ofRows
private theorem box5674_13_gram137_run0_eq : (box5674_13_gram136_left.bind (run row5674Orientation.signs 8 0x506265a77590a697a39795b6b39676939063b932)) = box5674_13_gram137_run0 := by decide +kernel

private def box5674_13_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram137_run0.bind (run row5674Orientation.signs 2 0x506265a7))).map Grid.toRows)
private def box5674_13_gram137_run8 : Option (Grid 12) := box5674_13_gram137_run8Rows.map Grid.ofRows
private theorem box5674_13_gram137_run8_eq : (box5674_13_gram137_run0.bind (run row5674Orientation.signs 2 0x506265a7)) = box5674_13_gram137_run8 := by decide +kernel

private theorem box5674_13_gram137_run : box5674_13_gram136_left.bind (run row5674Orientation.signs 10 0x506265a77590a697a39795b6b39676939063b932) = box5674_13_gram137_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x506265a77590a697a39795b6b39676939063b932 box5674_13_gram137_run0_eq (box5674_13_gram137_run8_eq)

private def box5674_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram137_run8 0 0 3 9 (-114520957032026) false).map Grid.toRows)
private def box5674_13_gram137_left : Option (Grid 12) := box5674_13_gram137_leftRows.map Grid.ofRows
private theorem box5674_13_gram137_left_eq : splitChild? row5674Orientation.signs box5674_13_gram137_run8 0 0 3 9 (-114520957032026) false = box5674_13_gram137_left := by decide +kernel

private def box5674_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram137_run8 0 0 3 9 (-114520957032026) true).map Grid.toRows)
private def box5674_13_gram137_right : Option (Grid 12) := box5674_13_gram137_rightRows.map Grid.ofRows
private theorem box5674_13_gram137_right_eq : splitChild? row5674Orientation.signs box5674_13_gram137_run8 0 0 3 9 (-114520957032026) true = box5674_13_gram137_right := by decide +kernel

private def box5674_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram137_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196ba937693b293729390739063b9327590))).map Grid.toRows)
private def box5674_13_gram138_run0 : Option (Grid 12) := box5674_13_gram138_run0Rows.map Grid.ofRows
private theorem box5674_13_gram138_run0_eq : (box5674_13_gram137_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196ba937693b293729390739063b9327590)) = box5674_13_gram138_run0 := by decide +kernel

private def box5674_13_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196))).map Grid.toRows)
private def box5674_13_gram138_run8 : Option (Grid 12) := box5674_13_gram138_run8Rows.map Grid.ofRows
private theorem box5674_13_gram138_run8_eq : (box5674_13_gram138_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196)) = box5674_13_gram138_run8 := by decide +kernel

private def box5674_13_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba))).map Grid.toRows)
private def box5674_13_gram138_run16 : Option (Grid 12) := box5674_13_gram138_run16Rows.map Grid.ofRows
private theorem box5674_13_gram138_run16_eq : (box5674_13_gram138_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba)) = box5674_13_gram138_run16 := by decide +kernel

private def box5674_13_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173))).map Grid.toRows)
private def box5674_13_gram138_run24 : Option (Grid 12) := box5674_13_gram138_run24Rows.map Grid.ofRows
private theorem box5674_13_gram138_run24_eq : (box5674_13_gram138_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173)) = box5674_13_gram138_run24 := by decide +kernel

private def box5674_13_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097))).map Grid.toRows)
private def box5674_13_gram138_run32 : Option (Grid 12) := box5674_13_gram138_run32Rows.map Grid.ofRows
private theorem box5674_13_gram138_run32_eq : (box5674_13_gram138_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097)) = box5674_13_gram138_run32 := by decide +kernel

private def box5674_13_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b391737192))).map Grid.toRows)
private def box5674_13_gram138_run40 : Option (Grid 12) := box5674_13_gram138_run40Rows.map Grid.ofRows
private theorem box5674_13_gram138_run40_eq : (box5674_13_gram138_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b391737192)) = box5674_13_gram138_run40 := by decide +kernel

private def box5674_13_gram138_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b0524391409175904290))).map Grid.toRows)
private def box5674_13_gram138_run48 : Option (Grid 12) := box5674_13_gram138_run48Rows.map Grid.ofRows
private theorem box5674_13_gram138_run48_eq : (box5674_13_gram138_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b0524391409175904290)) = box5674_13_gram138_run48 := by decide +kernel

private def box5674_13_gram138_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3))).map Grid.toRows)
private def box5674_13_gram138_run56 : Option (Grid 12) := box5674_13_gram138_run56Rows.map Grid.ofRows
private theorem box5674_13_gram138_run56_eq : (box5674_13_gram138_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3)) = box5674_13_gram138_run56 := by decide +kernel

private def box5674_13_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run56.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b26543914091))).map Grid.toRows)
private def box5674_13_gram138_run64 : Option (Grid 12) := box5674_13_gram138_run64Rows.map Grid.ofRows
private theorem box5674_13_gram138_run64_eq : (box5674_13_gram138_run56.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b26543914091)) = box5674_13_gram138_run64 := by decide +kernel

private def box5674_13_gram138_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run64.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230))).map Grid.toRows)
private def box5674_13_gram138_run72 : Option (Grid 12) := box5674_13_gram138_run72Rows.map Grid.ofRows
private theorem box5674_13_gram138_run72_eq : (box5674_13_gram138_run64.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b43242914230)) = box5674_13_gram138_run72 := by decide +kernel

private def box5674_13_gram138_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram138_run72.bind (run row5674Orientation.signs 4 0x30b1b031b396b184))).map Grid.toRows)
private def box5674_13_gram138_run80 : Option (Grid 12) := box5674_13_gram138_run80Rows.map Grid.ofRows
private theorem box5674_13_gram138_run80_eq : (box5674_13_gram138_run72.bind (run row5674Orientation.signs 4 0x30b1b031b396b184)) = box5674_13_gram138_run80 := by decide +kernel

private theorem box5674_13_gram138_run : box5674_13_gram137_left.bind (run row5674Orientation.signs 84 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196ba937693b293729390739063b9327590) = box5674_13_gram138_run80 :=
  run_from_eq row5674Orientation.signs 8 76 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196ba937693b293729390739063b9327590 box5674_13_gram138_run0_eq (run_from_eq row5674Orientation.signs 8 68 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196 box5674_13_gram138_run8_eq (run_from_eq row5674Orientation.signs 8 60 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba box5674_13_gram138_run16_eq (run_from_eq row5674Orientation.signs 8 52 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173 box5674_13_gram138_run24_eq (run_from_eq row5674Orientation.signs 8 44 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097 box5674_13_gram138_run32_eq (run_from_eq row5674Orientation.signs 8 36 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b391737192 box5674_13_gram138_run40_eq (run_from_eq row5674Orientation.signs 8 28 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b0524391409175904290 box5674_13_gram138_run48_eq (run_from_eq row5674Orientation.signs 8 20 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3 box5674_13_gram138_run56_eq (run_from_eq row5674Orientation.signs 8 12 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b26543914091 box5674_13_gram138_run64_eq (run_from_eq row5674Orientation.signs 8 4 0x30b1b031b396b184817474927192b052b932b43242914230 box5674_13_gram138_run72_eq (box5674_13_gram138_run80_eq))))))))))

def box5674_13_gram138 : Tree 12 := .close 84 0x30b1b031b396b184817474927192b052b932b43242914230213074b8509732b5b275b2654391409165217590b430512053a7509795b351b3917371925062b05243914091759042906520532053a7509772a595b3917371925062a29140917590532065a753a75097b796b39672a5a29595b3a293a1739173b07353b2b1625062b9327590532095ba65a753a7a697a3975097b796b3967196ba937693b293729390739063b9327590
private theorem box5674_13_gram138_checked : box5674_13_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram138_run (by decide +kernel)

private def box5674_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram137_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_13_gram139_run0 : Option (Grid 12) := box5674_13_gram139_run0Rows.map Grid.ofRows
private theorem box5674_13_gram139_run0_eq : (box5674_13_gram137_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_13_gram139_run0 := by decide +kernel

private theorem box5674_13_gram139_run : box5674_13_gram137_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_13_gram139_run0 :=
  box5674_13_gram139_run0_eq

def box5674_13_gram139 : Tree 12 := .close 1 0x9231
private theorem box5674_13_gram139_checked : box5674_13_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram139_run (by decide +kernel)

def box5674_13_gram137 : Tree 12 := .split 10 0x506265a77590a697a39795b6b39676939063b932 3 9 (-114520957032026) box5674_13_gram138 box5674_13_gram139
private theorem box5674_13_gram137_checked : box5674_13_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram136_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram137_run box5674_13_gram137_left_eq box5674_13_gram137_right_eq box5674_13_gram138_checked box5674_13_gram139_checked

private def box5674_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram136_right.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062b93265a7a697b7967196907690737691))).map Grid.toRows)
private def box5674_13_gram140_run0 : Option (Grid 12) := box5674_13_gram140_run0Rows.map Grid.ofRows
private theorem box5674_13_gram140_run0_eq : (box5674_13_gram136_right.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062b93265a7a697b7967196907690737691)) = box5674_13_gram140_run0 := by decide +kernel

private def box5674_13_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram140_run0.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062))).map Grid.toRows)
private def box5674_13_gram140_run8 : Option (Grid 12) := box5674_13_gram140_run8Rows.map Grid.ofRows
private theorem box5674_13_gram140_run8_eq : (box5674_13_gram140_run0.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062)) = box5674_13_gram140_run8 := by decide +kernel

private def box5674_13_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram140_run8.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b06243914091))).map Grid.toRows)
private def box5674_13_gram140_run16 : Option (Grid 12) := box5674_13_gram140_run16Rows.map Grid.ofRows
private theorem box5674_13_gram140_run16_eq : (box5674_13_gram140_run8.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b06243914091)) = box5674_13_gram140_run16 := by decide +kernel

private def box5674_13_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram140_run16.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b430))).map Grid.toRows)
private def box5674_13_gram140_run24 : Option (Grid 12) := box5674_13_gram140_run24Rows.map Grid.ofRows
private theorem box5674_13_gram140_run24_eq : (box5674_13_gram140_run16.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b430)) = box5674_13_gram140_run24 := by decide +kernel

private def box5674_13_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram140_run24.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8))).map Grid.toRows)
private def box5674_13_gram140_run32 : Option (Grid 12) := box5674_13_gram140_run32Rows.map Grid.ofRows
private theorem box5674_13_gram140_run32_eq : (box5674_13_gram140_run24.bind (run row5674Orientation.signs 8 0x92414297421074b84097b47074b8b47074b8)) = box5674_13_gram140_run32 := by decide +kernel

private def box5674_13_gram140_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram140_run32.bind (run row5674Orientation.signs 1 0x9241))).map Grid.toRows)
private def box5674_13_gram140_run40 : Option (Grid 12) := box5674_13_gram140_run40Rows.map Grid.ofRows
private theorem box5674_13_gram140_run40_eq : (box5674_13_gram140_run32.bind (run row5674Orientation.signs 1 0x9241)) = box5674_13_gram140_run40 := by decide +kernel

private theorem box5674_13_gram140_run : box5674_13_gram136_right.bind (run row5674Orientation.signs 41 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062b93265a7a697b7967196907690737691) = box5674_13_gram140_run40 :=
  run_from_eq row5674Orientation.signs 8 33 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062b93265a7a697b7967196907690737691 box5674_13_gram140_run0_eq (run_from_eq row5674Orientation.signs 8 25 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062 box5674_13_gram140_run8_eq (run_from_eq row5674Orientation.signs 8 17 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b06243914091 box5674_13_gram140_run16_eq (run_from_eq row5674Orientation.signs 8 9 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b430 box5674_13_gram140_run24_eq (run_from_eq row5674Orientation.signs 8 1 0x92414297421074b84097b47074b8b47074b8 box5674_13_gram140_run32_eq (box5674_13_gram140_run40_eq)))))

def box5674_13_gram140 : Tree 12 := .close 41 0x92414297421074b84097b47074b8b47074b8b47074b8b0527291409174317031b4305097b396719672b59073b062439140919321759095ba6197ba969173b0735062b93265a7a697b7967196907690737691
private theorem box5674_13_gram140_checked : box5674_13_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram136_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram140_run (by decide +kernel)

def box5674_13_gram136 : Tree 12 := .split 4 0x7693b293b9329321 7 9 (-50342003818984) box5674_13_gram137 box5674_13_gram140
private theorem box5674_13_gram136_checked : box5674_13_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram135_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram136_run box5674_13_gram136_left_eq box5674_13_gram136_right_eq box5674_13_gram137_checked box5674_13_gram140_checked

private theorem box5674_13_gram141_run : box5674_13_gram135_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram135_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram135_right

private def box5674_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram135_right 0 0 3 9 (-98232667013803) false).map Grid.toRows)
private def box5674_13_gram141_left : Option (Grid 12) := box5674_13_gram141_leftRows.map Grid.ofRows
private theorem box5674_13_gram141_left_eq : splitChild? row5674Orientation.signs box5674_13_gram135_right 0 0 3 9 (-98232667013803) false = box5674_13_gram141_left := by decide +kernel

private def box5674_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram135_right 0 0 3 9 (-98232667013803) true).map Grid.toRows)
private def box5674_13_gram141_right : Option (Grid 12) := box5674_13_gram141_rightRows.map Grid.ofRows
private theorem box5674_13_gram141_right_eq : splitChild? row5674Orientation.signs box5674_13_gram135_right 0 0 3 9 (-98232667013803) true = box5674_13_gram141_right := by decide +kernel

private def box5674_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram141_left.bind (run row5674Orientation.signs 6 0x95b6b396b162b932b2939063))).map Grid.toRows)
private def box5674_13_gram142_run0 : Option (Grid 12) := box5674_13_gram142_run0Rows.map Grid.ofRows
private theorem box5674_13_gram142_run0_eq : (box5674_13_gram141_left.bind (run row5674Orientation.signs 6 0x95b6b396b162b932b2939063)) = box5674_13_gram142_run0 := by decide +kernel

private theorem box5674_13_gram142_run : box5674_13_gram141_left.bind (run row5674Orientation.signs 6 0x95b6b396b162b932b2939063) = box5674_13_gram142_run0 :=
  box5674_13_gram142_run0_eq

private def box5674_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram142_run0 0 0 7 9 (-50342003818984) false).map Grid.toRows)
private def box5674_13_gram142_left : Option (Grid 12) := box5674_13_gram142_leftRows.map Grid.ofRows
private theorem box5674_13_gram142_left_eq : splitChild? row5674Orientation.signs box5674_13_gram142_run0 0 0 7 9 (-50342003818984) false = box5674_13_gram142_left := by decide +kernel

private def box5674_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram142_run0 0 0 7 9 (-50342003818984) true).map Grid.toRows)
private def box5674_13_gram142_right : Option (Grid 12) := box5674_13_gram142_rightRows.map Grid.ofRows
private theorem box5674_13_gram142_right_eq : splitChild? row5674Orientation.signs box5674_13_gram142_run0 0 0 7 9 (-50342003818984) true = box5674_13_gram142_right := by decide +kernel

private def box5674_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram142_left.bind (run row5674Orientation.signs 5 0xa1b3a1737163a3977693))).map Grid.toRows)
private def box5674_13_gram143_run0 : Option (Grid 12) := box5674_13_gram143_run0Rows.map Grid.ofRows
private theorem box5674_13_gram143_run0_eq : (box5674_13_gram142_left.bind (run row5674Orientation.signs 5 0xa1b3a1737163a3977693)) = box5674_13_gram143_run0 := by decide +kernel

private theorem box5674_13_gram143_run : box5674_13_gram142_left.bind (run row5674Orientation.signs 5 0xa1b3a1737163a3977693) = box5674_13_gram143_run0 :=
  box5674_13_gram143_run0_eq

private def box5674_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram143_run0 0 0 1 9 (89519459289584) false).map Grid.toRows)
private def box5674_13_gram143_left : Option (Grid 12) := box5674_13_gram143_leftRows.map Grid.ofRows
private theorem box5674_13_gram143_left_eq : splitChild? row5674Orientation.signs box5674_13_gram143_run0 0 0 1 9 (89519459289584) false = box5674_13_gram143_left := by decide +kernel

private def box5674_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram143_run0 0 0 1 9 (89519459289584) true).map Grid.toRows)
private def box5674_13_gram143_right : Option (Grid 12) := box5674_13_gram143_rightRows.map Grid.ofRows
private theorem box5674_13_gram143_right_eq : splitChild? row5674Orientation.signs box5674_13_gram143_run0 0 0 1 9 (89519459289584) true = box5674_13_gram143_right := by decide +kernel

private def box5674_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram143_left.bind (run row5674Orientation.signs 8 0x7590b496649242914230421043914091))).map Grid.toRows)
private def box5674_13_gram144_run0 : Option (Grid 12) := box5674_13_gram144_run0Rows.map Grid.ofRows
private theorem box5674_13_gram144_run0_eq : (box5674_13_gram143_left.bind (run row5674Orientation.signs 8 0x7590b496649242914230421043914091)) = box5674_13_gram144_run0 := by decide +kernel

private theorem box5674_13_gram144_run : box5674_13_gram143_left.bind (run row5674Orientation.signs 8 0x7590b496649242914230421043914091) = box5674_13_gram144_run0 :=
  box5674_13_gram144_run0_eq

private def box5674_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram144_run0 0 0 3 9 (-114037284214794) false).map Grid.toRows)
private def box5674_13_gram144_left : Option (Grid 12) := box5674_13_gram144_leftRows.map Grid.ofRows
private theorem box5674_13_gram144_left_eq : splitChild? row5674Orientation.signs box5674_13_gram144_run0 0 0 3 9 (-114037284214794) false = box5674_13_gram144_left := by decide +kernel

private def box5674_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram144_run0 0 0 3 9 (-114037284214794) true).map Grid.toRows)
private def box5674_13_gram144_right : Option (Grid 12) := box5674_13_gram144_rightRows.map Grid.ofRows
private theorem box5674_13_gram144_right_eq : splitChild? row5674Orientation.signs box5674_13_gram144_run0 0 0 3 9 (-114037284214794) true = box5674_13_gram144_right := by decide +kernel

private def box5674_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram144_left.bind (run row5674Orientation.signs 8 0x42104297409772a5a295a2b3ba9374b8a397b796b3967693b29372939063b4324391))).map Grid.toRows)
private def box5674_13_gram145_run0 : Option (Grid 12) := box5674_13_gram145_run0Rows.map Grid.ofRows
private theorem box5674_13_gram145_run0_eq : (box5674_13_gram144_left.bind (run row5674Orientation.signs 8 0x42104297409772a5a295a2b3ba9374b8a397b796b3967693b29372939063b4324391)) = box5674_13_gram145_run0 := by decide +kernel

private def box5674_13_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram145_run0.bind (run row5674Orientation.signs 8 0x42104297409772a5a295a2b3ba9374b8a397))).map Grid.toRows)
private def box5674_13_gram145_run8 : Option (Grid 12) := box5674_13_gram145_run8Rows.map Grid.ofRows
private theorem box5674_13_gram145_run8_eq : (box5674_13_gram145_run0.bind (run row5674Orientation.signs 8 0x42104297409772a5a295a2b3ba9374b8a397)) = box5674_13_gram145_run8 := by decide +kernel

private def box5674_13_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram145_run8.bind (run row5674Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5674_13_gram145_run16 : Option (Grid 12) := box5674_13_gram145_run16Rows.map Grid.ofRows
private theorem box5674_13_gram145_run16_eq : (box5674_13_gram145_run8.bind (run row5674Orientation.signs 1 0x4210)) = box5674_13_gram145_run16 := by decide +kernel

private theorem box5674_13_gram145_run : box5674_13_gram144_left.bind (run row5674Orientation.signs 17 0x42104297409772a5a295a2b3ba9374b8a397b796b3967693b29372939063b4324391) = box5674_13_gram145_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x42104297409772a5a295a2b3ba9374b8a397b796b3967693b29372939063b4324391 box5674_13_gram145_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x42104297409772a5a295a2b3ba9374b8a397 box5674_13_gram145_run8_eq (box5674_13_gram145_run16_eq))

def box5674_13_gram145 : Tree 12 := .close 17 0x42104297409772a5a295a2b3ba9374b8a397b796b3967693b29372939063b4324391
private theorem box5674_13_gram145_checked : box5674_13_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram144_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram145_run (by decide +kernel)

private def box5674_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram144_right.bind (run row5674Orientation.signs 8 0x72a5a2957293a2b175902130a29795b6329672a5a295b194a2b3ba93b293729392639063b932))).map Grid.toRows)
private def box5674_13_gram146_run0 : Option (Grid 12) := box5674_13_gram146_run0Rows.map Grid.ofRows
private theorem box5674_13_gram146_run0_eq : (box5674_13_gram144_right.bind (run row5674Orientation.signs 8 0x72a5a2957293a2b175902130a29795b6329672a5a295b194a2b3ba93b293729392639063b932)) = box5674_13_gram146_run0 := by decide +kernel

private def box5674_13_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram146_run0.bind (run row5674Orientation.signs 8 0x72a5a2957293a2b175902130a29795b6329672a5a295))).map Grid.toRows)
private def box5674_13_gram146_run8 : Option (Grid 12) := box5674_13_gram146_run8Rows.map Grid.ofRows
private theorem box5674_13_gram146_run8_eq : (box5674_13_gram146_run0.bind (run row5674Orientation.signs 8 0x72a5a2957293a2b175902130a29795b6329672a5a295)) = box5674_13_gram146_run8 := by decide +kernel

private def box5674_13_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram146_run8.bind (run row5674Orientation.signs 3 0x72a5a2957293))).map Grid.toRows)
private def box5674_13_gram146_run16 : Option (Grid 12) := box5674_13_gram146_run16Rows.map Grid.ofRows
private theorem box5674_13_gram146_run16_eq : (box5674_13_gram146_run8.bind (run row5674Orientation.signs 3 0x72a5a2957293)) = box5674_13_gram146_run16 := by decide +kernel

private theorem box5674_13_gram146_run : box5674_13_gram144_right.bind (run row5674Orientation.signs 19 0x72a5a2957293a2b175902130a29795b6329672a5a295b194a2b3ba93b293729392639063b932) = box5674_13_gram146_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a5a2957293a2b175902130a29795b6329672a5a295b194a2b3ba93b293729392639063b932 box5674_13_gram146_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a2957293a2b175902130a29795b6329672a5a295 box5674_13_gram146_run8_eq (box5674_13_gram146_run16_eq))

def box5674_13_gram146 : Tree 12 := .close 19 0x72a5a2957293a2b175902130a29795b6329672a5a295b194a2b3ba93b293729392639063b932
private theorem box5674_13_gram146_checked : box5674_13_gram146.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram144_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram146_run (by decide +kernel)

def box5674_13_gram144 : Tree 12 := .split 8 0x7590b496649242914230421043914091 3 9 (-114037284214794) box5674_13_gram145 box5674_13_gram146
private theorem box5674_13_gram144_checked : box5674_13_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram143_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram144_run box5674_13_gram144_left_eq box5674_13_gram144_right_eq box5674_13_gram145_checked box5674_13_gram146_checked

private def box5674_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram143_right.bind (run row5674Orientation.signs 8 0x904140979074904174904097402174b8b796b4966492b9324291421040919261))).map Grid.toRows)
private def box5674_13_gram147_run0 : Option (Grid 12) := box5674_13_gram147_run0Rows.map Grid.ofRows
private theorem box5674_13_gram147_run0_eq : (box5674_13_gram143_right.bind (run row5674Orientation.signs 8 0x904140979074904174904097402174b8b796b4966492b9324291421040919261)) = box5674_13_gram147_run0 := by decide +kernel

private def box5674_13_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram147_run0.bind (run row5674Orientation.signs 8 0x904140979074904174904097402174b8))).map Grid.toRows)
private def box5674_13_gram147_run8 : Option (Grid 12) := box5674_13_gram147_run8Rows.map Grid.ofRows
private theorem box5674_13_gram147_run8_eq : (box5674_13_gram147_run0.bind (run row5674Orientation.signs 8 0x904140979074904174904097402174b8)) = box5674_13_gram147_run8 := by decide +kernel

private theorem box5674_13_gram147_run : box5674_13_gram143_right.bind (run row5674Orientation.signs 16 0x904140979074904174904097402174b8b796b4966492b9324291421040919261) = box5674_13_gram147_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x904140979074904174904097402174b8b796b4966492b9324291421040919261 box5674_13_gram147_run0_eq (box5674_13_gram147_run8_eq)

def box5674_13_gram147 : Tree 12 := .close 16 0x904140979074904174904097402174b8b796b4966492b9324291421040919261
private theorem box5674_13_gram147_checked : box5674_13_gram147.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram147_run (by decide +kernel)

def box5674_13_gram143 : Tree 12 := .split 5 0xa1b3a1737163a3977693 1 9 (89519459289584) box5674_13_gram144 box5674_13_gram147
private theorem box5674_13_gram143_checked : box5674_13_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram143_run box5674_13_gram143_left_eq box5674_13_gram143_right_eq box5674_13_gram144_checked box5674_13_gram147_checked

private def box5674_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram142_right.bind (run row5674Orientation.signs 8 0x72a5a295429040917290b79676939073))).map Grid.toRows)
private def box5674_13_gram148_run0 : Option (Grid 12) := box5674_13_gram148_run0Rows.map Grid.ofRows
private theorem box5674_13_gram148_run0_eq : (box5674_13_gram142_right.bind (run row5674Orientation.signs 8 0x72a5a295429040917290b79676939073)) = box5674_13_gram148_run0 := by decide +kernel

private theorem box5674_13_gram148_run : box5674_13_gram142_right.bind (run row5674Orientation.signs 8 0x72a5a295429040917290b79676939073) = box5674_13_gram148_run0 :=
  box5674_13_gram148_run0_eq

private def box5674_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram148_run0 0 0 1 9 (89519459289584) false).map Grid.toRows)
private def box5674_13_gram148_left : Option (Grid 12) := box5674_13_gram148_leftRows.map Grid.ofRows
private theorem box5674_13_gram148_left_eq : splitChild? row5674Orientation.signs box5674_13_gram148_run0 0 0 1 9 (89519459289584) false = box5674_13_gram148_left := by decide +kernel

private def box5674_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram148_run0 0 0 1 9 (89519459289584) true).map Grid.toRows)
private def box5674_13_gram148_right : Option (Grid 12) := box5674_13_gram148_rightRows.map Grid.ofRows
private theorem box5674_13_gram148_right_eq : splitChild? row5674Orientation.signs box5674_13_gram148_run0 0 0 1 9 (89519459289584) true = box5674_13_gram148_right := by decide +kernel

private def box5674_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram148_left.bind (run row5674Orientation.signs 8 0x42104297409774b8b4966492429142304391))).map Grid.toRows)
private def box5674_13_gram149_run0 : Option (Grid 12) := box5674_13_gram149_run0Rows.map Grid.ofRows
private theorem box5674_13_gram149_run0_eq : (box5674_13_gram148_left.bind (run row5674Orientation.signs 8 0x42104297409774b8b4966492429142304391)) = box5674_13_gram149_run0 := by decide +kernel

private def box5674_13_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram149_run0.bind (run row5674Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5674_13_gram149_run8 : Option (Grid 12) := box5674_13_gram149_run8Rows.map Grid.ofRows
private theorem box5674_13_gram149_run8_eq : (box5674_13_gram149_run0.bind (run row5674Orientation.signs 1 0x4210)) = box5674_13_gram149_run8 := by decide +kernel

private theorem box5674_13_gram149_run : box5674_13_gram148_left.bind (run row5674Orientation.signs 9 0x42104297409774b8b4966492429142304391) = box5674_13_gram149_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x42104297409774b8b4966492429142304391 box5674_13_gram149_run0_eq (box5674_13_gram149_run8_eq)

def box5674_13_gram149 : Tree 12 := .close 9 0x42104297409774b8b4966492429142304391
private theorem box5674_13_gram149_checked : box5674_13_gram149.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram149_run (by decide +kernel)

private def box5674_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram148_right.bind (run row5674Orientation.signs 6 0x7094402174b8b49664924291))).map Grid.toRows)
private def box5674_13_gram150_run0 : Option (Grid 12) := box5674_13_gram150_run0Rows.map Grid.ofRows
private theorem box5674_13_gram150_run0_eq : (box5674_13_gram148_right.bind (run row5674Orientation.signs 6 0x7094402174b8b49664924291)) = box5674_13_gram150_run0 := by decide +kernel

private theorem box5674_13_gram150_run : box5674_13_gram148_right.bind (run row5674Orientation.signs 6 0x7094402174b8b49664924291) = box5674_13_gram150_run0 :=
  box5674_13_gram150_run0_eq

def box5674_13_gram150 : Tree 12 := .close 6 0x7094402174b8b49664924291
private theorem box5674_13_gram150_checked : box5674_13_gram150.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram148_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram150_run (by decide +kernel)

def box5674_13_gram148 : Tree 12 := .split 8 0x72a5a295429040917290b79676939073 1 9 (89519459289584) box5674_13_gram149 box5674_13_gram150
private theorem box5674_13_gram148_checked : box5674_13_gram148.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram148_run box5674_13_gram148_left_eq box5674_13_gram148_right_eq box5674_13_gram149_checked box5674_13_gram150_checked

def box5674_13_gram142 : Tree 12 := .split 6 0x95b6b396b162b932b2939063 7 9 (-50342003818984) box5674_13_gram143 box5674_13_gram148
private theorem box5674_13_gram142_checked : box5674_13_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram142_run box5674_13_gram142_left_eq box5674_13_gram142_right_eq box5674_13_gram143_checked box5674_13_gram148_checked

private def box5674_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram141_right.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321213095b65396b2963296b2939263b932))).map Grid.toRows)
private def box5674_13_gram151_run0 : Option (Grid 12) := box5674_13_gram151_run0Rows.map Grid.ofRows
private theorem box5674_13_gram151_run0_eq : (box5674_13_gram141_right.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321213095b65396b2963296b2939263b932)) = box5674_13_gram151_run0 := by decide +kernel

private def box5674_13_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram151_run0.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321))).map Grid.toRows)
private def box5674_13_gram151_run8 : Option (Grid 12) := box5674_13_gram151_run8Rows.map Grid.ofRows
private theorem box5674_13_gram151_run8_eq : (box5674_13_gram151_run0.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321)) = box5674_13_gram151_run8 := by decide +kernel

private def box5674_13_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram151_run8.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2))).map Grid.toRows)
private def box5674_13_gram151_run16 : Option (Grid 12) := box5674_13_gram151_run16Rows.map Grid.ofRows
private theorem box5674_13_gram151_run16_eq : (box5674_13_gram151_run8.bind (run row5674Orientation.signs 8 0xb5212130512032105097b295b19495b351b375939263906353b2)) = box5674_13_gram151_run16 := by decide +kernel

private def box5674_13_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram151_run16.bind (run row5674Orientation.signs 5 0xb5212130512032105097))).map Grid.toRows)
private def box5674_13_gram151_run24 : Option (Grid 12) := box5674_13_gram151_run24Rows.map Grid.ofRows
private theorem box5674_13_gram151_run24_eq : (box5674_13_gram151_run16.bind (run row5674Orientation.signs 5 0xb5212130512032105097)) = box5674_13_gram151_run24 := by decide +kernel

private theorem box5674_13_gram151_run : box5674_13_gram141_right.bind (run row5674Orientation.signs 29 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321213095b65396b2963296b2939263b932) = box5674_13_gram151_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321213095b65396b2963296b2939263b932 box5674_13_gram151_run0_eq (run_from_eq row5674Orientation.signs 8 13 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321 box5674_13_gram151_run8_eq (run_from_eq row5674Orientation.signs 8 5 0xb5212130512032105097b295b19495b351b375939263906353b2 box5674_13_gram151_run16_eq (box5674_13_gram151_run24_eq)))

def box5674_13_gram151 : Tree 12 := .close 29 0xb5212130512032105097b295b19495b351b375939263906353b2b362b162b952b9329132613260329321213095b65396b2963296b2939263b932
private theorem box5674_13_gram151_checked : box5674_13_gram151.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram151_run (by decide +kernel)

def box5674_13_gram141 : Tree 12 := .split 0 0x0 3 9 (-98232667013803) box5674_13_gram142 box5674_13_gram151
private theorem box5674_13_gram141_checked : box5674_13_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram141_run box5674_13_gram141_left_eq box5674_13_gram141_right_eq box5674_13_gram142_checked box5674_13_gram151_checked

def box5674_13_gram135 : Tree 12 := .split 0 0x0 1 9 (70131484118791) box5674_13_gram136 box5674_13_gram141
private theorem box5674_13_gram135_checked : box5674_13_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram135_run box5674_13_gram135_left_eq box5674_13_gram135_right_eq box5674_13_gram136_checked box5674_13_gram141_checked

def box5674_13_gram111 : Tree 12 := .split 17 0x3210603221305320321021303210213032109362506260322130321021303296b293 7 9 (-73001715535640) box5674_13_gram112 box5674_13_gram135
theorem box5674_13_gram111_checked : box5674_13_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram111_run box5674_13_gram111_left_eq box5674_13_gram111_right_eq box5674_13_gram112_checked box5674_13_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
