module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_15_gram148_run : box18909_15_gram122_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram122_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram122_right

private def box18909_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram122_right 0 0 1 9 (58270804257926) false).map Grid.toRows)
private def box18909_15_gram148_left : Option (Grid 12) := box18909_15_gram148_leftRows.map Grid.ofRows
private theorem box18909_15_gram148_left_eq : splitChild? row18909Orientation.signs box18909_15_gram122_right 0 0 1 9 (58270804257926) false = box18909_15_gram148_left := by decide +kernel

private def box18909_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram122_right 0 0 1 9 (58270804257926) true).map Grid.toRows)
private def box18909_15_gram148_right : Option (Grid 12) := box18909_15_gram148_rightRows.map Grid.ofRows
private theorem box18909_15_gram148_right_eq : splitChild? row18909Orientation.signs box18909_15_gram122_right 0 0 1 9 (58270804257926) true = box18909_15_gram148_right := by decide +kernel

private def box18909_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram148_left.bind (run row18909Orientation.signs 20 0x61937653639292519231639043802130321021536092925190519231213032106194215374915391))).map Grid.toRows)
private def box18909_15_gram149_run0 : Option (Grid 12) := box18909_15_gram149_run0Rows.map Grid.ofRows
private theorem box18909_15_gram149_run0_eq : (box18909_15_gram148_left.bind (run row18909Orientation.signs 20 0x61937653639292519231639043802130321021536092925190519231213032106194215374915391)) = box18909_15_gram149_run0 := by decide +kernel

private theorem box18909_15_gram149_run : box18909_15_gram148_left.bind (run row18909Orientation.signs 20 0x61937653639292519231639043802130321021536092925190519231213032106194215374915391) = box18909_15_gram149_run0 :=
  box18909_15_gram149_run0_eq

private def box18909_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram149_run0 0 0 3 9 (-48003791912256) false).map Grid.toRows)
private def box18909_15_gram149_left : Option (Grid 12) := box18909_15_gram149_leftRows.map Grid.ofRows
private theorem box18909_15_gram149_left_eq : splitChild? row18909Orientation.signs box18909_15_gram149_run0 0 0 3 9 (-48003791912256) false = box18909_15_gram149_left := by decide +kernel

private def box18909_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram149_run0 0 0 3 9 (-48003791912256) true).map Grid.toRows)
private def box18909_15_gram149_right : Option (Grid 12) := box18909_15_gram149_rightRows.map Grid.ofRows
private theorem box18909_15_gram149_right_eq : splitChild? row18909Orientation.signs box18909_15_gram149_run0 0 0 3 9 (-48003791912256) true = box18909_15_gram149_right := by decide +kernel

private def box18909_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram149_left.bind (run row18909Orientation.signs 6 0x729321939253729121303210))).map Grid.toRows)
private def box18909_15_gram150_run0 : Option (Grid 12) := box18909_15_gram150_run0Rows.map Grid.ofRows
private theorem box18909_15_gram150_run0_eq : (box18909_15_gram149_left.bind (run row18909Orientation.signs 6 0x729321939253729121303210)) = box18909_15_gram150_run0 := by decide +kernel

private theorem box18909_15_gram150_run : box18909_15_gram149_left.bind (run row18909Orientation.signs 6 0x729321939253729121303210) = box18909_15_gram150_run0 :=
  box18909_15_gram150_run0_eq

private def box18909_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram150_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram150_left : Option (Grid 12) := box18909_15_gram150_leftRows.map Grid.ofRows
private theorem box18909_15_gram150_left_eq : splitChild? row18909Orientation.signs box18909_15_gram150_run0 0 0 5 9 (56195342058047) false = box18909_15_gram150_left := by decide +kernel

private def box18909_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram150_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram150_right : Option (Grid 12) := box18909_15_gram150_rightRows.map Grid.ofRows
private theorem box18909_15_gram150_right_eq : splitChild? row18909Orientation.signs box18909_15_gram150_run0 0 0 5 9 (56195342058047) true = box18909_15_gram150_right := by decide +kernel

private def box18909_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram150_left.bind (run row18909Orientation.signs 19 0x6172769142519231213032104296649372932153213032102130321021536172769154915391))).map Grid.toRows)
private def box18909_15_gram151_run0 : Option (Grid 12) := box18909_15_gram151_run0Rows.map Grid.ofRows
private theorem box18909_15_gram151_run0_eq : (box18909_15_gram150_left.bind (run row18909Orientation.signs 19 0x6172769142519231213032104296649372932153213032102130321021536172769154915391)) = box18909_15_gram151_run0 := by decide +kernel

private theorem box18909_15_gram151_run : box18909_15_gram150_left.bind (run row18909Orientation.signs 19 0x6172769142519231213032104296649372932153213032102130321021536172769154915391) = box18909_15_gram151_run0 :=
  box18909_15_gram151_run0_eq

private def box18909_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram151_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram151_left : Option (Grid 12) := box18909_15_gram151_leftRows.map Grid.ofRows
private theorem box18909_15_gram151_left_eq : splitChild? row18909Orientation.signs box18909_15_gram151_run0 0 0 1 9 (44073588105764) false = box18909_15_gram151_left := by decide +kernel

private def box18909_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram151_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram151_right : Option (Grid 12) := box18909_15_gram151_rightRows.map Grid.ofRows
private theorem box18909_15_gram151_right_eq : splitChild? row18909Orientation.signs box18909_15_gram151_run0 0 0 1 9 (44073588105764) true = box18909_15_gram151_right := by decide +kernel

private def box18909_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram151_left.bind (run row18909Orientation.signs 11 0x95323291925192319321532121303210219592519231))).map Grid.toRows)
private def box18909_15_gram152_run0 : Option (Grid 12) := box18909_15_gram152_run0Rows.map Grid.ofRows
private theorem box18909_15_gram152_run0_eq : (box18909_15_gram151_left.bind (run row18909Orientation.signs 11 0x95323291925192319321532121303210219592519231)) = box18909_15_gram152_run0 := by decide +kernel

private theorem box18909_15_gram152_run : box18909_15_gram151_left.bind (run row18909Orientation.signs 11 0x95323291925192319321532121303210219592519231) = box18909_15_gram152_run0 :=
  box18909_15_gram152_run0_eq

def box18909_15_gram152 : Tree 12 := .close 11 0x95323291925192319321532121303210219592519231
private theorem box18909_15_gram152_checked : box18909_15_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram152_run (by decide +kernel)

private def box18909_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram151_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251))).map Grid.toRows)
private def box18909_15_gram153_run0 : Option (Grid 12) := box18909_15_gram153_run0Rows.map Grid.ofRows
private theorem box18909_15_gram153_run0_eq : (box18909_15_gram151_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251)) = box18909_15_gram153_run0 := by decide +kernel

private theorem box18909_15_gram153_run : box18909_15_gram151_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251) = box18909_15_gram153_run0 :=
  box18909_15_gram153_run0_eq

def box18909_15_gram153 : Tree 12 := .close 7 0x2196619464726172769174919251
private theorem box18909_15_gram153_checked : box18909_15_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram153_run (by decide +kernel)

def box18909_15_gram151 : Tree 12 := .split 19 0x6172769142519231213032104296649372932153213032102130321021536172769154915391 1 9 (44073588105764) box18909_15_gram152 box18909_15_gram153
private theorem box18909_15_gram151_checked : box18909_15_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram151_run box18909_15_gram151_left_eq box18909_15_gram151_right_eq box18909_15_gram152_checked box18909_15_gram153_checked

private def box18909_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram150_right.bind (run row18909Orientation.signs 24 0x312021966194619264729132769172919251923142312130321042966195649321936392619261727691659192513210))).map Grid.toRows)
private def box18909_15_gram154_run0 : Option (Grid 12) := box18909_15_gram154_run0Rows.map Grid.ofRows
private theorem box18909_15_gram154_run0_eq : (box18909_15_gram150_right.bind (run row18909Orientation.signs 24 0x312021966194619264729132769172919251923142312130321042966195649321936392619261727691659192513210)) = box18909_15_gram154_run0 := by decide +kernel

private theorem box18909_15_gram154_run : box18909_15_gram150_right.bind (run row18909Orientation.signs 24 0x312021966194619264729132769172919251923142312130321042966195649321936392619261727691659192513210) = box18909_15_gram154_run0 :=
  box18909_15_gram154_run0_eq

def box18909_15_gram154 : Tree 12 := .close 24 0x312021966194619264729132769172919251923142312130321042966195649321936392619261727691659192513210
private theorem box18909_15_gram154_checked : box18909_15_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram154_run (by decide +kernel)

def box18909_15_gram150 : Tree 12 := .split 6 0x729321939253729121303210 5 9 (56195342058047) box18909_15_gram151 box18909_15_gram154
private theorem box18909_15_gram150_checked : box18909_15_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram150_run box18909_15_gram150_left_eq box18909_15_gram150_right_eq box18909_15_gram151_checked box18909_15_gram154_checked

private def box18909_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram149_right.bind (run row18909Orientation.signs 14 0x21966194925361929132539192519231213032106493219392536392))).map Grid.toRows)
private def box18909_15_gram155_run0 : Option (Grid 12) := box18909_15_gram155_run0Rows.map Grid.ofRows
private theorem box18909_15_gram155_run0_eq : (box18909_15_gram149_right.bind (run row18909Orientation.signs 14 0x21966194925361929132539192519231213032106493219392536392)) = box18909_15_gram155_run0 := by decide +kernel

private theorem box18909_15_gram155_run : box18909_15_gram149_right.bind (run row18909Orientation.signs 14 0x21966194925361929132539192519231213032106493219392536392) = box18909_15_gram155_run0 :=
  box18909_15_gram155_run0_eq

def box18909_15_gram155 : Tree 12 := .close 14 0x21966194925361929132539192519231213032106493219392536392
private theorem box18909_15_gram155_checked : box18909_15_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram155_run (by decide +kernel)

def box18909_15_gram149 : Tree 12 := .split 20 0x61937653639292519231639043802130321021536092925190519231213032106194215374915391 3 9 (-48003791912256) box18909_15_gram150 box18909_15_gram155
private theorem box18909_15_gram149_checked : box18909_15_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram149_run box18909_15_gram149_left_eq box18909_15_gram149_right_eq box18909_15_gram150_checked box18909_15_gram155_checked

private def box18909_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram148_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_15_gram156_run0 : Option (Grid 12) := box18909_15_gram156_run0Rows.map Grid.ofRows
private theorem box18909_15_gram156_run0_eq : (box18909_15_gram148_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_15_gram156_run0 := by decide +kernel

private theorem box18909_15_gram156_run : box18909_15_gram148_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_15_gram156_run0 :=
  box18909_15_gram156_run0_eq

private def box18909_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram156_run0 0 0 3 9 (-48003791912256) false).map Grid.toRows)
private def box18909_15_gram156_left : Option (Grid 12) := box18909_15_gram156_leftRows.map Grid.ofRows
private theorem box18909_15_gram156_left_eq : splitChild? row18909Orientation.signs box18909_15_gram156_run0 0 0 3 9 (-48003791912256) false = box18909_15_gram156_left := by decide +kernel

private def box18909_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram156_run0 0 0 3 9 (-48003791912256) true).map Grid.toRows)
private def box18909_15_gram156_right : Option (Grid 12) := box18909_15_gram156_rightRows.map Grid.ofRows
private theorem box18909_15_gram156_right_eq : splitChild? row18909Orientation.signs box18909_15_gram156_run0 0 0 3 9 (-48003791912256) true = box18909_15_gram156_right := by decide +kernel

private theorem box18909_15_gram157_run : box18909_15_gram156_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram156_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram156_left

private def box18909_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram156_left 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram157_left : Option (Grid 12) := box18909_15_gram157_leftRows.map Grid.ofRows
private theorem box18909_15_gram157_left_eq : splitChild? row18909Orientation.signs box18909_15_gram156_left 0 0 5 9 (56195342058047) false = box18909_15_gram157_left := by decide +kernel

private def box18909_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram156_left 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram157_right : Option (Grid 12) := box18909_15_gram157_rightRows.map Grid.ofRows
private theorem box18909_15_gram157_right_eq : splitChild? row18909Orientation.signs box18909_15_gram156_left 0 0 5 9 (56195342058047) true = box18909_15_gram157_right := by decide +kernel

private def box18909_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram157_left.bind (run row18909Orientation.signs 15 0x619465936493215363926390213092536092439132104395925321535391))).map Grid.toRows)
private def box18909_15_gram158_run0 : Option (Grid 12) := box18909_15_gram158_run0Rows.map Grid.ofRows
private theorem box18909_15_gram158_run0_eq : (box18909_15_gram157_left.bind (run row18909Orientation.signs 15 0x619465936493215363926390213092536092439132104395925321535391)) = box18909_15_gram158_run0 := by decide +kernel

private theorem box18909_15_gram158_run : box18909_15_gram157_left.bind (run row18909Orientation.signs 15 0x619465936493215363926390213092536092439132104395925321535391) = box18909_15_gram158_run0 :=
  box18909_15_gram158_run0_eq

private def box18909_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram158_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram158_left : Option (Grid 12) := box18909_15_gram158_leftRows.map Grid.ofRows
private theorem box18909_15_gram158_left_eq : splitChild? row18909Orientation.signs box18909_15_gram158_run0 0 0 1 9 (72468020410088) false = box18909_15_gram158_left := by decide +kernel

private def box18909_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram158_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram158_right : Option (Grid 12) := box18909_15_gram158_rightRows.map Grid.ofRows
private theorem box18909_15_gram158_right_eq : splitChild? row18909Orientation.signs box18909_15_gram158_run0 0 0 1 9 (72468020410088) true = box18909_15_gram158_right := by decide +kernel

private def box18909_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram158_left.bind (run row18909Orientation.signs 22 0x2196619565946194645392536152653263912130321063956194649321536392653254916391539143913210))).map Grid.toRows)
private def box18909_15_gram159_run0 : Option (Grid 12) := box18909_15_gram159_run0Rows.map Grid.ofRows
private theorem box18909_15_gram159_run0_eq : (box18909_15_gram158_left.bind (run row18909Orientation.signs 22 0x2196619565946194645392536152653263912130321063956194649321536392653254916391539143913210)) = box18909_15_gram159_run0 := by decide +kernel

private theorem box18909_15_gram159_run : box18909_15_gram158_left.bind (run row18909Orientation.signs 22 0x2196619565946194645392536152653263912130321063956194649321536392653254916391539143913210) = box18909_15_gram159_run0 :=
  box18909_15_gram159_run0_eq

def box18909_15_gram159 : Tree 12 := .close 22 0x2196619565946194645392536152653263912130321063956194649321536392653254916391539143913210
private theorem box18909_15_gram159_checked : box18909_15_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram158_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram159_run (by decide +kernel)

private def box18909_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram158_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391))).map Grid.toRows)
private def box18909_15_gram160_run0 : Option (Grid 12) := box18909_15_gram160_run0Rows.map Grid.ofRows
private theorem box18909_15_gram160_run0_eq : (box18909_15_gram158_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391)) = box18909_15_gram160_run0 := by decide +kernel

private theorem box18909_15_gram160_run : box18909_15_gram158_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391) = box18909_15_gram160_run0 :=
  box18909_15_gram160_run0_eq

def box18909_15_gram160 : Tree 12 := .close 11 0x31202196619565946194645361526532549163915391
private theorem box18909_15_gram160_checked : box18909_15_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram160_run (by decide +kernel)

def box18909_15_gram158 : Tree 12 := .split 15 0x619465936493215363926390213092536092439132104395925321535391 1 9 (72468020410088) box18909_15_gram159 box18909_15_gram160
private theorem box18909_15_gram158_checked : box18909_15_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram158_run box18909_15_gram158_left_eq box18909_15_gram158_right_eq box18909_15_gram159_checked box18909_15_gram160_checked

private def box18909_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram157_right.bind (run row18909Orientation.signs 2 0x43959253))).map Grid.toRows)
private def box18909_15_gram161_run0 : Option (Grid 12) := box18909_15_gram161_run0Rows.map Grid.ofRows
private theorem box18909_15_gram161_run0_eq : (box18909_15_gram157_right.bind (run row18909Orientation.signs 2 0x43959253)) = box18909_15_gram161_run0 := by decide +kernel

private theorem box18909_15_gram161_run : box18909_15_gram157_right.bind (run row18909Orientation.signs 2 0x43959253) = box18909_15_gram161_run0 :=
  box18909_15_gram161_run0_eq

private def box18909_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram161_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram161_left : Option (Grid 12) := box18909_15_gram161_leftRows.map Grid.ofRows
private theorem box18909_15_gram161_left_eq : splitChild? row18909Orientation.signs box18909_15_gram161_run0 0 0 1 9 (72468020410088) false = box18909_15_gram161_left := by decide +kernel

private def box18909_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram161_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram161_right : Option (Grid 12) := box18909_15_gram161_rightRows.map Grid.ofRows
private theorem box18909_15_gram161_right_eq : splitChild? row18909Orientation.signs box18909_15_gram161_run0 0 0 1 9 (72468020410088) true = box18909_15_gram161_right := by decide +kernel

private def box18909_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram161_left.bind (run row18909Orientation.signs 27 0x635263426432639193414231432121303210429621966594619464936193925363929251639021303210925321535491539143919051))).map Grid.toRows)
private def box18909_15_gram162_run0 : Option (Grid 12) := box18909_15_gram162_run0Rows.map Grid.ofRows
private theorem box18909_15_gram162_run0_eq : (box18909_15_gram161_left.bind (run row18909Orientation.signs 27 0x635263426432639193414231432121303210429621966594619464936193925363929251639021303210925321535491539143919051)) = box18909_15_gram162_run0 := by decide +kernel

private theorem box18909_15_gram162_run : box18909_15_gram161_left.bind (run row18909Orientation.signs 27 0x635263426432639193414231432121303210429621966594619464936193925363929251639021303210925321535491539143919051) = box18909_15_gram162_run0 :=
  box18909_15_gram162_run0_eq

def box18909_15_gram162 : Tree 12 := .close 27 0x635263426432639193414231432121303210429621966594619464936193925363929251639021303210925321535491539143919051
private theorem box18909_15_gram162_checked : box18909_15_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram161_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram162_run (by decide +kernel)

private def box18909_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram161_right.bind (run row18909Orientation.signs 24 0x219661956194926392536532643263914231213032104296219661946493619363926390329092536092539143919051))).map Grid.toRows)
private def box18909_15_gram163_run0 : Option (Grid 12) := box18909_15_gram163_run0Rows.map Grid.ofRows
private theorem box18909_15_gram163_run0_eq : (box18909_15_gram161_right.bind (run row18909Orientation.signs 24 0x219661956194926392536532643263914231213032104296219661946493619363926390329092536092539143919051)) = box18909_15_gram163_run0 := by decide +kernel

private theorem box18909_15_gram163_run : box18909_15_gram161_right.bind (run row18909Orientation.signs 24 0x219661956194926392536532643263914231213032104296219661946493619363926390329092536092539143919051) = box18909_15_gram163_run0 :=
  box18909_15_gram163_run0_eq

def box18909_15_gram163 : Tree 12 := .close 24 0x219661956194926392536532643263914231213032104296219661946493619363926390329092536092539143919051
private theorem box18909_15_gram163_checked : box18909_15_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram161_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram163_run (by decide +kernel)

def box18909_15_gram161 : Tree 12 := .split 2 0x43959253 1 9 (72468020410088) box18909_15_gram162 box18909_15_gram163
private theorem box18909_15_gram161_checked : box18909_15_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram161_run box18909_15_gram161_left_eq box18909_15_gram161_right_eq box18909_15_gram162_checked box18909_15_gram163_checked

def box18909_15_gram157 : Tree 12 := .split 0 0x0 5 9 (56195342058047) box18909_15_gram158 box18909_15_gram161
private theorem box18909_15_gram157_checked : box18909_15_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram157_run box18909_15_gram157_left_eq box18909_15_gram157_right_eq box18909_15_gram158_checked box18909_15_gram161_checked

private def box18909_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram156_right.bind (run row18909Orientation.signs 3 0x439143959031))).map Grid.toRows)
private def box18909_15_gram164_run0 : Option (Grid 12) := box18909_15_gram164_run0Rows.map Grid.ofRows
private theorem box18909_15_gram164_run0_eq : (box18909_15_gram156_right.bind (run row18909Orientation.signs 3 0x439143959031)) = box18909_15_gram164_run0 := by decide +kernel

private theorem box18909_15_gram164_run : box18909_15_gram156_right.bind (run row18909Orientation.signs 3 0x439143959031) = box18909_15_gram164_run0 :=
  box18909_15_gram164_run0_eq

private def box18909_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram164_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram164_left : Option (Grid 12) := box18909_15_gram164_leftRows.map Grid.ofRows
private theorem box18909_15_gram164_left_eq : splitChild? row18909Orientation.signs box18909_15_gram164_run0 0 0 5 9 (56195342058047) false = box18909_15_gram164_left := by decide +kernel

private def box18909_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram164_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram164_right : Option (Grid 12) := box18909_15_gram164_rightRows.map Grid.ofRows
private theorem box18909_15_gram164_right_eq : splitChild? row18909Orientation.signs box18909_15_gram164_run0 0 0 5 9 (56195342058047) true = box18909_15_gram164_right := by decide +kernel

private def box18909_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram164_left.bind (run row18909Orientation.signs 23 0x61946593649392532153639221303210925321532130321021536390213032102153609221303210925321535391))).map Grid.toRows)
private def box18909_15_gram165_run0 : Option (Grid 12) := box18909_15_gram165_run0Rows.map Grid.ofRows
private theorem box18909_15_gram165_run0_eq : (box18909_15_gram164_left.bind (run row18909Orientation.signs 23 0x61946593649392532153639221303210925321532130321021536390213032102153609221303210925321535391)) = box18909_15_gram165_run0 := by decide +kernel

private theorem box18909_15_gram165_run : box18909_15_gram164_left.bind (run row18909Orientation.signs 23 0x61946593649392532153639221303210925321532130321021536390213032102153609221303210925321535391) = box18909_15_gram165_run0 :=
  box18909_15_gram165_run0_eq

private def box18909_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram165_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram165_left : Option (Grid 12) := box18909_15_gram165_leftRows.map Grid.ofRows
private theorem box18909_15_gram165_left_eq : splitChild? row18909Orientation.signs box18909_15_gram165_run0 0 0 1 9 (72468020410088) false = box18909_15_gram165_left := by decide +kernel

private def box18909_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram165_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram165_right : Option (Grid 12) := box18909_15_gram165_rightRows.map Grid.ofRows
private theorem box18909_15_gram165_right_eq : splitChild? row18909Orientation.signs box18909_15_gram165_run0 0 0 1 9 (72468020410088) true = box18909_15_gram165_right := by decide +kernel

private def box18909_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram165_left.bind (run row18909Orientation.signs 17 0x91656194645391626152653263912130321065946194649392532153549153914391))).map Grid.toRows)
private def box18909_15_gram166_run0 : Option (Grid 12) := box18909_15_gram166_run0Rows.map Grid.ofRows
private theorem box18909_15_gram166_run0_eq : (box18909_15_gram165_left.bind (run row18909Orientation.signs 17 0x91656194645391626152653263912130321065946194649392532153549153914391)) = box18909_15_gram166_run0 := by decide +kernel

private theorem box18909_15_gram166_run : box18909_15_gram165_left.bind (run row18909Orientation.signs 17 0x91656194645391626152653263912130321065946194649392532153549153914391) = box18909_15_gram166_run0 :=
  box18909_15_gram166_run0_eq

def box18909_15_gram166 : Tree 12 := .close 17 0x91656194645391626152653263912130321065946194649392532153549153914391
private theorem box18909_15_gram166_checked : box18909_15_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram166_run (by decide +kernel)

private def box18909_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram165_right.bind (run row18909Orientation.signs 26 0x10636352615260525042653263914231503140312130321042962196659461946193645392536392653254916391539143913210))).map Grid.toRows)
private def box18909_15_gram167_run0 : Option (Grid 12) := box18909_15_gram167_run0Rows.map Grid.ofRows
private theorem box18909_15_gram167_run0_eq : (box18909_15_gram165_right.bind (run row18909Orientation.signs 26 0x10636352615260525042653263914231503140312130321042962196659461946193645392536392653254916391539143913210)) = box18909_15_gram167_run0 := by decide +kernel

private theorem box18909_15_gram167_run : box18909_15_gram165_right.bind (run row18909Orientation.signs 26 0x10636352615260525042653263914231503140312130321042962196659461946193645392536392653254916391539143913210) = box18909_15_gram167_run0 :=
  box18909_15_gram167_run0_eq

def box18909_15_gram167 : Tree 12 := .close 26 0x10636352615260525042653263914231503140312130321042962196659461946193645392536392653254916391539143913210
private theorem box18909_15_gram167_checked : box18909_15_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram167_run (by decide +kernel)

def box18909_15_gram165 : Tree 12 := .split 23 0x61946593649392532153639221303210925321532130321021536390213032102153609221303210925321535391 1 9 (72468020410088) box18909_15_gram166 box18909_15_gram167
private theorem box18909_15_gram165_checked : box18909_15_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram165_run box18909_15_gram165_left_eq box18909_15_gram165_right_eq box18909_15_gram166_checked box18909_15_gram167_checked

private def box18909_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram164_right.bind (run row18909Orientation.signs 32 0x432121303210429621966195615265326432639143212130321042962196619464936193925363924231213032104296659364939253215363926390213032109253215360525391905150212130))).map Grid.toRows)
private def box18909_15_gram168_run0 : Option (Grid 12) := box18909_15_gram168_run0Rows.map Grid.ofRows
private theorem box18909_15_gram168_run0_eq : (box18909_15_gram164_right.bind (run row18909Orientation.signs 32 0x432121303210429621966195615265326432639143212130321042962196619464936193925363924231213032104296659364939253215363926390213032109253215360525391905150212130)) = box18909_15_gram168_run0 := by decide +kernel

private def box18909_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram168_run0.bind (run row18909Orientation.signs 7 0x4321213032104296219661956152))).map Grid.toRows)
private def box18909_15_gram168_run32 : Option (Grid 12) := box18909_15_gram168_run32Rows.map Grid.ofRows
private theorem box18909_15_gram168_run32_eq : (box18909_15_gram168_run0.bind (run row18909Orientation.signs 7 0x4321213032104296219661956152)) = box18909_15_gram168_run32 := by decide +kernel

private theorem box18909_15_gram168_run : box18909_15_gram164_right.bind (run row18909Orientation.signs 39 0x432121303210429621966195615265326432639143212130321042962196619464936193925363924231213032104296659364939253215363926390213032109253215360525391905150212130) = box18909_15_gram168_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x432121303210429621966195615265326432639143212130321042962196619464936193925363924231213032104296659364939253215363926390213032109253215360525391905150212130 box18909_15_gram168_run0_eq (box18909_15_gram168_run32_eq)

def box18909_15_gram168 : Tree 12 := .close 39 0x432121303210429621966195615265326432639143212130321042962196619464936193925363924231213032104296659364939253215363926390213032109253215360525391905150212130
private theorem box18909_15_gram168_checked : box18909_15_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram168_run (by decide +kernel)

def box18909_15_gram164 : Tree 12 := .split 3 0x439143959031 5 9 (56195342058047) box18909_15_gram165 box18909_15_gram168
private theorem box18909_15_gram164_checked : box18909_15_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram156_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram164_run box18909_15_gram164_left_eq box18909_15_gram164_right_eq box18909_15_gram165_checked box18909_15_gram168_checked

def box18909_15_gram156 : Tree 12 := .split 2 0x54919051 3 9 (-48003791912256) box18909_15_gram157 box18909_15_gram164
private theorem box18909_15_gram156_checked : box18909_15_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram156_run box18909_15_gram156_left_eq box18909_15_gram156_right_eq box18909_15_gram157_checked box18909_15_gram164_checked

def box18909_15_gram148 : Tree 12 := .split 0 0x0 1 9 (58270804257926) box18909_15_gram149 box18909_15_gram156
theorem box18909_15_gram148_checked : box18909_15_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram148_run box18909_15_gram148_left_eq box18909_15_gram148_right_eq box18909_15_gram149_checked box18909_15_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
