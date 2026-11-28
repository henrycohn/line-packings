module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram623_left.bind (run row17503Orientation.signs 5 0x9031938191a882a591a4))).map Grid.toRows)
private def box17503_4_gram624_run0 : Option (Grid 11) := box17503_4_gram624_run0Rows.map Grid.ofRows
private theorem box17503_4_gram624_run0_eq : (box17503_4_gram623_left.bind (run row17503Orientation.signs 5 0x9031938191a882a591a4)) = box17503_4_gram624_run0 := by decide +kernel

private theorem box17503_4_gram624_run : box17503_4_gram623_left.bind (run row17503Orientation.signs 5 0x9031938191a882a591a4) = box17503_4_gram624_run0 :=
  box17503_4_gram624_run0_eq

private def box17503_4_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram624_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram624_left : Option (Grid 11) := box17503_4_gram624_leftRows.map Grid.ofRows
private theorem box17503_4_gram624_left_eq : splitChild? row17503Orientation.signs box17503_4_gram624_run0 0 0 1 8 (121934801418028) false = box17503_4_gram624_left := by decide +kernel

private def box17503_4_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram624_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram624_right : Option (Grid 11) := box17503_4_gram624_rightRows.map Grid.ofRows
private theorem box17503_4_gram624_right_eq : splitChild? row17503Orientation.signs box17503_4_gram624_run0 0 0 1 8 (121934801418028) true = box17503_4_gram624_right := by decide +kernel

private def box17503_4_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram624_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_4_gram625_run0 : Option (Grid 11) := box17503_4_gram625_run0Rows.map Grid.ofRows
private theorem box17503_4_gram625_run0_eq : (box17503_4_gram624_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_4_gram625_run0 := by decide +kernel

private theorem box17503_4_gram625_run : box17503_4_gram624_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_4_gram625_run0 :=
  box17503_4_gram625_run0_eq

private def box17503_4_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram625_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram625_left : Option (Grid 11) := box17503_4_gram625_leftRows.map Grid.ofRows
private theorem box17503_4_gram625_left_eq : splitChild? row17503Orientation.signs box17503_4_gram625_run0 0 0 1 10 (157919275764189) false = box17503_4_gram625_left := by decide +kernel

private def box17503_4_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram625_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram625_right : Option (Grid 11) := box17503_4_gram625_rightRows.map Grid.ofRows
private theorem box17503_4_gram625_right_eq : splitChild? row17503Orientation.signs box17503_4_gram625_run0 0 0 1 10 (157919275764189) true = box17503_4_gram625_right := by decide +kernel

private def box17503_4_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram625_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_4_gram626_run0 : Option (Grid 11) := box17503_4_gram626_run0Rows.map Grid.ofRows
private theorem box17503_4_gram626_run0_eq : (box17503_4_gram625_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a1a381)) = box17503_4_gram626_run0 := by decide +kernel

private def box17503_4_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram626_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_4_gram626_run8 : Option (Grid 11) := box17503_4_gram626_run8Rows.map Grid.ofRows
private theorem box17503_4_gram626_run8_eq : (box17503_4_gram626_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_4_gram626_run8 := by decide +kernel

private theorem box17503_4_gram626_run : box17503_4_gram625_left.bind (run row17503Orientation.signs 9 0x504354a1438153a851a891a451a484a1a381) = box17503_4_gram626_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a1438153a851a891a451a484a1a381 box17503_4_gram626_run0_eq (box17503_4_gram626_run8_eq)

private def box17503_4_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram626_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram626_left : Option (Grid 11) := box17503_4_gram626_leftRows.map Grid.ofRows
private theorem box17503_4_gram626_left_eq : splitChild? row17503Orientation.signs box17503_4_gram626_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram626_left := by decide +kernel

private def box17503_4_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram626_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram626_right : Option (Grid 11) := box17503_4_gram626_rightRows.map Grid.ofRows
private theorem box17503_4_gram626_right_eq : splitChild? row17503Orientation.signs box17503_4_gram626_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram626_right := by decide +kernel

private def box17503_4_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram626_left.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a981218053a891a850a882a591a4a981a381a081))).map Grid.toRows)
private def box17503_4_gram627_run0 : Option (Grid 11) := box17503_4_gram627_run0Rows.map Grid.ofRows
private theorem box17503_4_gram627_run0_eq : (box17503_4_gram626_left.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a981218053a891a850a882a591a4a981a381a081)) = box17503_4_gram627_run0 := by decide +kernel

private def box17503_4_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram627_run0.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a9812180))).map Grid.toRows)
private def box17503_4_gram627_run8 : Option (Grid 11) := box17503_4_gram627_run8Rows.map Grid.ofRows
private theorem box17503_4_gram627_run8_eq : (box17503_4_gram627_run0.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a9812180)) = box17503_4_gram627_run8 := by decide +kernel

private def box17503_4_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram627_run8.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a4))).map Grid.toRows)
private def box17503_4_gram627_run16 : Option (Grid 11) := box17503_4_gram627_run16Rows.map Grid.ofRows
private theorem box17503_4_gram627_run16_eq : (box17503_4_gram627_run8.bind (run row17503Orientation.signs 8 0x80929082905292a1908182312130321032a921a9a28591a4)) = box17503_4_gram627_run16 := by decide +kernel

private def box17503_4_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram627_run16.bind (run row17503Orientation.signs 4 0x80929082905292a1))).map Grid.toRows)
private def box17503_4_gram627_run24 : Option (Grid 11) := box17503_4_gram627_run24Rows.map Grid.ofRows
private theorem box17503_4_gram627_run24_eq : (box17503_4_gram627_run16.bind (run row17503Orientation.signs 4 0x80929082905292a1)) = box17503_4_gram627_run24 := by decide +kernel

private theorem box17503_4_gram627_run : box17503_4_gram626_left.bind (run row17503Orientation.signs 28 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a981218053a891a850a882a591a4a981a381a081) = box17503_4_gram627_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a981218053a891a850a882a591a4a981a381a081 box17503_4_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a9812180 box17503_4_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80929082905292a1908182312130321032a921a9a28591a4 box17503_4_gram627_run16_eq (box17503_4_gram627_run24_eq)))

def box17503_4_gram627 : Tree 11 := .close 28 0x80929082905292a1908182312130321032a921a9a28591a49543a98193818231321091a4a981218053a891a850a882a591a4a981a381a081
private theorem box17503_4_gram627_checked : box17503_4_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram626_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram627_run (by decide +kernel)

private def box17503_4_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram626_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_4_gram628_run0 : Option (Grid 11) := box17503_4_gram628_run0Rows.map Grid.ofRows
private theorem box17503_4_gram628_run0_eq : (box17503_4_gram626_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_4_gram628_run0 := by decide +kernel

private theorem box17503_4_gram628_run : box17503_4_gram626_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_4_gram628_run0 :=
  box17503_4_gram628_run0_eq

private def box17503_4_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram628_run0 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram628_left : Option (Grid 11) := box17503_4_gram628_leftRows.map Grid.ofRows
private theorem box17503_4_gram628_left_eq : splitChild? row17503Orientation.signs box17503_4_gram628_run0 0 0 1 8 (109529425110978) false = box17503_4_gram628_left := by decide +kernel

private def box17503_4_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram628_run0 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram628_right : Option (Grid 11) := box17503_4_gram628_rightRows.map Grid.ofRows
private theorem box17503_4_gram628_right_eq : splitChild? row17503Orientation.signs box17503_4_gram628_run0 0 0 1 8 (109529425110978) true = box17503_4_gram628_right := by decide +kernel

private def box17503_4_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram628_left.bind (run row17503Orientation.signs 8 0x321032a92198a285a943938143819281923182a0a250321050a891a484a1a981a3819381a08180312180))).map Grid.toRows)
private def box17503_4_gram629_run0 : Option (Grid 11) := box17503_4_gram629_run0Rows.map Grid.ofRows
private theorem box17503_4_gram629_run0_eq : (box17503_4_gram628_left.bind (run row17503Orientation.signs 8 0x321032a92198a285a943938143819281923182a0a250321050a891a484a1a981a3819381a08180312180)) = box17503_4_gram629_run0 := by decide +kernel

private def box17503_4_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram629_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285a943938143819281923182a0a250321050a8))).map Grid.toRows)
private def box17503_4_gram629_run8 : Option (Grid 11) := box17503_4_gram629_run8Rows.map Grid.ofRows
private theorem box17503_4_gram629_run8_eq : (box17503_4_gram629_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285a943938143819281923182a0a250321050a8)) = box17503_4_gram629_run8 := by decide +kernel

private def box17503_4_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram629_run8.bind (run row17503Orientation.signs 5 0x321032a92198a285a943))).map Grid.toRows)
private def box17503_4_gram629_run16 : Option (Grid 11) := box17503_4_gram629_run16Rows.map Grid.ofRows
private theorem box17503_4_gram629_run16_eq : (box17503_4_gram629_run8.bind (run row17503Orientation.signs 5 0x321032a92198a285a943)) = box17503_4_gram629_run16 := by decide +kernel

private theorem box17503_4_gram629_run : box17503_4_gram628_left.bind (run row17503Orientation.signs 21 0x321032a92198a285a943938143819281923182a0a250321050a891a484a1a981a3819381a08180312180) = box17503_4_gram629_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a92198a285a943938143819281923182a0a250321050a891a484a1a981a3819381a08180312180 box17503_4_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a92198a285a943938143819281923182a0a250321050a8 box17503_4_gram629_run8_eq (box17503_4_gram629_run16_eq))

def box17503_4_gram629 : Tree 11 := .close 21 0x321032a92198a285a943938143819281923182a0a250321050a891a484a1a981a3819381a08180312180
private theorem box17503_4_gram629_checked : box17503_4_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram628_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram629_run (by decide +kernel)

private def box17503_4_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram628_right.bind (run row17503Orientation.signs 8 0x312032a921a9a285a9439381438182a0a25091a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_4_gram630_run0 : Option (Grid 11) := box17503_4_gram630_run0Rows.map Grid.ofRows
private theorem box17503_4_gram630_run0_eq : (box17503_4_gram628_right.bind (run row17503Orientation.signs 8 0x312032a921a9a285a9439381438182a0a25091a850a891a484a1a981a381a0818031)) = box17503_4_gram630_run0 := by decide +kernel

private def box17503_4_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram630_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a285a9439381438182a0a250))).map Grid.toRows)
private def box17503_4_gram630_run8 : Option (Grid 11) := box17503_4_gram630_run8Rows.map Grid.ofRows
private theorem box17503_4_gram630_run8_eq : (box17503_4_gram630_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a285a9439381438182a0a250)) = box17503_4_gram630_run8 := by decide +kernel

private def box17503_4_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram630_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_4_gram630_run16 : Option (Grid 11) := box17503_4_gram630_run16Rows.map Grid.ofRows
private theorem box17503_4_gram630_run16_eq : (box17503_4_gram630_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_4_gram630_run16 := by decide +kernel

private theorem box17503_4_gram630_run : box17503_4_gram628_right.bind (run row17503Orientation.signs 17 0x312032a921a9a285a9439381438182a0a25091a850a891a484a1a981a381a0818031) = box17503_4_gram630_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a921a9a285a9439381438182a0a25091a850a891a484a1a981a381a0818031 box17503_4_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9a285a9439381438182a0a250 box17503_4_gram630_run8_eq (box17503_4_gram630_run16_eq))

def box17503_4_gram630 : Tree 11 := .close 17 0x312032a921a9a285a9439381438182a0a25091a850a891a484a1a981a381a0818031
private theorem box17503_4_gram630_checked : box17503_4_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram628_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram630_run (by decide +kernel)

def box17503_4_gram628 : Tree 11 := .split 3 0xa041408184a1 1 8 (109529425110978) box17503_4_gram629 box17503_4_gram630
private theorem box17503_4_gram628_checked : box17503_4_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram626_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram628_run box17503_4_gram628_left_eq box17503_4_gram628_right_eq box17503_4_gram629_checked box17503_4_gram630_checked

def box17503_4_gram626 : Tree 11 := .split 9 0x504354a1438153a851a891a451a484a1a381 8 10 (-132287420100098) box17503_4_gram627 box17503_4_gram628
private theorem box17503_4_gram626_checked : box17503_4_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram625_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram626_run box17503_4_gram626_left_eq box17503_4_gram626_right_eq box17503_4_gram627_checked box17503_4_gram628_checked

private def box17503_4_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram625_right.bind (run row17503Orientation.signs 8 0x519891a495a3a981938191a4504354a1a9814381a37153a891a891a451a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_4_gram631_run0 : Option (Grid 11) := box17503_4_gram631_run0Rows.map Grid.ofRows
private theorem box17503_4_gram631_run0_eq : (box17503_4_gram625_right.bind (run row17503Orientation.signs 8 0x519891a495a3a981938191a4504354a1a9814381a37153a891a891a451a4718387a184a1a981a381)) = box17503_4_gram631_run0 := by decide +kernel

private def box17503_4_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram631_run0.bind (run row17503Orientation.signs 8 0x519891a495a3a981938191a4504354a1a9814381a37153a8))).map Grid.toRows)
private def box17503_4_gram631_run8 : Option (Grid 11) := box17503_4_gram631_run8Rows.map Grid.ofRows
private theorem box17503_4_gram631_run8_eq : (box17503_4_gram631_run0.bind (run row17503Orientation.signs 8 0x519891a495a3a981938191a4504354a1a9814381a37153a8)) = box17503_4_gram631_run8 := by decide +kernel

private def box17503_4_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram631_run8.bind (run row17503Orientation.signs 4 0x519891a495a3a981))).map Grid.toRows)
private def box17503_4_gram631_run16 : Option (Grid 11) := box17503_4_gram631_run16Rows.map Grid.ofRows
private theorem box17503_4_gram631_run16_eq : (box17503_4_gram631_run8.bind (run row17503Orientation.signs 4 0x519891a495a3a981)) = box17503_4_gram631_run16 := by decide +kernel

private theorem box17503_4_gram631_run : box17503_4_gram625_right.bind (run row17503Orientation.signs 20 0x519891a495a3a981938191a4504354a1a9814381a37153a891a891a451a4718387a184a1a981a381) = box17503_4_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x519891a495a3a981938191a4504354a1a9814381a37153a891a891a451a4718387a184a1a981a381 box17503_4_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x519891a495a3a981938191a4504354a1a9814381a37153a8 box17503_4_gram631_run8_eq (box17503_4_gram631_run16_eq))

private def box17503_4_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram631_run16 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram631_left : Option (Grid 11) := box17503_4_gram631_leftRows.map Grid.ofRows
private theorem box17503_4_gram631_left_eq : splitChild? row17503Orientation.signs box17503_4_gram631_run16 0 0 8 10 (-132287420100098) false = box17503_4_gram631_left := by decide +kernel

private def box17503_4_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram631_run16 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram631_right : Option (Grid 11) := box17503_4_gram631_rightRows.map Grid.ofRows
private theorem box17503_4_gram631_right_eq : splitChild? row17503Orientation.signs box17503_4_gram631_run16 0 0 8 10 (-132287420100098) true = box17503_4_gram631_right := by decide +kernel

private def box17503_4_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram631_left.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a8519882a591a495a3718387a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram632_run0 : Option (Grid 11) := box17503_4_gram632_run0Rows.map Grid.ofRows
private theorem box17503_4_gram632_run0_eq : (box17503_4_gram631_left.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a8519882a591a495a3718387a1a981a381a081)) = box17503_4_gram632_run0 := by decide +kernel

private def box17503_4_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram632_run0.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a85198))).map Grid.toRows)
private def box17503_4_gram632_run8 : Option (Grid 11) := box17503_4_gram632_run8Rows.map Grid.ofRows
private theorem box17503_4_gram632_run8_eq : (box17503_4_gram632_run0.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a85198)) = box17503_4_gram632_run8 := by decide +kernel

private def box17503_4_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram632_run8.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251))).map Grid.toRows)
private def box17503_4_gram632_run16 : Option (Grid 11) := box17503_4_gram632_run16Rows.map Grid.ofRows
private theorem box17503_4_gram632_run16_eq : (box17503_4_gram632_run8.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251)) = box17503_4_gram632_run16 := by decide +kernel

private def box17503_4_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram632_run16.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194))).map Grid.toRows)
private def box17503_4_gram632_run24 : Option (Grid 11) := box17503_4_gram632_run24Rows.map Grid.ofRows
private theorem box17503_4_gram632_run24_eq : (box17503_4_gram632_run16.bind (run row17503Orientation.signs 8 0x8132829192717261918021306120321032a921a991a46194)) = box17503_4_gram632_run24 := by decide +kernel

private def box17503_4_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram632_run24.bind (run row17503Orientation.signs 4 0x8132829192717261))).map Grid.toRows)
private def box17503_4_gram632_run32 : Option (Grid 11) := box17503_4_gram632_run32Rows.map Grid.ofRows
private theorem box17503_4_gram632_run32_eq : (box17503_4_gram632_run24.bind (run row17503Orientation.signs 4 0x8132829192717261)) = box17503_4_gram632_run32 := by decide +kernel

private theorem box17503_4_gram632_run : box17503_4_gram631_left.bind (run row17503Orientation.signs 36 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a8519882a591a495a3718387a1a981a381a081) = box17503_4_gram632_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a8519882a591a495a3718387a1a981a381a081 box17503_4_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a85198 box17503_4_gram632_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251 box17503_4_gram632_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8132829192717261918021306120321032a921a991a46194 box17503_4_gram632_run24_eq (box17503_4_gram632_run32_eq))))

def box17503_4_gram632 : Tree 11 := .close 36 0x8132829192717261918021306120321032a921a991a46194a2539052605292a197819381a371a251a941218064a953a891a851a850a8519882a591a495a3718387a1a981a381a081
private theorem box17503_4_gram632_checked : box17503_4_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram632_run (by decide +kernel)

private def box17503_4_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram631_right.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a15198954354a15198954354a1938153a891a851a8))).map Grid.toRows)
private def box17503_4_gram633_run0 : Option (Grid 11) := box17503_4_gram633_run0Rows.map Grid.ofRows
private theorem box17503_4_gram633_run0_eq : (box17503_4_gram631_right.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a15198954354a15198954354a1938153a891a851a8)) = box17503_4_gram633_run0 := by decide +kernel

private def box17503_4_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run0.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a151989543))).map Grid.toRows)
private def box17503_4_gram633_run8 : Option (Grid 11) := box17503_4_gram633_run8Rows.map Grid.ofRows
private theorem box17503_4_gram633_run8_eq : (box17503_4_gram633_run0.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a151989543)) = box17503_4_gram633_run8 := by decide +kernel

private def box17503_4_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run8.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198))).map Grid.toRows)
private def box17503_4_gram633_run16 : Option (Grid 11) := box17503_4_gram633_run16Rows.map Grid.ofRows
private theorem box17503_4_gram633_run16_eq : (box17503_4_gram633_run8.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198)) = box17503_4_gram633_run16 := by decide +kernel

private def box17503_4_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run16.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198))).map Grid.toRows)
private def box17503_4_gram633_run24 : Option (Grid 11) := box17503_4_gram633_run24Rows.map Grid.ofRows
private theorem box17503_4_gram633_run24_eq : (box17503_4_gram633_run16.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198)) = box17503_4_gram633_run24 := by decide +kernel

private def box17503_4_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run24.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198))).map Grid.toRows)
private def box17503_4_gram633_run32 : Option (Grid 11) := box17503_4_gram633_run32Rows.map Grid.ofRows
private theorem box17503_4_gram633_run32_eq : (box17503_4_gram633_run24.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198)) = box17503_4_gram633_run32 := by decide +kernel

private def box17503_4_gram633_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run32.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198))).map Grid.toRows)
private def box17503_4_gram633_run40 : Option (Grid 11) := box17503_4_gram633_run40Rows.map Grid.ofRows
private theorem box17503_4_gram633_run40_eq : (box17503_4_gram633_run32.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198)) = box17503_4_gram633_run40 := by decide +kernel

private def box17503_4_gram633_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run40.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198))).map Grid.toRows)
private def box17503_4_gram633_run48 : Option (Grid 11) := box17503_4_gram633_run48Rows.map Grid.ofRows
private theorem box17503_4_gram633_run48_eq : (box17503_4_gram633_run40.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198)) = box17503_4_gram633_run48 := by decide +kernel

private def box17503_4_gram633_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run48.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a49543))).map Grid.toRows)
private def box17503_4_gram633_run56 : Option (Grid 11) := box17503_4_gram633_run56Rows.map Grid.ofRows
private theorem box17503_4_gram633_run56_eq : (box17503_4_gram633_run48.bind (run row17503Orientation.signs 8 0xa98591a4954354a193815198a98591a49543)) = box17503_4_gram633_run56 := by decide +kernel

private def box17503_4_gram633_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_run56.bind (run row17503Orientation.signs 1 0xa985))).map Grid.toRows)
private def box17503_4_gram633_run64 : Option (Grid 11) := box17503_4_gram633_run64Rows.map Grid.ofRows
private theorem box17503_4_gram633_run64_eq : (box17503_4_gram633_run56.bind (run row17503Orientation.signs 1 0xa985)) = box17503_4_gram633_run64 := by decide +kernel

private theorem box17503_4_gram633_run : box17503_4_gram631_right.bind (run row17503Orientation.signs 65 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a15198954354a15198954354a1938153a891a851a8) = box17503_4_gram633_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a15198954354a15198954354a1938153a891a851a8 box17503_4_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 49 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a151989543 box17503_4_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 41 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198 box17503_4_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 33 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198 box17503_4_gram633_run24_eq (run_from_eq row17503Orientation.signs 8 25 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198 box17503_4_gram633_run32_eq (run_from_eq row17503Orientation.signs 8 17 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198 box17503_4_gram633_run40_eq (run_from_eq row17503Orientation.signs 8 9 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198 box17503_4_gram633_run48_eq (run_from_eq row17503Orientation.signs 8 1 0xa98591a4954354a193815198a98591a49543 box17503_4_gram633_run56_eq (box17503_4_gram633_run64_eq))))))))

private def box17503_4_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram633_run64 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram633_left : Option (Grid 11) := box17503_4_gram633_leftRows.map Grid.ofRows
private theorem box17503_4_gram633_left_eq : splitChild? row17503Orientation.signs box17503_4_gram633_run64 0 0 1 8 (109529425110978) false = box17503_4_gram633_left := by decide +kernel

private def box17503_4_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram633_run64 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram633_right : Option (Grid 11) := box17503_4_gram633_rightRows.map Grid.ofRows
private theorem box17503_4_gram633_right_eq : splitChild? row17503Orientation.signs box17503_4_gram633_run64 0 0 1 8 (109529425110978) true = box17503_4_gram633_right := by decide +kernel

private def box17503_4_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_left.bind (run row17503Orientation.signs 8 0x905292a19081a941218091a882a5a98591a4a25395435043a981a3819381a25180312180))).map Grid.toRows)
private def box17503_4_gram634_run0 : Option (Grid 11) := box17503_4_gram634_run0Rows.map Grid.ofRows
private theorem box17503_4_gram634_run0_eq : (box17503_4_gram633_left.bind (run row17503Orientation.signs 8 0x905292a19081a941218091a882a5a98591a4a25395435043a981a3819381a25180312180)) = box17503_4_gram634_run0 := by decide +kernel

private def box17503_4_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram634_run0.bind (run row17503Orientation.signs 8 0x905292a19081a941218091a882a5a98591a4a253))).map Grid.toRows)
private def box17503_4_gram634_run8 : Option (Grid 11) := box17503_4_gram634_run8Rows.map Grid.ofRows
private theorem box17503_4_gram634_run8_eq : (box17503_4_gram634_run0.bind (run row17503Orientation.signs 8 0x905292a19081a941218091a882a5a98591a4a253)) = box17503_4_gram634_run8 := by decide +kernel

private def box17503_4_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram634_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_4_gram634_run16 : Option (Grid 11) := box17503_4_gram634_run16Rows.map Grid.ofRows
private theorem box17503_4_gram634_run16_eq : (box17503_4_gram634_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_4_gram634_run16 := by decide +kernel

private theorem box17503_4_gram634_run : box17503_4_gram633_left.bind (run row17503Orientation.signs 18 0x905292a19081a941218091a882a5a98591a4a25395435043a981a3819381a25180312180) = box17503_4_gram634_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a19081a941218091a882a5a98591a4a25395435043a981a3819381a25180312180 box17503_4_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a19081a941218091a882a5a98591a4a253 box17503_4_gram634_run8_eq (box17503_4_gram634_run16_eq))

def box17503_4_gram634 : Tree 11 := .close 18 0x905292a19081a941218091a882a5a98591a4a25395435043a981a3819381a25180312180
private theorem box17503_4_gram634_checked : box17503_4_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram633_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram634_run (by decide +kernel)

private def box17503_4_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram633_right.bind (run row17503Orientation.signs 8 0x905292a19081a2512180215091a851a850a8519891a4a981a0818031))).map Grid.toRows)
private def box17503_4_gram635_run0 : Option (Grid 11) := box17503_4_gram635_run0Rows.map Grid.ofRows
private theorem box17503_4_gram635_run0_eq : (box17503_4_gram633_right.bind (run row17503Orientation.signs 8 0x905292a19081a2512180215091a851a850a8519891a4a981a0818031)) = box17503_4_gram635_run0 := by decide +kernel

private def box17503_4_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram635_run0.bind (run row17503Orientation.signs 6 0x905292a19081a25121802150))).map Grid.toRows)
private def box17503_4_gram635_run8 : Option (Grid 11) := box17503_4_gram635_run8Rows.map Grid.ofRows
private theorem box17503_4_gram635_run8_eq : (box17503_4_gram635_run0.bind (run row17503Orientation.signs 6 0x905292a19081a25121802150)) = box17503_4_gram635_run8 := by decide +kernel

private theorem box17503_4_gram635_run : box17503_4_gram633_right.bind (run row17503Orientation.signs 14 0x905292a19081a2512180215091a851a850a8519891a4a981a0818031) = box17503_4_gram635_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a19081a2512180215091a851a850a8519891a4a981a0818031 box17503_4_gram635_run0_eq (box17503_4_gram635_run8_eq)

def box17503_4_gram635 : Tree 11 := .close 14 0x905292a19081a2512180215091a851a850a8519891a4a981a0818031
private theorem box17503_4_gram635_checked : box17503_4_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram633_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram635_run (by decide +kernel)

def box17503_4_gram633 : Tree 11 := .split 65 0xa98591a4954354a193815198a98591a4954354a15198a985954354a1938191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a98591a4954354a19381a94191a85198a985954354a15198954354a15198954354a15198954354a1938153a891a851a8 1 8 (109529425110978) box17503_4_gram634 box17503_4_gram635
private theorem box17503_4_gram633_checked : box17503_4_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram631_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram633_run box17503_4_gram633_left_eq box17503_4_gram633_right_eq box17503_4_gram634_checked box17503_4_gram635_checked

def box17503_4_gram631 : Tree 11 := .split 20 0x519891a495a3a981938191a4504354a1a9814381a37153a891a891a451a4718387a184a1a981a381 8 10 (-132287420100098) box17503_4_gram632 box17503_4_gram633
private theorem box17503_4_gram631_checked : box17503_4_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram625_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram631_run box17503_4_gram631_left_eq box17503_4_gram631_right_eq box17503_4_gram632_checked box17503_4_gram633_checked

def box17503_4_gram625 : Tree 11 := .split 2 0x40818031 1 10 (157919275764189) box17503_4_gram626 box17503_4_gram631
private theorem box17503_4_gram625_checked : box17503_4_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram625_run box17503_4_gram625_left_eq box17503_4_gram625_right_eq box17503_4_gram626_checked box17503_4_gram631_checked

private def box17503_4_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram624_right.bind (run row17503Orientation.signs 8 0x619453a8519891a495a393814381a371a941903175a853a891a891a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_4_gram636_run0 : Option (Grid 11) := box17503_4_gram636_run0Rows.map Grid.ofRows
private theorem box17503_4_gram636_run0_eq : (box17503_4_gram624_right.bind (run row17503Orientation.signs 8 0x619453a8519891a495a393814381a371a941903175a853a891a891a4718387a184a1a981a381a0818031)) = box17503_4_gram636_run0 := by decide +kernel

private def box17503_4_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram636_run0.bind (run row17503Orientation.signs 8 0x619453a8519891a495a393814381a371a941903175a853a891a8))).map Grid.toRows)
private def box17503_4_gram636_run8 : Option (Grid 11) := box17503_4_gram636_run8Rows.map Grid.ofRows
private theorem box17503_4_gram636_run8_eq : (box17503_4_gram636_run0.bind (run row17503Orientation.signs 8 0x619453a8519891a495a393814381a371a941903175a853a891a8)) = box17503_4_gram636_run8 := by decide +kernel

private def box17503_4_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram636_run8.bind (run row17503Orientation.signs 5 0x619453a8519891a495a3))).map Grid.toRows)
private def box17503_4_gram636_run16 : Option (Grid 11) := box17503_4_gram636_run16Rows.map Grid.ofRows
private theorem box17503_4_gram636_run16_eq : (box17503_4_gram636_run8.bind (run row17503Orientation.signs 5 0x619453a8519891a495a3)) = box17503_4_gram636_run16 := by decide +kernel

private theorem box17503_4_gram636_run : box17503_4_gram624_right.bind (run row17503Orientation.signs 21 0x619453a8519891a495a393814381a371a941903175a853a891a891a4718387a184a1a981a381a0818031) = box17503_4_gram636_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x619453a8519891a495a393814381a371a941903175a853a891a891a4718387a184a1a981a381a0818031 box17503_4_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x619453a8519891a495a393814381a371a941903175a853a891a8 box17503_4_gram636_run8_eq (box17503_4_gram636_run16_eq))

private def box17503_4_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram636_run16 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram636_left : Option (Grid 11) := box17503_4_gram636_leftRows.map Grid.ofRows
private theorem box17503_4_gram636_left_eq : splitChild? row17503Orientation.signs box17503_4_gram636_run16 0 0 1 10 (157919275764189) false = box17503_4_gram636_left := by decide +kernel

private def box17503_4_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram636_run16 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram636_right : Option (Grid 11) := box17503_4_gram636_rightRows.map Grid.ofRows
private theorem box17503_4_gram636_right_eq : splitChild? row17503Orientation.signs box17503_4_gram636_run16 0 0 1 10 (157919275764189) true = box17503_4_gram636_right := by decide +kernel

private def box17503_4_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram636_left.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a350436052849143814251703164a9504375a184a154a140a1a371a941))).map Grid.toRows)
private def box17503_4_gram637_run0 : Option (Grid 11) := box17503_4_gram637_run0Rows.map Grid.ofRows
private theorem box17503_4_gram637_run0_eq : (box17503_4_gram636_left.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a350436052849143814251703164a9504375a184a154a140a1a371a941)) = box17503_4_gram637_run0 := by decide +kernel

private def box17503_4_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram637_run0.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a3504360528491438142517031))).map Grid.toRows)
private def box17503_4_gram637_run8 : Option (Grid 11) := box17503_4_gram637_run8Rows.map Grid.ofRows
private theorem box17503_4_gram637_run8_eq : (box17503_4_gram637_run0.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a3504360528491438142517031)) = box17503_4_gram637_run8 := by decide +kernel

private def box17503_4_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram637_run8.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4))).map Grid.toRows)
private def box17503_4_gram637_run16 : Option (Grid 11) := box17503_4_gram637_run16Rows.map Grid.ofRows
private theorem box17503_4_gram637_run16_eq : (box17503_4_gram637_run8.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4)) = box17503_4_gram637_run16 := by decide +kernel

private def box17503_4_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram637_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a1))).map Grid.toRows)
private def box17503_4_gram637_run24 : Option (Grid 11) := box17503_4_gram637_run24Rows.map Grid.ofRows
private theorem box17503_4_gram637_run24_eq : (box17503_4_gram637_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a1)) = box17503_4_gram637_run24 := by decide +kernel

private def box17503_4_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram637_run24.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a19081))).map Grid.toRows)
private def box17503_4_gram637_run32 : Option (Grid 11) := box17503_4_gram637_run32Rows.map Grid.ofRows
private theorem box17503_4_gram637_run32_eq : (box17503_4_gram637_run24.bind (run row17503Orientation.signs 8 0x4210409621769076619442536152605297a19081)) = box17503_4_gram637_run32 := by decide +kernel

private def box17503_4_gram637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram637_run32.bind (run row17503Orientation.signs 2 0x42104096))).map Grid.toRows)
private def box17503_4_gram637_run40 : Option (Grid 11) := box17503_4_gram637_run40Rows.map Grid.ofRows
private theorem box17503_4_gram637_run40_eq : (box17503_4_gram637_run32.bind (run row17503Orientation.signs 2 0x42104096)) = box17503_4_gram637_run40 := by decide +kernel

private theorem box17503_4_gram637_run : box17503_4_gram636_left.bind (run row17503Orientation.signs 42 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a350436052849143814251703164a9504375a184a154a140a1a371a941) = box17503_4_gram637_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a350436052849143814251703164a9504375a184a154a140a1a371a941 box17503_4_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a3504360528491438142517031 box17503_4_gram637_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4 box17503_4_gram637_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a1 box17503_4_gram637_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4210409621769076619442536152605297a19081 box17503_4_gram637_run32_eq (box17503_4_gram637_run40_eq)))))

def box17503_4_gram637 : Tree 11 := .close 42 0x4210409621769076619442536152605297a1908165717251648061205043605275a154a19781438186716571612053a8519891a4619495a350436052849143814251703164a9504375a184a154a140a1a371a941
private theorem box17503_4_gram637_checked : box17503_4_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram636_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram637_run (by decide +kernel)

private def box17503_4_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram636_right.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183605287a184a150a140a1a981a081a371))).map Grid.toRows)
private def box17503_4_gram638_run0 : Option (Grid 11) := box17503_4_gram638_run0Rows.map Grid.ofRows
private theorem box17503_4_gram638_run0_eq : (box17503_4_gram636_right.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183605287a184a150a140a1a981a081a371)) = box17503_4_gram638_run0 := by decide +kernel

private def box17503_4_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram638_run0.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183))).map Grid.toRows)
private def box17503_4_gram638_run8 : Option (Grid 11) := box17503_4_gram638_run8Rows.map Grid.ofRows
private theorem box17503_4_gram638_run8_eq : (box17503_4_gram638_run0.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183)) = box17503_4_gram638_run8 := by decide +kernel

private def box17503_4_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram638_run8.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941))).map Grid.toRows)
private def box17503_4_gram638_run16 : Option (Grid 11) := box17503_4_gram638_run16Rows.map Grid.ofRows
private theorem box17503_4_gram638_run16_eq : (box17503_4_gram638_run8.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941)) = box17503_4_gram638_run16 := by decide +kernel

private def box17503_4_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram638_run16.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3))).map Grid.toRows)
private def box17503_4_gram638_run24 : Option (Grid 11) := box17503_4_gram638_run24Rows.map Grid.ofRows
private theorem box17503_4_gram638_run24_eq : (box17503_4_gram638_run16.bind (run row17503Orientation.signs 8 0x9062605265719271213061a9329561946084508495a354a392a3)) = box17503_4_gram638_run24 := by decide +kernel

private def box17503_4_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram638_run24.bind (run row17503Orientation.signs 5 0x90626052657192712130))).map Grid.toRows)
private def box17503_4_gram638_run32 : Option (Grid 11) := box17503_4_gram638_run32Rows.map Grid.ofRows
private theorem box17503_4_gram638_run32_eq : (box17503_4_gram638_run24.bind (run row17503Orientation.signs 5 0x90626052657192712130)) = box17503_4_gram638_run32 := by decide +kernel

private theorem box17503_4_gram638_run : box17503_4_gram636_right.bind (run row17503Orientation.signs 37 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183605287a184a150a140a1a981a081a371) = box17503_4_gram638_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183605287a184a150a140a1a981a081a371 box17503_4_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183 box17503_4_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941 box17503_4_gram638_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605265719271213061a9329561946084508495a354a392a3 box17503_4_gram638_run24_eq (box17503_4_gram638_run32_eq))))

def box17503_4_gram638 : Tree 11 := .close 37 0x9062605265719271213061a9329561946084508495a354a392a3849197819381438190818671a371a941648075a853a891a8519886a791a47183605287a184a150a140a1a981a081a371
private theorem box17503_4_gram638_checked : box17503_4_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram636_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram638_run (by decide +kernel)

def box17503_4_gram636 : Tree 11 := .split 21 0x619453a8519891a495a393814381a371a941903175a853a891a891a4718387a184a1a981a381a0818031 1 10 (157919275764189) box17503_4_gram637 box17503_4_gram638
private theorem box17503_4_gram636_checked : box17503_4_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram636_run box17503_4_gram636_left_eq box17503_4_gram636_right_eq box17503_4_gram637_checked box17503_4_gram638_checked

def box17503_4_gram624 : Tree 11 := .split 5 0x9031938191a882a591a4 1 8 (121934801418028) box17503_4_gram625 box17503_4_gram636
theorem box17503_4_gram624_checked : box17503_4_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram623_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram624_run box17503_4_gram624_left_eq box17503_4_gram624_right_eq box17503_4_gram625_checked box17503_4_gram636_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
