module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1043_right.bind (run row17503Orientation.signs 8 0x93814381903153a891a851a891a451a487a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1063_run0 : Option (Grid 11) := box17503_12_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1063_run0_eq : (box17503_12_gram1043_right.bind (run row17503Orientation.signs 8 0x93814381903153a891a851a891a451a487a184a1a381a081)) = box17503_12_gram1063_run0 := by decide +kernel

private def box17503_12_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1063_run0.bind (run row17503Orientation.signs 4 0x93814381903153a8))).map Grid.toRows)
private def box17503_12_gram1063_run8 : Option (Grid 11) := box17503_12_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1063_run8_eq : (box17503_12_gram1063_run0.bind (run row17503Orientation.signs 4 0x93814381903153a8)) = box17503_12_gram1063_run8 := by decide +kernel

private theorem box17503_12_gram1063_run : box17503_12_gram1043_right.bind (run row17503Orientation.signs 12 0x93814381903153a891a851a891a451a487a184a1a381a081) = box17503_12_gram1063_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93814381903153a891a851a891a451a487a184a1a381a081 box17503_12_gram1063_run0_eq (box17503_12_gram1063_run8_eq)

private def box17503_12_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1063_run8 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1063_left : Option (Grid 11) := box17503_12_gram1063_leftRows.map Grid.ofRows
private theorem box17503_12_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1063_run8 0 0 8 10 (-112815980040714) false = box17503_12_gram1063_left := by decide +kernel

private def box17503_12_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1063_run8 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1063_right : Option (Grid 11) := box17503_12_gram1063_rightRows.map Grid.ofRows
private theorem box17503_12_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1063_run8 0 0 8 10 (-112815980040714) true = box17503_12_gram1063_right := by decide +kernel

private def box17503_12_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1063_left.bind (run row17503Orientation.signs 8 0x619464a961a995a8a94175a891a8954387a154a1))).map Grid.toRows)
private def box17503_12_gram1064_run0 : Option (Grid 11) := box17503_12_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1064_run0_eq : (box17503_12_gram1063_left.bind (run row17503Orientation.signs 8 0x619464a961a995a8a94175a891a8954387a154a1)) = box17503_12_gram1064_run0 := by decide +kernel

private def box17503_12_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1064_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_12_gram1064_run8 : Option (Grid 11) := box17503_12_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1064_run8_eq : (box17503_12_gram1064_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_12_gram1064_run8 := by decide +kernel

private theorem box17503_12_gram1064_run : box17503_12_gram1063_left.bind (run row17503Orientation.signs 10 0x619464a961a995a8a94175a891a8954387a154a1) = box17503_12_gram1064_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a961a995a8a94175a891a8954387a154a1 box17503_12_gram1064_run0_eq (box17503_12_gram1064_run8_eq)

private def box17503_12_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1064_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1064_left : Option (Grid 11) := box17503_12_gram1064_leftRows.map Grid.ofRows
private theorem box17503_12_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1064_run8 0 0 1 8 (187740317091245) false = box17503_12_gram1064_left := by decide +kernel

private def box17503_12_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1064_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1064_right : Option (Grid 11) := box17503_12_gram1064_rightRows.map Grid.ofRows
private theorem box17503_12_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1064_run8 0 0 1 8 (187740317091245) true = box17503_12_gram1064_right := by decide +kernel

private def box17503_12_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1064_left.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a21053a85198718384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1065_run0 : Option (Grid 11) := box17503_12_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1065_run0_eq : (box17503_12_gram1064_left.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a21053a85198718384a1a3814381a0818031)) = box17503_12_gram1065_run0 := by decide +kernel

private def box17503_12_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1065_run0.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a210))).map Grid.toRows)
private def box17503_12_gram1065_run8 : Option (Grid 11) := box17503_12_gram1065_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1065_run8_eq : (box17503_12_gram1065_run0.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a210)) = box17503_12_gram1065_run8 := by decide +kernel

private def box17503_12_gram1065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1065_run8.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a56052))).map Grid.toRows)
private def box17503_12_gram1065_run16 : Option (Grid 11) := box17503_12_gram1065_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1065_run16_eq : (box17503_12_gram1065_run8.bind (run row17503Orientation.signs 8 0x32102176619461527251325164802130321032a882a56052)) = box17503_12_gram1065_run16 := by decide +kernel

private def box17503_12_gram1065_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1065_run16.bind (run row17503Orientation.signs 4 0x3210217661946152))).map Grid.toRows)
private def box17503_12_gram1065_run24 : Option (Grid 11) := box17503_12_gram1065_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1065_run24_eq : (box17503_12_gram1065_run16.bind (run row17503Orientation.signs 4 0x3210217661946152)) = box17503_12_gram1065_run24 := by decide +kernel

private theorem box17503_12_gram1065_run : box17503_12_gram1064_left.bind (run row17503Orientation.signs 28 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a21053a85198718384a1a3814381a0818031) = box17503_12_gram1065_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a21053a85198718384a1a3814381a0818031 box17503_12_gram1065_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a210 box17503_12_gram1065_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x32102176619461527251325164802130321032a882a56052 box17503_12_gram1065_run16_eq (box17503_12_gram1065_run24_eq)))

def box17503_12_gram1065 : Tree 11 := .close 28 0x32102176619461527251325164802130321032a882a5605275a186716571a2515031403121a0a21053a85198718384a1a3814381a0818031
private theorem box17503_12_gram1065_checked : box17503_12_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1064_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1065_run (by decide +kernel)

private def box17503_12_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1064_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_12_gram1066_run0 : Option (Grid 11) := box17503_12_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1066_run0_eq : (box17503_12_gram1064_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_12_gram1066_run0 := by decide +kernel

private theorem box17503_12_gram1066_run : box17503_12_gram1064_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_12_gram1066_run0 :=
  box17503_12_gram1066_run0_eq

def box17503_12_gram1066 : Tree 11 := .close 2 0x41a88431
private theorem box17503_12_gram1066_checked : box17503_12_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1064_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1066_run (by decide +kernel)

def box17503_12_gram1064 : Tree 11 := .split 10 0x619464a961a995a8a94175a891a8954387a154a1 1 8 (187740317091245) box17503_12_gram1065 box17503_12_gram1066
private theorem box17503_12_gram1064_checked : box17503_12_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1063_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1064_run box17503_12_gram1064_left_eq box17503_12_gram1064_right_eq box17503_12_gram1065_checked box17503_12_gram1066_checked

private def box17503_12_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1063_right.bind (run row17503Orientation.signs 7 0x64a995a890a1a94191a8954354a1))).map Grid.toRows)
private def box17503_12_gram1067_run0 : Option (Grid 11) := box17503_12_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1067_run0_eq : (box17503_12_gram1063_right.bind (run row17503Orientation.signs 7 0x64a995a890a1a94191a8954354a1)) = box17503_12_gram1067_run0 := by decide +kernel

private theorem box17503_12_gram1067_run : box17503_12_gram1063_right.bind (run row17503Orientation.signs 7 0x64a995a890a1a94191a8954354a1) = box17503_12_gram1067_run0 :=
  box17503_12_gram1067_run0_eq

private def box17503_12_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1067_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1067_left : Option (Grid 11) := box17503_12_gram1067_leftRows.map Grid.ofRows
private theorem box17503_12_gram1067_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1067_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1067_left := by decide +kernel

private def box17503_12_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1067_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1067_right : Option (Grid 11) := box17503_12_gram1067_rightRows.map Grid.ofRows
private theorem box17503_12_gram1067_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1067_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1067_right := by decide +kernel

private def box17503_12_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1067_left.bind (run row17503Orientation.signs 5 0x51987183a08190818031))).map Grid.toRows)
private def box17503_12_gram1068_run0 : Option (Grid 11) := box17503_12_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1068_run0_eq : (box17503_12_gram1067_left.bind (run row17503Orientation.signs 5 0x51987183a08190818031)) = box17503_12_gram1068_run0 := by decide +kernel

private theorem box17503_12_gram1068_run : box17503_12_gram1067_left.bind (run row17503Orientation.signs 5 0x51987183a08190818031) = box17503_12_gram1068_run0 :=
  box17503_12_gram1068_run0_eq

private def box17503_12_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1068_run0 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1068_left : Option (Grid 11) := box17503_12_gram1068_leftRows.map Grid.ofRows
private theorem box17503_12_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1068_run0 0 0 1 10 (119029551451253) false = box17503_12_gram1068_left := by decide +kernel

private def box17503_12_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1068_run0 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1068_right : Option (Grid 11) := box17503_12_gram1068_rightRows.map Grid.ofRows
private theorem box17503_12_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1068_run0 0 0 1 10 (119029551451253) true = box17503_12_gram1068_right := by decide +kernel

private def box17503_12_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1068_left.bind (run row17503Orientation.signs 7 0x40316194438164a975a154a1a941))).map Grid.toRows)
private def box17503_12_gram1069_run0 : Option (Grid 11) := box17503_12_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1069_run0_eq : (box17503_12_gram1068_left.bind (run row17503Orientation.signs 7 0x40316194438164a975a154a1a941)) = box17503_12_gram1069_run0 := by decide +kernel

private theorem box17503_12_gram1069_run : box17503_12_gram1068_left.bind (run row17503Orientation.signs 7 0x40316194438164a975a154a1a941) = box17503_12_gram1069_run0 :=
  box17503_12_gram1069_run0_eq

private def box17503_12_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1069_run0 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1069_left : Option (Grid 11) := box17503_12_gram1069_leftRows.map Grid.ofRows
private theorem box17503_12_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1069_run0 0 0 8 10 (-106602408630173) false = box17503_12_gram1069_left := by decide +kernel

private def box17503_12_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1069_run0 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1069_right : Option (Grid 11) := box17503_12_gram1069_rightRows.map Grid.ofRows
private theorem box17503_12_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1069_run0 0 0 8 10 (-106602408630173) true = box17503_12_gram1069_right := by decide +kernel

private def box17503_12_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1069_left.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a771837083504387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1070_run0 : Option (Grid 11) := box17503_12_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1070_run0_eq : (box17503_12_gram1069_left.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a771837083504387a184a170a140a1a381a081)) = box17503_12_gram1070_run0 := by decide +kernel

private def box17503_12_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1070_run0.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a77183))).map Grid.toRows)
private def box17503_12_gram1070_run8 : Option (Grid 11) := box17503_12_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1070_run8_eq : (box17503_12_gram1070_run0.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a77183)) = box17503_12_gram1070_run8 := by decide +kernel

private def box17503_12_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1070_run8.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031))).map Grid.toRows)
private def box17503_12_gram1070_run16 : Option (Grid 11) := box17503_12_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1070_run16_eq : (box17503_12_gram1070_run8.bind (run row17503Orientation.signs 8 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031)) = box17503_12_gram1070_run16 := by decide +kernel

private def box17503_12_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1070_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480907686946194605265714031648061206194))).map Grid.toRows)
private def box17503_12_gram1070_run24 : Option (Grid 11) := box17503_12_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1070_run24_eq : (box17503_12_gram1070_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480907686946194605265714031648061206194)) = box17503_12_gram1070_run24 := by decide +kernel

private def box17503_12_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1070_run24.bind (run row17503Orientation.signs 6 0x806460526571869064809076))).map Grid.toRows)
private def box17503_12_gram1070_run32 : Option (Grid 11) := box17503_12_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1070_run32_eq : (box17503_12_gram1070_run24.bind (run row17503Orientation.signs 6 0x806460526571869064809076)) = box17503_12_gram1070_run32 := by decide +kernel

private theorem box17503_12_gram1070_run : box17503_12_gram1069_left.bind (run row17503Orientation.signs 38 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a771837083504387a184a170a140a1a381a081) = box17503_12_gram1070_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a771837083504387a184a170a140a1a381a081 box17503_12_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a77183 box17503_12_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031 box17503_12_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80646052657186906480907686946194605265714031648061206194 box17503_12_gram1070_run24_eq (box17503_12_gram1070_run32_eq))))

def box17503_12_gram1070 : Tree 11 := .close 38 0x806460526571869064809076869461946052657140316480612061945043605297a175a154a1657143515031215053a891a861a851a850a886a771837083504387a184a170a140a1a381a081
private theorem box17503_12_gram1070_checked : box17503_12_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1070_run (by decide +kernel)

private def box17503_12_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1069_right.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a154a14351a94153a891a861a851a8a381))).map Grid.toRows)
private def box17503_12_gram1071_run0 : Option (Grid 11) := box17503_12_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run0_eq : (box17503_12_gram1069_right.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a154a14351a94153a891a861a851a8a381)) = box17503_12_gram1071_run0 := by decide +kernel

private def box17503_12_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1071_run0.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a1))).map Grid.toRows)
private def box17503_12_gram1071_run8 : Option (Grid 11) := box17503_12_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run8_eq : (box17503_12_gram1071_run0.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a1)) = box17503_12_gram1071_run8 := by decide +kernel

private def box17503_12_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1071_run8.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351))).map Grid.toRows)
private def box17503_12_gram1071_run16 : Option (Grid 11) := box17503_12_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run16_eq : (box17503_12_gram1071_run8.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351)) = box17503_12_gram1071_run16 := by decide +kernel

private def box17503_12_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1071_run16.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571))).map Grid.toRows)
private def box17503_12_gram1071_run24 : Option (Grid 11) := box17503_12_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run24_eq : (box17503_12_gram1071_run16.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571)) = box17503_12_gram1071_run24 := by decide +kernel

private def box17503_12_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1071_run24.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5))).map Grid.toRows)
private def box17503_12_gram1071_run32 : Option (Grid 11) := box17503_12_gram1071_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run32_eq : (box17503_12_gram1071_run24.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032512130321032512130321032a882a5)) = box17503_12_gram1071_run32 := by decide +kernel

private def box17503_12_gram1071_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1071_run32.bind (run row17503Orientation.signs 8 0x21766194645172516521213061203210))).map Grid.toRows)
private def box17503_12_gram1071_run40 : Option (Grid 11) := box17503_12_gram1071_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1071_run40_eq : (box17503_12_gram1071_run32.bind (run row17503Orientation.signs 8 0x21766194645172516521213061203210)) = box17503_12_gram1071_run40 := by decide +kernel

private theorem box17503_12_gram1071_run : box17503_12_gram1069_right.bind (run row17503Orientation.signs 48 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a154a14351a94153a891a861a851a8a381) = box17503_12_gram1071_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a154a14351a94153a891a861a851a8a381 box17503_12_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a1 box17503_12_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351 box17503_12_gram1071_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571 box17503_12_gram1071_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619464517251652121306120321032512130321032512130321032a882a5 box17503_12_gram1071_run32_eq (box17503_12_gram1071_run40_eq)))))

def box17503_12_gram1071 : Tree 11 := .close 48 0x2176619464517251652121306120321032512130321032512130321032a882a5a285a25121a08295a285605292a16571a251a041403121a08295619492a14351a251a0414031215064a995a8504375a154a14351a94153a891a861a851a8a381
private theorem box17503_12_gram1071_checked : box17503_12_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1069_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1071_run (by decide +kernel)

def box17503_12_gram1069 : Tree 11 := .split 7 0x40316194438164a975a154a1a941 8 10 (-106602408630173) box17503_12_gram1070 box17503_12_gram1071
private theorem box17503_12_gram1069_checked : box17503_12_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1069_run box17503_12_gram1069_left_eq box17503_12_gram1069_right_eq box17503_12_gram1070_checked box17503_12_gram1071_checked

private def box17503_12_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1068_right.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a47183708387a184a154a170a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1072_run0 : Option (Grid 11) := box17503_12_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run0_eq : (box17503_12_gram1068_right.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a47183708387a184a154a170a140a1a381a081a941)) = box17503_12_gram1072_run0 := by decide +kernel

private def box17503_12_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a471837083))).map Grid.toRows)
private def box17503_12_gram1072_run8 : Option (Grid 11) := box17503_12_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run8_eq : (box17503_12_gram1072_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a471837083)) = box17503_12_gram1072_run8 := by decide +kernel

private def box17503_12_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a941))).map Grid.toRows)
private def box17503_12_gram1072_run16 : Option (Grid 11) := box17503_12_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run16_eq : (box17503_12_gram1072_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a941)) = box17503_12_gram1072_run16 := by decide +kernel

private def box17503_12_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run16.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a9))).map Grid.toRows)
private def box17503_12_gram1072_run24 : Option (Grid 11) := box17503_12_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run24_eq : (box17503_12_gram1072_run16.bind (run row17503Orientation.signs 8 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a9)) = box17503_12_gram1072_run24 := by decide +kernel

private def box17503_12_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run24.bind (run row17503Orientation.signs 8 0x806460526571403186906480863061206310907661946052657164806120619450436052))).map Grid.toRows)
private def box17503_12_gram1072_run32 : Option (Grid 11) := box17503_12_gram1072_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run32_eq : (box17503_12_gram1072_run24.bind (run row17503Orientation.signs 8 0x806460526571403186906480863061206310907661946052657164806120619450436052)) = box17503_12_gram1072_run32 := by decide +kernel

private def box17503_12_gram1072_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run32.bind (run row17503Orientation.signs 8 0x8064605265714031869064808630612063109076))).map Grid.toRows)
private def box17503_12_gram1072_run40 : Option (Grid 11) := box17503_12_gram1072_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run40_eq : (box17503_12_gram1072_run32.bind (run row17503Orientation.signs 8 0x8064605265714031869064808630612063109076)) = box17503_12_gram1072_run40 := by decide +kernel

private def box17503_12_gram1072_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1072_run40.bind (run row17503Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box17503_12_gram1072_run48 : Option (Grid 11) := box17503_12_gram1072_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1072_run48_eq : (box17503_12_gram1072_run40.bind (run row17503Orientation.signs 2 0x80646052)) = box17503_12_gram1072_run48 := by decide +kernel

private theorem box17503_12_gram1072_run : box17503_12_gram1068_right.bind (run row17503Orientation.signs 50 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a47183708387a184a154a170a140a1a381a081a941) = box17503_12_gram1072_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a47183708387a184a154a170a140a1a381a081a941 box17503_12_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a471837083 box17503_12_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a941 box17503_12_gram1072_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a9 box17503_12_gram1072_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x806460526571403186906480863061206310907661946052657164806120619450436052 box17503_12_gram1072_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8064605265714031869064808630612063109076 box17503_12_gram1072_run40_eq (box17503_12_gram1072_run48_eq))))))

def box17503_12_gram1072 : Tree 11 := .close 50 0x80646052657140318690648086306120631090766194605265716480612061945043605275a154a18671657143514031215064a951986194504397a175a154a14351a94164a953a891a861a851a891a47183708387a184a154a170a140a1a381a081a941
private theorem box17503_12_gram1072_checked : box17503_12_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1068_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1072_run (by decide +kernel)

def box17503_12_gram1068 : Tree 11 := .split 5 0x51987183a08190818031 1 10 (119029551451253) box17503_12_gram1069 box17503_12_gram1072
private theorem box17503_12_gram1068_checked : box17503_12_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1067_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1068_run box17503_12_gram1068_left_eq box17503_12_gram1068_right_eq box17503_12_gram1069_checked box17503_12_gram1072_checked

private def box17503_12_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1067_right.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8519884a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1073_run0 : Option (Grid 11) := box17503_12_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run0_eq : (box17503_12_gram1067_right.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8519884a140a1a3814381a08184318031)) = box17503_12_gram1073_run0 := by decide +kernel

private def box17503_12_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1073_run0.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8))).map Grid.toRows)
private def box17503_12_gram1073_run8 : Option (Grid 11) := box17503_12_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run8_eq : (box17503_12_gram1073_run0.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8)) = box17503_12_gram1073_run8 := by decide +kernel

private def box17503_12_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1073_run8.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251))).map Grid.toRows)
private def box17503_12_gram1073_run16 : Option (Grid 11) := box17503_12_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run16_eq : (box17503_12_gram1073_run8.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251)) = box17503_12_gram1073_run16 := by decide +kernel

private def box17503_12_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1073_run16.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a2518231403165215021428021303210))).map Grid.toRows)
private def box17503_12_gram1073_run24 : Option (Grid 11) := box17503_12_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run24_eq : (box17503_12_gram1073_run16.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1a2518231403165215021428021303210)) = box17503_12_gram1073_run24 := by decide +kernel

private def box17503_12_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1073_run24.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1))).map Grid.toRows)
private def box17503_12_gram1073_run32 : Option (Grid 11) := box17503_12_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run32_eq : (box17503_12_gram1073_run24.bind (run row17503Orientation.signs 8 0x8064409386926482608286529052605292a1)) = box17503_12_gram1073_run32 := by decide +kernel

private def box17503_12_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1073_run32.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_12_gram1073_run40 : Option (Grid 11) := box17503_12_gram1073_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1073_run40_eq : (box17503_12_gram1073_run32.bind (run row17503Orientation.signs 1 0x8064)) = box17503_12_gram1073_run40 := by decide +kernel

private theorem box17503_12_gram1073_run : box17503_12_gram1067_right.bind (run row17503Orientation.signs 41 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8519884a140a1a3814381a08184318031) = box17503_12_gram1073_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8519884a140a1a3814381a08184318031 box17503_12_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8 box17503_12_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251 box17503_12_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8064409386926482608286529052605292a1a2518231403165215021428021303210 box17503_12_gram1073_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8064409386926482608286529052605292a1 box17503_12_gram1073_run32_eq (box17503_12_gram1073_run40_eq)))))

def box17503_12_gram1073 : Tree 11 := .close 41 0x8064409386926482608286529052605292a1a251823140316521502142802130321032a8519882a5619493814381a2514251a9415031403121a0a210421053a891a8519884a140a1a3814381a08184318031
private theorem box17503_12_gram1073_checked : box17503_12_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1067_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1073_run (by decide +kernel)

def box17503_12_gram1067 : Tree 11 := .split 7 0x64a995a890a1a94191a8954354a1 1 8 (187740317091245) box17503_12_gram1068 box17503_12_gram1073
private theorem box17503_12_gram1067_checked : box17503_12_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1067_run box17503_12_gram1067_left_eq box17503_12_gram1067_right_eq box17503_12_gram1068_checked box17503_12_gram1073_checked

def box17503_12_gram1063 : Tree 11 := .split 12 0x93814381903153a891a851a891a451a487a184a1a381a081 8 10 (-112815980040714) box17503_12_gram1064 box17503_12_gram1067
theorem box17503_12_gram1063_checked : box17503_12_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1043_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1063_run box17503_12_gram1063_left_eq box17503_12_gram1063_right_eq box17503_12_gram1064_checked box17503_12_gram1067_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
