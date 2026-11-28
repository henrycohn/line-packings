module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram73_right.bind (run row5674Orientation.signs 8 0x603232102130532032102130321021303210506260322130321021303296))).map Grid.toRows)
private def box5674_8_gram117_run0 : Option (Grid 12) := box5674_8_gram117_run0Rows.map Grid.ofRows
private theorem box5674_8_gram117_run0_eq : (box5674_8_gram73_right.bind (run row5674Orientation.signs 8 0x603232102130532032102130321021303210506260322130321021303296)) = box5674_8_gram117_run0 := by decide +kernel

private def box5674_8_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram117_run0.bind (run row5674Orientation.signs 7 0x6032321021305320321021303210))).map Grid.toRows)
private def box5674_8_gram117_run8 : Option (Grid 12) := box5674_8_gram117_run8Rows.map Grid.ofRows
private theorem box5674_8_gram117_run8_eq : (box5674_8_gram117_run0.bind (run row5674Orientation.signs 7 0x6032321021305320321021303210)) = box5674_8_gram117_run8 := by decide +kernel

private theorem box5674_8_gram117_run : box5674_8_gram73_right.bind (run row5674Orientation.signs 15 0x603232102130532032102130321021303210506260322130321021303296) = box5674_8_gram117_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x603232102130532032102130321021303210506260322130321021303296 box5674_8_gram117_run0_eq (box5674_8_gram117_run8_eq)

private def box5674_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_run8 0 0 7 9 (-68451477373796) false).map Grid.toRows)
private def box5674_8_gram117_left : Option (Grid 12) := box5674_8_gram117_leftRows.map Grid.ofRows
private theorem box5674_8_gram117_left_eq : splitChild? row5674Orientation.signs box5674_8_gram117_run8 0 0 7 9 (-68451477373796) false = box5674_8_gram117_left := by decide +kernel

private def box5674_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_run8 0 0 7 9 (-68451477373796) true).map Grid.toRows)
private def box5674_8_gram117_right : Option (Grid 12) := box5674_8_gram117_rightRows.map Grid.ofRows
private theorem box5674_8_gram117_right_eq : splitChild? row5674Orientation.signs box5674_8_gram117_run8 0 0 7 9 (-68451477373796) true = box5674_8_gram117_right := by decide +kernel

private theorem box5674_8_gram118_run : box5674_8_gram117_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram117_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram117_left

private def box5674_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_left 0 0 1 9 (71597415945018) false).map Grid.toRows)
private def box5674_8_gram118_left : Option (Grid 12) := box5674_8_gram118_leftRows.map Grid.ofRows
private theorem box5674_8_gram118_left_eq : splitChild? row5674Orientation.signs box5674_8_gram117_left 0 0 1 9 (71597415945018) false = box5674_8_gram118_left := by decide +kernel

private def box5674_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_left 0 0 1 9 (71597415945018) true).map Grid.toRows)
private def box5674_8_gram118_right : Option (Grid 12) := box5674_8_gram118_rightRows.map Grid.ofRows
private theorem box5674_8_gram118_right_eq : splitChild? row5674Orientation.signs box5674_8_gram117_left 0 0 1 9 (71597415945018) true = box5674_8_gram118_right := by decide +kernel

private def box5674_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram118_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759095b6b39672939063b9329321a397b29391329321))).map Grid.toRows)
private def box5674_8_gram119_run0 : Option (Grid 12) := box5674_8_gram119_run0Rows.map Grid.ofRows
private theorem box5674_8_gram119_run0_eq : (box5674_8_gram118_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759095b6b39672939063b9329321a397b29391329321)) = box5674_8_gram119_run0 := by decide +kernel

private def box5674_8_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram119_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba93759095b6b396))).map Grid.toRows)
private def box5674_8_gram119_run8 : Option (Grid 12) := box5674_8_gram119_run8Rows.map Grid.ofRows
private theorem box5674_8_gram119_run8_eq : (box5674_8_gram119_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba93759095b6b396)) = box5674_8_gram119_run8 := by decide +kernel

private theorem box5674_8_gram119_run : box5674_8_gram118_left.bind (run row5674Orientation.signs 15 0x72a5a295a2b3ba93759095b6b39672939063b9329321a397b29391329321) = box5674_8_gram119_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a295a2b3ba93759095b6b39672939063b9329321a397b29391329321 box5674_8_gram119_run0_eq (box5674_8_gram119_run8_eq)

private def box5674_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram119_run8 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5674_8_gram119_left : Option (Grid 12) := box5674_8_gram119_leftRows.map Grid.ofRows
private theorem box5674_8_gram119_left_eq : splitChild? row5674Orientation.signs box5674_8_gram119_run8 0 0 7 9 (-91561698861648) false = box5674_8_gram119_left := by decide +kernel

private def box5674_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram119_run8 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5674_8_gram119_right : Option (Grid 12) := box5674_8_gram119_rightRows.map Grid.ofRows
private theorem box5674_8_gram119_right_eq : splitChild? row5674Orientation.signs box5674_8_gram119_run8 0 0 7 9 (-91561698861648) true = box5674_8_gram119_right := by decide +kernel

private def box5674_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram119_left.bind (run row5674Orientation.signs 8 0x72a5759353b253203297509772a5a29595b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_8_gram120_run0 : Option (Grid 12) := box5674_8_gram120_run0Rows.map Grid.ofRows
private theorem box5674_8_gram120_run0_eq : (box5674_8_gram119_left.bind (run row5674Orientation.signs 8 0x72a5759353b253203297509772a5a29595b3a2b3ba9353a7a397)) = box5674_8_gram120_run0 := by decide +kernel

private def box5674_8_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram120_run0.bind (run row5674Orientation.signs 5 0x72a5759353b253203297))).map Grid.toRows)
private def box5674_8_gram120_run8 : Option (Grid 12) := box5674_8_gram120_run8Rows.map Grid.ofRows
private theorem box5674_8_gram120_run8_eq : (box5674_8_gram120_run0.bind (run row5674Orientation.signs 5 0x72a5759353b253203297)) = box5674_8_gram120_run8 := by decide +kernel

private theorem box5674_8_gram120_run : box5674_8_gram119_left.bind (run row5674Orientation.signs 13 0x72a5759353b253203297509772a5a29595b3a2b3ba9353a7a397) = box5674_8_gram120_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5759353b253203297509772a5a29595b3a2b3ba9353a7a397 box5674_8_gram120_run0_eq (box5674_8_gram120_run8_eq)

def box5674_8_gram120 : Tree 12 := .close 13 0x72a5759353b253203297509772a5a29595b3a2b3ba9353a7a397
private theorem box5674_8_gram120_checked : box5674_8_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram119_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram120_run (by decide +kernel)

private def box5674_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram119_right.bind (run row5674Orientation.signs 8 0x973293212130329772a57590a29772a5729390727590))).map Grid.toRows)
private def box5674_8_gram121_run0 : Option (Grid 12) := box5674_8_gram121_run0Rows.map Grid.ofRows
private theorem box5674_8_gram121_run0_eq : (box5674_8_gram119_right.bind (run row5674Orientation.signs 8 0x973293212130329772a57590a29772a5729390727590)) = box5674_8_gram121_run0 := by decide +kernel

private def box5674_8_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram121_run0.bind (run row5674Orientation.signs 3 0x973293212130))).map Grid.toRows)
private def box5674_8_gram121_run8 : Option (Grid 12) := box5674_8_gram121_run8Rows.map Grid.ofRows
private theorem box5674_8_gram121_run8_eq : (box5674_8_gram121_run0.bind (run row5674Orientation.signs 3 0x973293212130)) = box5674_8_gram121_run8 := by decide +kernel

private theorem box5674_8_gram121_run : box5674_8_gram119_right.bind (run row5674Orientation.signs 11 0x973293212130329772a57590a29772a5729390727590) = box5674_8_gram121_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x973293212130329772a57590a29772a5729390727590 box5674_8_gram121_run0_eq (box5674_8_gram121_run8_eq)

def box5674_8_gram121 : Tree 12 := .close 11 0x973293212130329772a57590a29772a5729390727590
private theorem box5674_8_gram121_checked : box5674_8_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram119_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram121_run (by decide +kernel)

def box5674_8_gram119 : Tree 12 := .split 15 0x72a5a295a2b3ba93759095b6b39672939063b9329321a397b29391329321 7 9 (-91561698861648) box5674_8_gram120 box5674_8_gram121
private theorem box5674_8_gram119_checked : box5674_8_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram118_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram119_run box5674_8_gram119_left_eq box5674_8_gram119_right_eq box5674_8_gram120_checked box5674_8_gram121_checked

private def box5674_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram118_right.bind (run row5674Orientation.signs 1 0xb293))).map Grid.toRows)
private def box5674_8_gram122_run0 : Option (Grid 12) := box5674_8_gram122_run0Rows.map Grid.ofRows
private theorem box5674_8_gram122_run0_eq : (box5674_8_gram118_right.bind (run row5674Orientation.signs 1 0xb293)) = box5674_8_gram122_run0 := by decide +kernel

private theorem box5674_8_gram122_run : box5674_8_gram118_right.bind (run row5674Orientation.signs 1 0xb293) = box5674_8_gram122_run0 :=
  box5674_8_gram122_run0_eq

private def box5674_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram122_run0 0 0 3 9 (-97246511579818) false).map Grid.toRows)
private def box5674_8_gram122_left : Option (Grid 12) := box5674_8_gram122_leftRows.map Grid.ofRows
private theorem box5674_8_gram122_left_eq : splitChild? row5674Orientation.signs box5674_8_gram122_run0 0 0 3 9 (-97246511579818) false = box5674_8_gram122_left := by decide +kernel

private def box5674_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram122_run0 0 0 3 9 (-97246511579818) true).map Grid.toRows)
private def box5674_8_gram122_right : Option (Grid 12) := box5674_8_gram122_rightRows.map Grid.ofRows
private theorem box5674_8_gram122_right_eq : splitChild? row5674Orientation.signs box5674_8_gram122_run0 0 0 3 9 (-97246511579818) true = box5674_8_gram122_right := by decide +kernel

private def box5674_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram122_left.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b9324091a39795b6b29372939063b9324391))).map Grid.toRows)
private def box5674_8_gram123_run0 : Option (Grid 12) := box5674_8_gram123_run0Rows.map Grid.ofRows
private theorem box5674_8_gram123_run0_eq : (box5674_8_gram122_left.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b9324091a39795b6b29372939063b9324391)) = box5674_8_gram123_run0 := by decide +kernel

private def box5674_8_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram123_run0.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b932))).map Grid.toRows)
private def box5674_8_gram123_run8 : Option (Grid 12) := box5674_8_gram123_run8Rows.map Grid.ofRows
private theorem box5674_8_gram123_run8_eq : (box5674_8_gram123_run0.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b932)) = box5674_8_gram123_run8 := by decide +kernel

private def box5674_8_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram123_run8.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291))).map Grid.toRows)
private def box5674_8_gram123_run16 : Option (Grid 12) := box5674_8_gram123_run16Rows.map Grid.ofRows
private theorem box5674_8_gram123_run16_eq : (box5674_8_gram123_run8.bind (run row5674Orientation.signs 8 0x759095b6b396b932b291b194b932b291)) = box5674_8_gram123_run16 := by decide +kernel

private theorem box5674_8_gram123_run : box5674_8_gram122_left.bind (run row5674Orientation.signs 24 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b9324091a39795b6b29372939063b9324391) = box5674_8_gram123_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b9324091a39795b6b29372939063b9324391 box5674_8_gram123_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b932 box5674_8_gram123_run8_eq (box5674_8_gram123_run16_eq))

private def box5674_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram123_run16 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5674_8_gram123_left : Option (Grid 12) := box5674_8_gram123_leftRows.map Grid.ofRows
private theorem box5674_8_gram123_left_eq : splitChild? row5674Orientation.signs box5674_8_gram123_run16 0 0 7 9 (-91561698861648) false = box5674_8_gram123_left := by decide +kernel

private def box5674_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram123_run16 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5674_8_gram123_right : Option (Grid 12) := box5674_8_gram123_rightRows.map Grid.ofRows
private theorem box5674_8_gram123_right_eq : splitChild? row5674Orientation.signs box5674_8_gram123_run16 0 0 7 9 (-91561698861648) true = box5674_8_gram123_right := by decide +kernel

private def box5674_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram123_left.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130329772a5a29595b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_8_gram124_run0 : Option (Grid 12) := box5674_8_gram124_run0Rows.map Grid.ofRows
private theorem box5674_8_gram124_run0_eq : (box5674_8_gram123_left.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130329772a5a29595b3a2b3ba9353a7a397)) = box5674_8_gram124_run0 := by decide +kernel

private def box5674_8_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram124_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130))).map Grid.toRows)
private def box5674_8_gram124_run8 : Option (Grid 12) := box5674_8_gram124_run8Rows.map Grid.ofRows
private theorem box5674_8_gram124_run8_eq : (box5674_8_gram124_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130)) = box5674_8_gram124_run8 := by decide +kernel

private def box5674_8_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram124_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5))).map Grid.toRows)
private def box5674_8_gram124_run16 : Option (Grid 12) := box5674_8_gram124_run16Rows.map Grid.ofRows
private theorem box5674_8_gram124_run16_eq : (box5674_8_gram124_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5)) = box5674_8_gram124_run16 := by decide +kernel

private def box5674_8_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram124_run16.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162))).map Grid.toRows)
private def box5674_8_gram124_run24 : Option (Grid 12) := box5674_8_gram124_run24Rows.map Grid.ofRows
private theorem box5674_8_gram124_run24_eq : (box5674_8_gram124_run16.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162)) = box5674_8_gram124_run24 := by decide +kernel

private def box5674_8_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram124_run24.bind (run row5674Orientation.signs 5 0x62b1b261213032103297))).map Grid.toRows)
private def box5674_8_gram124_run32 : Option (Grid 12) := box5674_8_gram124_run32Rows.map Grid.ofRows
private theorem box5674_8_gram124_run32_eq : (box5674_8_gram124_run24.bind (run row5674Orientation.signs 5 0x62b1b261213032103297)) = box5674_8_gram124_run32 := by decide +kernel

private theorem box5674_8_gram124_run : box5674_8_gram123_left.bind (run row5674Orientation.signs 37 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130329772a5a29595b3a2b3ba9353a7a397) = box5674_8_gram124_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130329772a5a29595b3a2b3ba9353a7a397 box5674_8_gram124_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130 box5674_8_gram124_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5 box5674_8_gram124_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162 box5674_8_gram124_run24_eq (box5674_8_gram124_run32_eq))))

def box5674_8_gram124 : Tree 12 := .close 37 0x62b1b26121303210329772a5a295b19495b3a2b3ba93b3a2b162b291b9217590b43021303210329772a5b1949072b162b062b932b29175902130329772a5a29595b3a2b3ba9353a7a397
private theorem box5674_8_gram124_checked : box5674_8_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram124_run (by decide +kernel)

private def box5674_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram123_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3532053a7a397a297509772a572937590))).map Grid.toRows)
private def box5674_8_gram125_run0 : Option (Grid 12) := box5674_8_gram125_run0Rows.map Grid.ofRows
private theorem box5674_8_gram125_run0_eq : (box5674_8_gram123_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3532053a7a397a297509772a572937590)) = box5674_8_gram125_run0 := by decide +kernel

private def box5674_8_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram125_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3))).map Grid.toRows)
private def box5674_8_gram125_run8 : Option (Grid 12) := box5674_8_gram125_run8Rows.map Grid.ofRows
private theorem box5674_8_gram125_run8_eq : (box5674_8_gram125_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3)) = box5674_8_gram125_run8 := by decide +kernel

private def box5674_8_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram125_run8.bind (run row5674Orientation.signs 7 0x72a5a29595b37593729353b2b291))).map Grid.toRows)
private def box5674_8_gram125_run16 : Option (Grid 12) := box5674_8_gram125_run16Rows.map Grid.ofRows
private theorem box5674_8_gram125_run16_eq : (box5674_8_gram125_run8.bind (run row5674Orientation.signs 7 0x72a5a29595b37593729353b2b291)) = box5674_8_gram125_run16 := by decide +kernel

private theorem box5674_8_gram125_run : box5674_8_gram123_right.bind (run row5674Orientation.signs 23 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3532053a7a397a297509772a572937590) = box5674_8_gram125_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3532053a7a397a297509772a572937590 box5674_8_gram125_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3 box5674_8_gram125_run8_eq (box5674_8_gram125_run16_eq))

def box5674_8_gram125 : Tree 12 := .close 23 0x72a5a29595b37593729353b2b29121305320a2973297509772a5a29595b3532053a7a397a297509772a572937590
private theorem box5674_8_gram125_checked : box5674_8_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram125_run (by decide +kernel)

def box5674_8_gram123 : Tree 12 := .split 24 0x759095b6b396b932b291b194b932b291a295b194b430b396a293b162b062b9324091a39795b6b29372939063b9324391 7 9 (-91561698861648) box5674_8_gram124 box5674_8_gram125
private theorem box5674_8_gram123_checked : box5674_8_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram123_run box5674_8_gram123_left_eq box5674_8_gram123_right_eq box5674_8_gram124_checked box5674_8_gram125_checked

private def box5674_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram122_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593b2937293926353b29321a39795b653963296ba93b2939263b932))).map Grid.toRows)
private def box5674_8_gram126_run0 : Option (Grid 12) := box5674_8_gram126_run0Rows.map Grid.ofRows
private theorem box5674_8_gram126_run0_eq : (box5674_8_gram122_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593b2937293926353b29321a39795b653963296ba93b2939263b932)) = box5674_8_gram126_run0 := by decide +kernel

private def box5674_8_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram126_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593b2937293926353b29321))).map Grid.toRows)
private def box5674_8_gram126_run8 : Option (Grid 12) := box5674_8_gram126_run8Rows.map Grid.ofRows
private theorem box5674_8_gram126_run8_eq : (box5674_8_gram126_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593b2937293926353b29321)) = box5674_8_gram126_run8 := by decide +kernel

private def box5674_8_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram126_run8.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_8_gram126_run16 : Option (Grid 12) := box5674_8_gram126_run16Rows.map Grid.ofRows
private theorem box5674_8_gram126_run16_eq : (box5674_8_gram126_run8.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_8_gram126_run16 := by decide +kernel

private theorem box5674_8_gram126_run : box5674_8_gram122_right.bind (run row5674Orientation.signs 17 0x72a5a295a2b37593b2937293926353b29321a39795b653963296ba93b2939263b932) = box5674_8_gram126_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2b37593b2937293926353b29321a39795b653963296ba93b2939263b932 box5674_8_gram126_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2b37593b2937293926353b29321 box5674_8_gram126_run8_eq (box5674_8_gram126_run16_eq))

def box5674_8_gram126 : Tree 12 := .close 17 0x72a5a295a2b37593b2937293926353b29321a39795b653963296ba93b2939263b932
private theorem box5674_8_gram126_checked : box5674_8_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram122_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram126_run (by decide +kernel)

def box5674_8_gram122 : Tree 12 := .split 1 0xb293 3 9 (-97246511579818) box5674_8_gram123 box5674_8_gram126
private theorem box5674_8_gram122_checked : box5674_8_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram118_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram122_run box5674_8_gram122_left_eq box5674_8_gram122_right_eq box5674_8_gram123_checked box5674_8_gram126_checked

def box5674_8_gram118 : Tree 12 := .split 0 0x0 1 9 (71597415945018) box5674_8_gram119 box5674_8_gram122
private theorem box5674_8_gram118_checked : box5674_8_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram117_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram118_run box5674_8_gram118_left_eq box5674_8_gram118_right_eq box5674_8_gram119_checked box5674_8_gram122_checked

private theorem box5674_8_gram127_run : box5674_8_gram117_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram117_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram117_right

private def box5674_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_right 0 0 1 9 (71597415945018) false).map Grid.toRows)
private def box5674_8_gram127_left : Option (Grid 12) := box5674_8_gram127_leftRows.map Grid.ofRows
private theorem box5674_8_gram127_left_eq : splitChild? row5674Orientation.signs box5674_8_gram117_right 0 0 1 9 (71597415945018) false = box5674_8_gram127_left := by decide +kernel

private def box5674_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram117_right 0 0 1 9 (71597415945018) true).map Grid.toRows)
private def box5674_8_gram127_right : Option (Grid 12) := box5674_8_gram127_rightRows.map Grid.ofRows
private theorem box5674_8_gram127_right_eq : splitChild? row5674Orientation.signs box5674_8_gram117_right 0 0 1 9 (71597415945018) true = box5674_8_gram127_right := by decide +kernel

private def box5674_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram127_left.bind (run row5674Orientation.signs 8 0x506265a77590506265a7759095b6b396b93276919321a69771967693b2939073906391329321))).map Grid.toRows)
private def box5674_8_gram128_run0 : Option (Grid 12) := box5674_8_gram128_run0Rows.map Grid.ofRows
private theorem box5674_8_gram128_run0_eq : (box5674_8_gram127_left.bind (run row5674Orientation.signs 8 0x506265a77590506265a7759095b6b396b93276919321a69771967693b2939073906391329321)) = box5674_8_gram128_run0 := by decide +kernel

private def box5674_8_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram128_run0.bind (run row5674Orientation.signs 8 0x506265a77590506265a7759095b6b396b93276919321))).map Grid.toRows)
private def box5674_8_gram128_run8 : Option (Grid 12) := box5674_8_gram128_run8Rows.map Grid.ofRows
private theorem box5674_8_gram128_run8_eq : (box5674_8_gram128_run0.bind (run row5674Orientation.signs 8 0x506265a77590506265a7759095b6b396b93276919321)) = box5674_8_gram128_run8 := by decide +kernel

private def box5674_8_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram128_run8.bind (run row5674Orientation.signs 3 0x506265a77590))).map Grid.toRows)
private def box5674_8_gram128_run16 : Option (Grid 12) := box5674_8_gram128_run16Rows.map Grid.ofRows
private theorem box5674_8_gram128_run16_eq : (box5674_8_gram128_run8.bind (run row5674Orientation.signs 3 0x506265a77590)) = box5674_8_gram128_run16 := by decide +kernel

private theorem box5674_8_gram128_run : box5674_8_gram127_left.bind (run row5674Orientation.signs 19 0x506265a77590506265a7759095b6b396b93276919321a69771967693b2939073906391329321) = box5674_8_gram128_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x506265a77590506265a7759095b6b396b93276919321a69771967693b2939073906391329321 box5674_8_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x506265a77590506265a7759095b6b396b93276919321 box5674_8_gram128_run8_eq (box5674_8_gram128_run16_eq))

private def box5674_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram128_run16 0 0 7 9 (-45341255885944) false).map Grid.toRows)
private def box5674_8_gram128_left : Option (Grid 12) := box5674_8_gram128_leftRows.map Grid.ofRows
private theorem box5674_8_gram128_left_eq : splitChild? row5674Orientation.signs box5674_8_gram128_run16 0 0 7 9 (-45341255885944) false = box5674_8_gram128_left := by decide +kernel

private def box5674_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram128_run16 0 0 7 9 (-45341255885944) true).map Grid.toRows)
private def box5674_8_gram128_right : Option (Grid 12) := box5674_8_gram128_rightRows.map Grid.ofRows
private theorem box5674_8_gram128_right_eq : splitChild? row5674Orientation.signs box5674_8_gram128_run16 0 0 7 9 (-45341255885944) true = box5674_8_gram128_right := by decide +kernel

private def box5674_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram128_left.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a753a7a697a39750977196769391737590))).map Grid.toRows)
private def box5674_8_gram129_run0 : Option (Grid 12) := box5674_8_gram129_run0Rows.map Grid.ofRows
private theorem box5674_8_gram129_run0_eq : (box5674_8_gram128_left.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a753a7a697a39750977196769391737590)) = box5674_8_gram129_run0 := by decide +kernel

private def box5674_8_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram129_run0.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a7))).map Grid.toRows)
private def box5674_8_gram129_run8 : Option (Grid 12) := box5674_8_gram129_run8Rows.map Grid.ofRows
private theorem box5674_8_gram129_run8_eq : (box5674_8_gram129_run0.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a7)) = box5674_8_gram129_run8 := by decide +kernel

private def box5674_8_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram129_run8.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a173))).map Grid.toRows)
private def box5674_8_gram129_run16 : Option (Grid 12) := box5674_8_gram129_run16Rows.map Grid.ofRows
private theorem box5674_8_gram129_run16_eq : (box5674_8_gram129_run8.bind (run row5674Orientation.signs 8 0x217371922130329772a5a29595b37293a291932175905320509795b3a173)) = box5674_8_gram129_run16 := by decide +kernel

private def box5674_8_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram129_run16.bind (run row5674Orientation.signs 7 0x217371922130329772a5a29595b3))).map Grid.toRows)
private def box5674_8_gram129_run24 : Option (Grid 12) := box5674_8_gram129_run24Rows.map Grid.ofRows
private theorem box5674_8_gram129_run24_eq : (box5674_8_gram129_run16.bind (run row5674Orientation.signs 7 0x217371922130329772a5a29595b3)) = box5674_8_gram129_run24 := by decide +kernel

private theorem box5674_8_gram129_run : box5674_8_gram128_left.bind (run row5674Orientation.signs 31 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a753a7a697a39750977196769391737590) = box5674_8_gram129_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a753a7a697a39750977196769391737590 box5674_8_gram129_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a7 box5674_8_gram129_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x217371922130329772a5a29595b37293a291932175905320509795b3a173 box5674_8_gram129_run16_eq (box5674_8_gram129_run24_eq)))

def box5674_8_gram129 : Tree 12 := .close 31 0x217371922130329772a5a29595b37293a291932175905320509795b3a17391739073906353b250629321532065a753a7a697a39750977196769391737590
private theorem box5674_8_gram129_checked : box5674_8_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram128_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram129_run (by decide +kernel)

private def box5674_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram128_right.bind (run row5674Orientation.signs 8 0x74b87490b430b073b062439140917031b79671969176907690737691))).map Grid.toRows)
private def box5674_8_gram130_run0 : Option (Grid 12) := box5674_8_gram130_run0Rows.map Grid.ofRows
private theorem box5674_8_gram130_run0_eq : (box5674_8_gram128_right.bind (run row5674Orientation.signs 8 0x74b87490b430b073b062439140917031b79671969176907690737691)) = box5674_8_gram130_run0 := by decide +kernel

private def box5674_8_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram130_run0.bind (run row5674Orientation.signs 6 0x74b87490b430b073b0624391))).map Grid.toRows)
private def box5674_8_gram130_run8 : Option (Grid 12) := box5674_8_gram130_run8Rows.map Grid.ofRows
private theorem box5674_8_gram130_run8_eq : (box5674_8_gram130_run0.bind (run row5674Orientation.signs 6 0x74b87490b430b073b0624391)) = box5674_8_gram130_run8 := by decide +kernel

private theorem box5674_8_gram130_run : box5674_8_gram128_right.bind (run row5674Orientation.signs 14 0x74b87490b430b073b062439140917031b79671969176907690737691) = box5674_8_gram130_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x74b87490b430b073b062439140917031b79671969176907690737691 box5674_8_gram130_run0_eq (box5674_8_gram130_run8_eq)

def box5674_8_gram130 : Tree 12 := .close 14 0x74b87490b430b073b062439140917031b79671969176907690737691
private theorem box5674_8_gram130_checked : box5674_8_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram130_run (by decide +kernel)

def box5674_8_gram128 : Tree 12 := .split 19 0x506265a77590506265a7759095b6b396b93276919321a69771967693b2939073906391329321 7 9 (-45341255885944) box5674_8_gram129 box5674_8_gram130
private theorem box5674_8_gram128_checked : box5674_8_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram127_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram128_run box5674_8_gram128_left_eq box5674_8_gram128_right_eq box5674_8_gram129_checked box5674_8_gram130_checked

private def box5674_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram127_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_8_gram131_run0 : Option (Grid 12) := box5674_8_gram131_run0Rows.map Grid.ofRows
private theorem box5674_8_gram131_run0_eq : (box5674_8_gram127_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_8_gram131_run0 := by decide +kernel

private theorem box5674_8_gram131_run : box5674_8_gram127_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_8_gram131_run0 :=
  box5674_8_gram131_run0_eq

private def box5674_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram131_run0 0 0 3 9 (-97246511579818) false).map Grid.toRows)
private def box5674_8_gram131_left : Option (Grid 12) := box5674_8_gram131_leftRows.map Grid.ofRows
private theorem box5674_8_gram131_left_eq : splitChild? row5674Orientation.signs box5674_8_gram131_run0 0 0 3 9 (-97246511579818) false = box5674_8_gram131_left := by decide +kernel

private def box5674_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram131_run0 0 0 3 9 (-97246511579818) true).map Grid.toRows)
private def box5674_8_gram131_right : Option (Grid 12) := box5674_8_gram131_rightRows.map Grid.ofRows
private theorem box5674_8_gram131_right_eq : splitChild? row5674Orientation.signs box5674_8_gram131_run0 0 0 3 9 (-97246511579818) true = box5674_8_gram131_right := by decide +kernel

private def box5674_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram131_left.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062b9324091b7967693b2939063b9324391))).map Grid.toRows)
private def box5674_8_gram132_run0 : Option (Grid 12) := box5674_8_gram132_run0Rows.map Grid.ofRows
private theorem box5674_8_gram132_run0_eq : (box5674_8_gram131_left.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062b9324091b7967693b2939063b9324391)) = box5674_8_gram132_run0 := by decide +kernel

private def box5674_8_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram132_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062))).map Grid.toRows)
private def box5674_8_gram132_run8 : Option (Grid 12) := box5674_8_gram132_run8Rows.map Grid.ofRows
private theorem box5674_8_gram132_run8_eq : (box5674_8_gram132_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062)) = box5674_8_gram132_run8 := by decide +kernel

private def box5674_8_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram132_run8.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932))).map Grid.toRows)
private def box5674_8_gram132_run16 : Option (Grid 12) := box5674_8_gram132_run16Rows.map Grid.ofRows
private theorem box5674_8_gram132_run16_eq : (box5674_8_gram132_run8.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b062b932)) = box5674_8_gram132_run16 := by decide +kernel

private theorem box5674_8_gram132_run : box5674_8_gram131_left.bind (run row5674Orientation.signs 24 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062b9324091b7967693b2939063b9324391) = box5674_8_gram132_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062b9324091b7967693b2939063b9324391 box5674_8_gram132_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062 box5674_8_gram132_run8_eq (box5674_8_gram132_run16_eq))

def box5674_8_gram132 : Tree 12 := .close 24 0x90414097907474b8b430b396b062b932b291b031b1947490b430b396b162b062b9324091b7967693b2939063b9324391
private theorem box5674_8_gram132_checked : box5674_8_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram132_run (by decide +kernel)

private def box5674_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram131_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263))).map Grid.toRows)
private def box5674_8_gram133_run0 : Option (Grid 12) := box5674_8_gram133_run0Rows.map Grid.ofRows
private theorem box5674_8_gram133_run0_eq : (box5674_8_gram131_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263)) = box5674_8_gram133_run0 := by decide +kernel

private def box5674_8_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram133_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062))).map Grid.toRows)
private def box5674_8_gram133_run8 : Option (Grid 12) := box5674_8_gram133_run8Rows.map Grid.ofRows
private theorem box5674_8_gram133_run8_eq : (box5674_8_gram133_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062)) = box5674_8_gram133_run8 := by decide +kernel

private def box5674_8_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram133_run8.bind (run row5674Orientation.signs 2 0x60526032))).map Grid.toRows)
private def box5674_8_gram133_run16 : Option (Grid 12) := box5674_8_gram133_run16Rows.map Grid.ofRows
private theorem box5674_8_gram133_run16_eq : (box5674_8_gram133_run8.bind (run row5674Orientation.signs 2 0x60526032)) = box5674_8_gram133_run16 := by decide +kernel

private theorem box5674_8_gram133_run : box5674_8_gram131_right.bind (run row5674Orientation.signs 18 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263) = box5674_8_gram133_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263 box5674_8_gram133_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x6052603265b03210509795b3906353b2b0625062 box5674_8_gram133_run8_eq (box5674_8_gram133_run16_eq))

def box5674_8_gram133 : Tree 12 := .close 18 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263
private theorem box5674_8_gram133_checked : box5674_8_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram133_run (by decide +kernel)

def box5674_8_gram131 : Tree 12 := .split 1 0x9321 3 9 (-97246511579818) box5674_8_gram132 box5674_8_gram133
private theorem box5674_8_gram131_checked : box5674_8_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram131_run box5674_8_gram131_left_eq box5674_8_gram131_right_eq box5674_8_gram132_checked box5674_8_gram133_checked

def box5674_8_gram127 : Tree 12 := .split 0 0x0 1 9 (71597415945018) box5674_8_gram128 box5674_8_gram131
private theorem box5674_8_gram127_checked : box5674_8_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram127_run box5674_8_gram127_left_eq box5674_8_gram127_right_eq box5674_8_gram128_checked box5674_8_gram131_checked

def box5674_8_gram117 : Tree 12 := .split 15 0x603232102130532032102130321021303210506260322130321021303296 7 9 (-68451477373796) box5674_8_gram118 box5674_8_gram127
theorem box5674_8_gram117_checked : box5674_8_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram117_run box5674_8_gram117_left_eq box5674_8_gram117_right_eq box5674_8_gram118_checked box5674_8_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
