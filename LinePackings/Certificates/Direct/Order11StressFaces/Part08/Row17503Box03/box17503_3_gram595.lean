module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram595_run : box17503_3_gram594_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram594_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram594_left

private def box17503_3_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram594_left 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram595_left : Option (Grid 11) := box17503_3_gram595_leftRows.map Grid.ofRows
private theorem box17503_3_gram595_left_eq : splitChild? row17503Orientation.signs box17503_3_gram594_left 0 0 8 10 (-118754469714583) false = box17503_3_gram595_left := by decide +kernel

private def box17503_3_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram594_left 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram595_right : Option (Grid 11) := box17503_3_gram595_rightRows.map Grid.ofRows
private theorem box17503_3_gram595_right_eq : splitChild? row17503Orientation.signs box17503_3_gram594_left 0 0 8 10 (-118754469714583) true = box17503_3_gram595_right := by decide +kernel

private def box17503_3_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram595_left.bind (run row17503Orientation.signs 4 0x51a482a5a28591a4))).map Grid.toRows)
private def box17503_3_gram596_run0 : Option (Grid 11) := box17503_3_gram596_run0Rows.map Grid.ofRows
private theorem box17503_3_gram596_run0_eq : (box17503_3_gram595_left.bind (run row17503Orientation.signs 4 0x51a482a5a28591a4)) = box17503_3_gram596_run0 := by decide +kernel

private theorem box17503_3_gram596_run : box17503_3_gram595_left.bind (run row17503Orientation.signs 4 0x51a482a5a28591a4) = box17503_3_gram596_run0 :=
  box17503_3_gram596_run0_eq

private def box17503_3_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram596_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram596_left : Option (Grid 11) := box17503_3_gram596_leftRows.map Grid.ofRows
private theorem box17503_3_gram596_left_eq : splitChild? row17503Orientation.signs box17503_3_gram596_run0 0 0 1 8 (121256414159129) false = box17503_3_gram596_left := by decide +kernel

private def box17503_3_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram596_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram596_right : Option (Grid 11) := box17503_3_gram596_rightRows.map Grid.ofRows
private theorem box17503_3_gram596_right_eq : splitChild? row17503Orientation.signs box17503_3_gram596_run0 0 0 1 8 (121256414159129) true = box17503_3_gram596_right := by decide +kernel

private def box17503_3_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram596_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031))).map Grid.toRows)
private def box17503_3_gram597_run0 : Option (Grid 11) := box17503_3_gram597_run0Rows.map Grid.ofRows
private theorem box17503_3_gram597_run0_eq : (box17503_3_gram596_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031)) = box17503_3_gram597_run0 := by decide +kernel

private theorem box17503_3_gram597_run : box17503_3_gram596_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031) = box17503_3_gram597_run0 :=
  box17503_3_gram597_run0_eq

private def box17503_3_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram597_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram597_left : Option (Grid 11) := box17503_3_gram597_leftRows.map Grid.ofRows
private theorem box17503_3_gram597_left_eq : splitChild? row17503Orientation.signs box17503_3_gram597_run0 0 0 1 10 (157345831954457) false = box17503_3_gram597_left := by decide +kernel

private def box17503_3_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram597_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram597_right : Option (Grid 11) := box17503_3_gram597_rightRows.map Grid.ofRows
private theorem box17503_3_gram597_right_eq : splitChild? row17503Orientation.signs box17503_3_gram597_run0 0 0 1 10 (157345831954457) true = box17503_3_gram597_right := by decide +kernel

private def box17503_3_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram597_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a371))).map Grid.toRows)
private def box17503_3_gram598_run0 : Option (Grid 11) := box17503_3_gram598_run0Rows.map Grid.ofRows
private theorem box17503_3_gram598_run0_eq : (box17503_3_gram597_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a371)) = box17503_3_gram598_run0 := by decide +kernel

private theorem box17503_3_gram598_run : box17503_3_gram597_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a371) = box17503_3_gram598_run0 :=
  box17503_3_gram598_run0_eq

private def box17503_3_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram598_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram598_left : Option (Grid 11) := box17503_3_gram598_leftRows.map Grid.ofRows
private theorem box17503_3_gram598_left_eq : splitChild? row17503Orientation.signs box17503_3_gram598_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram598_left := by decide +kernel

private def box17503_3_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram598_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram598_right : Option (Grid 11) := box17503_3_gram598_rightRows.map Grid.ofRows
private theorem box17503_3_gram598_right_eq : splitChild? row17503Orientation.signs box17503_3_gram598_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram598_right := by decide +kernel

private def box17503_3_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram598_left.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a9819381218053a891a850a882a5a381a081))).map Grid.toRows)
private def box17503_3_gram599_run0 : Option (Grid 11) := box17503_3_gram599_run0Rows.map Grid.ofRows
private theorem box17503_3_gram599_run0_eq : (box17503_3_gram598_left.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a9819381218053a891a850a882a5a381a081)) = box17503_3_gram599_run0 := by decide +kernel

private def box17503_3_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram599_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a981))).map Grid.toRows)
private def box17503_3_gram599_run8 : Option (Grid 11) := box17503_3_gram599_run8Rows.map Grid.ofRows
private theorem box17503_3_gram599_run8_eq : (box17503_3_gram599_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a981)) = box17503_3_gram599_run8 := by decide +kernel

private def box17503_3_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram599_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381))).map Grid.toRows)
private def box17503_3_gram599_run16 : Option (Grid 11) := box17503_3_gram599_run16Rows.map Grid.ofRows
private theorem box17503_3_gram599_run16_eq : (box17503_3_gram599_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381)) = box17503_3_gram599_run16 := by decide +kernel

private def box17503_3_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram599_run16.bind (run row17503Orientation.signs 6 0xa932a2919381a941a3219180))).map Grid.toRows)
private def box17503_3_gram599_run24 : Option (Grid 11) := box17503_3_gram599_run24Rows.map Grid.ofRows
private theorem box17503_3_gram599_run24_eq : (box17503_3_gram599_run16.bind (run row17503Orientation.signs 6 0xa932a2919381a941a3219180)) = box17503_3_gram599_run24 := by decide +kernel

private theorem box17503_3_gram599_run : box17503_3_gram598_left.bind (run row17503Orientation.signs 30 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a9819381218053a891a850a882a5a381a081) = box17503_3_gram599_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a9819381218053a891a850a882a5a381a081 box17503_3_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a981 box17503_3_gram599_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381 box17503_3_gram599_run16_eq (box17503_3_gram599_run24_eq)))

def box17503_3_gram599 : Tree 11 := .close 30 0xa932a2919381a941a32191802130321032a921a9a2859052a9819381928190818231321091a4954392a1a9819381218053a891a850a882a5a381a081
private theorem box17503_3_gram599_checked : box17503_3_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram598_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram599_run (by decide +kernel)

private def box17503_3_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram598_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram600_run0 : Option (Grid 11) := box17503_3_gram600_run0Rows.map Grid.ofRows
private theorem box17503_3_gram600_run0_eq : (box17503_3_gram598_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram600_run0 := by decide +kernel

private theorem box17503_3_gram600_run : box17503_3_gram598_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram600_run0 :=
  box17503_3_gram600_run0_eq

private def box17503_3_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram600_run0 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram600_left : Option (Grid 11) := box17503_3_gram600_leftRows.map Grid.ofRows
private theorem box17503_3_gram600_left_eq : splitChild? row17503Orientation.signs box17503_3_gram600_run0 0 0 1 8 (108809617486595) false = box17503_3_gram600_left := by decide +kernel

private def box17503_3_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram600_run0 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram600_right : Option (Grid 11) := box17503_3_gram600_rightRows.map Grid.ofRows
private theorem box17503_3_gram600_right_eq : splitChild? row17503Orientation.signs box17503_3_gram600_run0 0 0 1 8 (108809617486595) true = box17503_3_gram600_right := by decide +kernel

private def box17503_3_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram600_left.bind (run row17503Orientation.signs 8 0x409890529281408182a095802180a25050a884a192a1a981a081908180312180))).map Grid.toRows)
private def box17503_3_gram601_run0 : Option (Grid 11) := box17503_3_gram601_run0Rows.map Grid.ofRows
private theorem box17503_3_gram601_run0_eq : (box17503_3_gram600_left.bind (run row17503Orientation.signs 8 0x409890529281408182a095802180a25050a884a192a1a981a081908180312180)) = box17503_3_gram601_run0 := by decide +kernel

private def box17503_3_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram601_run0.bind (run row17503Orientation.signs 8 0x409890529281408182a095802180a250))).map Grid.toRows)
private def box17503_3_gram601_run8 : Option (Grid 11) := box17503_3_gram601_run8Rows.map Grid.ofRows
private theorem box17503_3_gram601_run8_eq : (box17503_3_gram601_run0.bind (run row17503Orientation.signs 8 0x409890529281408182a095802180a250)) = box17503_3_gram601_run8 := by decide +kernel

private theorem box17503_3_gram601_run : box17503_3_gram600_left.bind (run row17503Orientation.signs 16 0x409890529281408182a095802180a25050a884a192a1a981a081908180312180) = box17503_3_gram601_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890529281408182a095802180a25050a884a192a1a981a081908180312180 box17503_3_gram601_run0_eq (box17503_3_gram601_run8_eq)

def box17503_3_gram601 : Tree 11 := .close 16 0x409890529281408182a095802180a25050a884a192a1a981a081908180312180
private theorem box17503_3_gram601_checked : box17503_3_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram600_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram601_run (by decide +kernel)

private def box17503_3_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram600_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250215091a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram602_run0 : Option (Grid 11) := box17503_3_gram602_run0Rows.map Grid.ofRows
private theorem box17503_3_gram602_run0_eq : (box17503_3_gram600_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250215091a851a850a884a1a381a0818031)) = box17503_3_gram602_run0 := by decide +kernel

private def box17503_3_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram602_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250))).map Grid.toRows)
private def box17503_3_gram602_run8 : Option (Grid 11) := box17503_3_gram602_run8Rows.map Grid.ofRows
private theorem box17503_3_gram602_run8_eq : (box17503_3_gram602_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250)) = box17503_3_gram602_run8 := by decide +kernel

private def box17503_3_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram602_run8.bind (run row17503Orientation.signs 6 0x321032a921a9a985a28591a4))).map Grid.toRows)
private def box17503_3_gram602_run16 : Option (Grid 11) := box17503_3_gram602_run16Rows.map Grid.ofRows
private theorem box17503_3_gram602_run16_eq : (box17503_3_gram602_run8.bind (run row17503Orientation.signs 6 0x321032a921a9a985a28591a4)) = box17503_3_gram602_run16 := by decide +kernel

private theorem box17503_3_gram602_run : box17503_3_gram600_right.bind (run row17503Orientation.signs 22 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250215091a851a850a884a1a381a0818031) = box17503_3_gram602_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250215091a851a850a884a1a381a0818031 box17503_3_gram602_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250 box17503_3_gram602_run8_eq (box17503_3_gram602_run16_eq))

def box17503_3_gram602 : Tree 11 := .close 22 0x321032a921a9a985a28591a4a943954354a19381438182a02180a250215091a851a850a884a1a381a0818031
private theorem box17503_3_gram602_checked : box17503_3_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram600_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram602_run (by decide +kernel)

def box17503_3_gram600 : Tree 11 := .split 1 0x91a8 1 8 (108809617486595) box17503_3_gram601 box17503_3_gram602
private theorem box17503_3_gram600_checked : box17503_3_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram598_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram600_run box17503_3_gram600_left_eq box17503_3_gram600_right_eq box17503_3_gram601_checked box17503_3_gram602_checked

def box17503_3_gram598 : Tree 11 := .split 7 0x504354a1438153a851a884a1a371 8 10 (-131618257127875) box17503_3_gram599 box17503_3_gram600
private theorem box17503_3_gram598_checked : box17503_3_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram597_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram598_run box17503_3_gram598_left_eq box17503_3_gram598_right_eq box17503_3_gram599_checked box17503_3_gram600_checked

private def box17503_3_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram597_right.bind (run row17503Orientation.signs 8 0xa981938191a4a98153a891a4504354a1a9814381a37153a891a891a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram603_run0 : Option (Grid 11) := box17503_3_gram603_run0Rows.map Grid.ofRows
private theorem box17503_3_gram603_run0_eq : (box17503_3_gram597_right.bind (run row17503Orientation.signs 8 0xa981938191a4a98153a891a4504354a1a9814381a37153a891a891a4718387a184a1a981a381a081)) = box17503_3_gram603_run0 := by decide +kernel

private def box17503_3_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram603_run0.bind (run row17503Orientation.signs 8 0xa981938191a4a98153a891a4504354a1a9814381a37153a8))).map Grid.toRows)
private def box17503_3_gram603_run8 : Option (Grid 11) := box17503_3_gram603_run8Rows.map Grid.ofRows
private theorem box17503_3_gram603_run8_eq : (box17503_3_gram603_run0.bind (run row17503Orientation.signs 8 0xa981938191a4a98153a891a4504354a1a9814381a37153a8)) = box17503_3_gram603_run8 := by decide +kernel

private def box17503_3_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram603_run8.bind (run row17503Orientation.signs 4 0xa981938191a4a981))).map Grid.toRows)
private def box17503_3_gram603_run16 : Option (Grid 11) := box17503_3_gram603_run16Rows.map Grid.ofRows
private theorem box17503_3_gram603_run16_eq : (box17503_3_gram603_run8.bind (run row17503Orientation.signs 4 0xa981938191a4a981)) = box17503_3_gram603_run16 := by decide +kernel

private theorem box17503_3_gram603_run : box17503_3_gram597_right.bind (run row17503Orientation.signs 20 0xa981938191a4a98153a891a4504354a1a9814381a37153a891a891a4718387a184a1a981a381a081) = box17503_3_gram603_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa981938191a4a98153a891a4504354a1a9814381a37153a891a891a4718387a184a1a981a381a081 box17503_3_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa981938191a4a98153a891a4504354a1a9814381a37153a8 box17503_3_gram603_run8_eq (box17503_3_gram603_run16_eq))

private def box17503_3_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram603_run16 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram603_left : Option (Grid 11) := box17503_3_gram603_leftRows.map Grid.ofRows
private theorem box17503_3_gram603_left_eq : splitChild? row17503Orientation.signs box17503_3_gram603_run16 0 0 8 10 (-131618257127875) false = box17503_3_gram603_left := by decide +kernel

private def box17503_3_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram603_run16 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram603_right : Option (Grid 11) := box17503_3_gram603_rightRows.map Grid.ofRows
private theorem box17503_3_gram603_right_eq : splitChild? row17503Orientation.signs box17503_3_gram603_run16 0 0 8 10 (-131618257127875) true = box17503_3_gram603_right := by decide +kernel

private def box17503_3_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram603_left.bind (run row17503Orientation.signs 8 0x321032a921a9a285a94182313210218091a882a5))).map Grid.toRows)
private def box17503_3_gram604_run0 : Option (Grid 11) := box17503_3_gram604_run0Rows.map Grid.ofRows
private theorem box17503_3_gram604_run0_eq : (box17503_3_gram603_left.bind (run row17503Orientation.signs 8 0x321032a921a9a285a94182313210218091a882a5)) = box17503_3_gram604_run0 := by decide +kernel

private def box17503_3_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram604_run0.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram604_run8 : Option (Grid 11) := box17503_3_gram604_run8Rows.map Grid.ofRows
private theorem box17503_3_gram604_run8_eq : (box17503_3_gram604_run0.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram604_run8 := by decide +kernel

private theorem box17503_3_gram604_run : box17503_3_gram603_left.bind (run row17503Orientation.signs 10 0x321032a921a9a285a94182313210218091a882a5) = box17503_3_gram604_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321032a921a9a285a94182313210218091a882a5 box17503_3_gram604_run0_eq (box17503_3_gram604_run8_eq)

def box17503_3_gram604 : Tree 11 := .close 10 0x321032a921a9a285a94182313210218091a882a5
private theorem box17503_3_gram604_checked : box17503_3_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram604_run (by decide +kernel)

private def box17503_3_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram603_right.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a8519895a3a381))).map Grid.toRows)
private def box17503_3_gram605_run0 : Option (Grid 11) := box17503_3_gram605_run0Rows.map Grid.ofRows
private theorem box17503_3_gram605_run0_eq : (box17503_3_gram603_right.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a8519895a3a381)) = box17503_3_gram605_run0 := by decide +kernel

private def box17503_3_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_3_gram605_run8 : Option (Grid 11) := box17503_3_gram605_run8Rows.map Grid.ofRows
private theorem box17503_3_gram605_run8_eq : (box17503_3_gram605_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a151989543)) = box17503_3_gram605_run8 := by decide +kernel

private def box17503_3_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a1))).map Grid.toRows)
private def box17503_3_gram605_run16 : Option (Grid 11) := box17503_3_gram605_run16Rows.map Grid.ofRows
private theorem box17503_3_gram605_run16_eq : (box17503_3_gram605_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a1)) = box17503_3_gram605_run16 := by decide +kernel

private def box17503_3_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a19381))).map Grid.toRows)
private def box17503_3_gram605_run24 : Option (Grid 11) := box17503_3_gram605_run24Rows.map Grid.ofRows
private theorem box17503_3_gram605_run24_eq : (box17503_3_gram605_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a19381)) = box17503_3_gram605_run24 := by decide +kernel

private def box17503_3_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run24.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1))).map Grid.toRows)
private def box17503_3_gram605_run32 : Option (Grid 11) := box17503_3_gram605_run32Rows.map Grid.ofRows
private theorem box17503_3_gram605_run32_eq : (box17503_3_gram605_run24.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1)) = box17503_3_gram605_run32 := by decide +kernel

private def box17503_3_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run32.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4))).map Grid.toRows)
private def box17503_3_gram605_run40 : Option (Grid 11) := box17503_3_gram605_run40Rows.map Grid.ofRows
private theorem box17503_3_gram605_run40_eq : (box17503_3_gram605_run32.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4)) = box17503_3_gram605_run40 := by decide +kernel

private def box17503_3_gram605_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run40.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a49052))).map Grid.toRows)
private def box17503_3_gram605_run48 : Option (Grid 11) := box17503_3_gram605_run48Rows.map Grid.ofRows
private theorem box17503_3_gram605_run48_eq : (box17503_3_gram605_run40.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a9419180215095a850a85198a09891a49052)) = box17503_3_gram605_run48 := by decide +kernel

private def box17503_3_gram605_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram605_run48.bind (run row17503Orientation.signs 7 0x3190931091a4905292a19381a941))).map Grid.toRows)
private def box17503_3_gram605_run56 : Option (Grid 11) := box17503_3_gram605_run56Rows.map Grid.ofRows
private theorem box17503_3_gram605_run56_eq : (box17503_3_gram605_run48.bind (run row17503Orientation.signs 7 0x3190931091a4905292a19381a941)) = box17503_3_gram605_run56 := by decide +kernel

private theorem box17503_3_gram605_run : box17503_3_gram603_right.bind (run row17503Orientation.signs 63 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a8519895a3a381) = box17503_3_gram605_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a8519895a3a381 box17503_3_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a151989543 box17503_3_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a1 box17503_3_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a19381 box17503_3_gram605_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1 box17503_3_gram605_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4 box17503_3_gram605_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x3190931091a4905292a19381a9419180215095a850a85198a09891a49052 box17503_3_gram605_run48_eq (box17503_3_gram605_run56_eq)))))))

def box17503_3_gram605 : Tree 11 := .close 63 0x3190931091a4905292a19381a9419180215095a850a85198a09891a4905292a1a981908195a891a850a8a98591a4954354a1a9815198a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a8519895a3a381
private theorem box17503_3_gram605_checked : box17503_3_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram605_run (by decide +kernel)

def box17503_3_gram603 : Tree 11 := .split 20 0xa981938191a4a98153a891a4504354a1a9814381a37153a891a891a4718387a184a1a981a381a081 8 10 (-131618257127875) box17503_3_gram604 box17503_3_gram605
private theorem box17503_3_gram603_checked : box17503_3_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram597_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram603_run box17503_3_gram603_left_eq box17503_3_gram603_right_eq box17503_3_gram604_checked box17503_3_gram605_checked

def box17503_3_gram597 : Tree 11 := .split 6 0x4081903191a4a98193818031 1 10 (157345831954457) box17503_3_gram598 box17503_3_gram603
private theorem box17503_3_gram597_checked : box17503_3_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram596_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram597_run box17503_3_gram597_left_eq box17503_3_gram597_right_eq box17503_3_gram598_checked box17503_3_gram603_checked

private def box17503_3_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram596_right.bind (run row17503Orientation.signs 8 0x74519031519891a495a354a19381a371a94175a853a891a8519891a4718387a1a981a381a0818031))).map Grid.toRows)
private def box17503_3_gram606_run0 : Option (Grid 11) := box17503_3_gram606_run0Rows.map Grid.ofRows
private theorem box17503_3_gram606_run0_eq : (box17503_3_gram596_right.bind (run row17503Orientation.signs 8 0x74519031519891a495a354a19381a371a94175a853a891a8519891a4718387a1a981a381a0818031)) = box17503_3_gram606_run0 := by decide +kernel

private def box17503_3_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram606_run0.bind (run row17503Orientation.signs 8 0x74519031519891a495a354a19381a371a94175a853a891a8))).map Grid.toRows)
private def box17503_3_gram606_run8 : Option (Grid 11) := box17503_3_gram606_run8Rows.map Grid.ofRows
private theorem box17503_3_gram606_run8_eq : (box17503_3_gram606_run0.bind (run row17503Orientation.signs 8 0x74519031519891a495a354a19381a371a94175a853a891a8)) = box17503_3_gram606_run8 := by decide +kernel

private def box17503_3_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram606_run8.bind (run row17503Orientation.signs 4 0x74519031519891a4))).map Grid.toRows)
private def box17503_3_gram606_run16 : Option (Grid 11) := box17503_3_gram606_run16Rows.map Grid.ofRows
private theorem box17503_3_gram606_run16_eq : (box17503_3_gram606_run8.bind (run row17503Orientation.signs 4 0x74519031519891a4)) = box17503_3_gram606_run16 := by decide +kernel

private theorem box17503_3_gram606_run : box17503_3_gram596_right.bind (run row17503Orientation.signs 20 0x74519031519891a495a354a19381a371a94175a853a891a8519891a4718387a1a981a381a0818031) = box17503_3_gram606_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x74519031519891a495a354a19381a371a94175a853a891a8519891a4718387a1a981a381a0818031 box17503_3_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x74519031519891a495a354a19381a371a94175a853a891a8 box17503_3_gram606_run8_eq (box17503_3_gram606_run16_eq))

private def box17503_3_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram606_run16 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram606_left : Option (Grid 11) := box17503_3_gram606_leftRows.map Grid.ofRows
private theorem box17503_3_gram606_left_eq : splitChild? row17503Orientation.signs box17503_3_gram606_run16 0 0 1 10 (157345831954457) false = box17503_3_gram606_left := by decide +kernel

private def box17503_3_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram606_run16 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram606_right : Option (Grid 11) := box17503_3_gram606_rightRows.map Grid.ofRows
private theorem box17503_3_gram606_right_eq : splitChild? row17503Orientation.signs box17503_3_gram606_run16 0 0 1 10 (157345831954457) true = box17503_3_gram606_right := by decide +kernel

private def box17503_3_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram606_left.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a3718387a175a184a174a154a140a1a371a941))).map Grid.toRows)
private def box17503_3_gram607_run0 : Option (Grid 11) := box17503_3_gram607_run0Rows.map Grid.ofRows
private theorem box17503_3_gram607_run0_eq : (box17503_3_gram606_left.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a3718387a175a184a174a154a140a1a371a941)) = box17503_3_gram607_run0 := by decide +kernel

private def box17503_3_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a37183))).map Grid.toRows)
private def box17503_3_gram607_run8 : Option (Grid 11) := box17503_3_gram607_run8Rows.map Grid.ofRows
private theorem box17503_3_gram607_run8_eq : (box17503_3_gram607_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a37183)) = box17503_3_gram607_run8 := by decide +kernel

private def box17503_3_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a184919781938143817251))).map Grid.toRows)
private def box17503_3_gram607_run16 : Option (Grid 11) := box17503_3_gram607_run16Rows.map Grid.ofRows
private theorem box17503_3_gram607_run16_eq : (box17503_3_gram607_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a184919781938143817251)) = box17503_3_gram607_run16 := by decide +kernel

private def box17503_3_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a1))).map Grid.toRows)
private def box17503_3_gram607_run24 : Option (Grid 11) := box17503_3_gram607_run24Rows.map Grid.ofRows
private theorem box17503_3_gram607_run24_eq : (box17503_3_gram607_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a1)) = box17503_3_gram607_run24 := by decide +kernel

private def box17503_3_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671))).map Grid.toRows)
private def box17503_3_gram607_run32 : Option (Grid 11) := box17503_3_gram607_run32Rows.map Grid.ofRows
private theorem box17503_3_gram607_run32_eq : (box17503_3_gram607_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671)) = box17503_3_gram607_run32 := by decide +kernel

private def box17503_3_gram607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run32.bind (run row17503Orientation.signs 8 0x421040962176907661944253615260526571725164809180))).map Grid.toRows)
private def box17503_3_gram607_run40 : Option (Grid 11) := box17503_3_gram607_run40Rows.map Grid.ofRows
private theorem box17503_3_gram607_run40_eq : (box17503_3_gram607_run32.bind (run row17503Orientation.signs 8 0x421040962176907661944253615260526571725164809180)) = box17503_3_gram607_run40 := by decide +kernel

private def box17503_3_gram607_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram607_run40.bind (run row17503Orientation.signs 4 0x4210409621769076))).map Grid.toRows)
private def box17503_3_gram607_run48 : Option (Grid 11) := box17503_3_gram607_run48Rows.map Grid.ofRows
private theorem box17503_3_gram607_run48_eq : (box17503_3_gram607_run40.bind (run row17503Orientation.signs 4 0x4210409621769076)) = box17503_3_gram607_run48 := by decide +kernel

private theorem box17503_3_gram607_run : box17503_3_gram606_left.bind (run row17503Orientation.signs 52 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a3718387a175a184a174a154a140a1a371a941) = box17503_3_gram607_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a3718387a175a184a174a154a140a1a371a941 box17503_3_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a37183 box17503_3_gram607_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a184919781938143817251 box17503_3_gram607_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a1 box17503_3_gram607_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671 box17503_3_gram607_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x421040962176907661944253615260526571725164809180 box17503_3_gram607_run40_eq (box17503_3_gram607_run48_eq))))))

def box17503_3_gram607 : Tree 11 := .close 52 0x42104096217690766194425361526052657172516480918061205098729661949052605290818671657164a7927661949543504397a175a174a154a192a1849197819381438172514251703153a8519864a791a495a3718387a175a184a174a154a140a1a371a941
private theorem box17503_3_gram607_checked : box17503_3_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram606_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram607_run (by decide +kernel)

private def box17503_3_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram606_right.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183605287a184a150a140a1a981a081a371))).map Grid.toRows)
private def box17503_3_gram608_run0 : Option (Grid 11) := box17503_3_gram608_run0Rows.map Grid.ofRows
private theorem box17503_3_gram608_run0_eq : (box17503_3_gram606_right.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183605287a184a150a140a1a981a081a371)) = box17503_3_gram608_run0 := by decide +kernel

private def box17503_3_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram608_run0.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183))).map Grid.toRows)
private def box17503_3_gram608_run8 : Option (Grid 11) := box17503_3_gram608_run8Rows.map Grid.ofRows
private theorem box17503_3_gram608_run8_eq : (box17503_3_gram608_run0.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183)) = box17503_3_gram608_run8 := by decide +kernel

private def box17503_3_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram608_run8.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a9))).map Grid.toRows)
private def box17503_3_gram608_run16 : Option (Grid 11) := box17503_3_gram608_run16Rows.map Grid.ofRows
private theorem box17503_3_gram608_run16_eq : (box17503_3_gram608_run8.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a9)) = box17503_3_gram608_run16 := by decide +kernel

private def box17503_3_gram608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram608_run16.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a1))).map Grid.toRows)
private def box17503_3_gram608_run24 : Option (Grid 11) := box17503_3_gram608_run24Rows.map Grid.ofRows
private theorem box17503_3_gram608_run24_eq : (box17503_3_gram608_run16.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a1)) = box17503_3_gram608_run24 := by decide +kernel

private def box17503_3_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram608_run24.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a697))).map Grid.toRows)
private def box17503_3_gram608_run32 : Option (Grid 11) := box17503_3_gram608_run32Rows.map Grid.ofRows
private theorem box17503_3_gram608_run32_eq : (box17503_3_gram608_run24.bind (run row17503Orientation.signs 8 0x607370926092976290526052908165719271726172512130612063a95198a697)) = box17503_3_gram608_run32 := by decide +kernel

private def box17503_3_gram608_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram608_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605290816571))).map Grid.toRows)
private def box17503_3_gram608_run40 : Option (Grid 11) := box17503_3_gram608_run40Rows.map Grid.ofRows
private theorem box17503_3_gram608_run40_eq : (box17503_3_gram608_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605290816571)) = box17503_3_gram608_run40 := by decide +kernel

private theorem box17503_3_gram608_run : box17503_3_gram606_right.bind (run row17503Orientation.signs 48 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183605287a184a150a140a1a981a081a371) = box17503_3_gram608_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183605287a184a150a140a1a981a081a371 box17503_3_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183 box17503_3_gram608_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a9 box17503_3_gram608_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a1 box17503_3_gram608_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x607370926092976290526052908165719271726172512130612063a95198a697 box17503_3_gram608_run32_eq (box17503_3_gram608_run40_eq)))))

def box17503_3_gram608 : Tree 11 := .close 48 0x607370926092976290526052908165719271726172512130612063a95198a6977296329591a4619495a392a3605297a175a197819381a371a9417031648064a953a891a850a8519886a791a495a37183605287a184a150a140a1a981a081a371
private theorem box17503_3_gram608_checked : box17503_3_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram606_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram608_run (by decide +kernel)

def box17503_3_gram606 : Tree 11 := .split 20 0x74519031519891a495a354a19381a371a94175a853a891a8519891a4718387a1a981a381a0818031 1 10 (157345831954457) box17503_3_gram607 box17503_3_gram608
private theorem box17503_3_gram606_checked : box17503_3_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram606_run box17503_3_gram606_left_eq box17503_3_gram606_right_eq box17503_3_gram607_checked box17503_3_gram608_checked

def box17503_3_gram596 : Tree 11 := .split 4 0x51a482a5a28591a4 1 8 (121256414159129) box17503_3_gram597 box17503_3_gram606
private theorem box17503_3_gram596_checked : box17503_3_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram595_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram596_run box17503_3_gram596_left_eq box17503_3_gram596_right_eq box17503_3_gram597_checked box17503_3_gram606_checked

private theorem box17503_3_gram609_run : box17503_3_gram595_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram595_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram595_right

private def box17503_3_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram595_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram609_left : Option (Grid 11) := box17503_3_gram609_leftRows.map Grid.ofRows
private theorem box17503_3_gram609_left_eq : splitChild? row17503Orientation.signs box17503_3_gram595_right 0 0 1 8 (121256414159129) false = box17503_3_gram609_left := by decide +kernel

private def box17503_3_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram595_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram609_right : Option (Grid 11) := box17503_3_gram609_rightRows.map Grid.ofRows
private theorem box17503_3_gram609_right_eq : splitChild? row17503Orientation.signs box17503_3_gram595_right 0 0 1 8 (121256414159129) true = box17503_3_gram609_right := by decide +kernel

private def box17503_3_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram609_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram610_run0 : Option (Grid 11) := box17503_3_gram610_run0Rows.map Grid.ofRows
private theorem box17503_3_gram610_run0_eq : (box17503_3_gram609_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram610_run0 := by decide +kernel

private theorem box17503_3_gram610_run : box17503_3_gram609_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram610_run0 :=
  box17503_3_gram610_run0_eq

private def box17503_3_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram610_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram610_left : Option (Grid 11) := box17503_3_gram610_leftRows.map Grid.ofRows
private theorem box17503_3_gram610_left_eq : splitChild? row17503Orientation.signs box17503_3_gram610_run0 0 0 1 10 (157345831954457) false = box17503_3_gram610_left := by decide +kernel

private def box17503_3_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram610_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram610_right : Option (Grid 11) := box17503_3_gram610_rightRows.map Grid.ofRows
private theorem box17503_3_gram610_right_eq : splitChild? row17503Orientation.signs box17503_3_gram610_run0 0 0 1 10 (157345831954457) true = box17503_3_gram610_right := by decide +kernel

private def box17503_3_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram610_left.bind (run row17503Orientation.signs 3 0xa98191a451a4))).map Grid.toRows)
private def box17503_3_gram611_run0 : Option (Grid 11) := box17503_3_gram611_run0Rows.map Grid.ofRows
private theorem box17503_3_gram611_run0_eq : (box17503_3_gram610_left.bind (run row17503Orientation.signs 3 0xa98191a451a4)) = box17503_3_gram611_run0 := by decide +kernel

private theorem box17503_3_gram611_run : box17503_3_gram610_left.bind (run row17503Orientation.signs 3 0xa98191a451a4) = box17503_3_gram611_run0 :=
  box17503_3_gram611_run0_eq

private def box17503_3_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram611_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram611_left : Option (Grid 11) := box17503_3_gram611_leftRows.map Grid.ofRows
private theorem box17503_3_gram611_left_eq : splitChild? row17503Orientation.signs box17503_3_gram611_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram611_left := by decide +kernel

private def box17503_3_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram611_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram611_right : Option (Grid 11) := box17503_3_gram611_rightRows.map Grid.ofRows
private theorem box17503_3_gram611_right_eq : splitChild? row17503Orientation.signs box17503_3_gram611_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram611_right := by decide +kernel

private def box17503_3_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram611_left.bind (run row17503Orientation.signs 8 0x903191a4605254a19381215053a851a850a882a584a1a381a081))).map Grid.toRows)
private def box17503_3_gram612_run0 : Option (Grid 11) := box17503_3_gram612_run0Rows.map Grid.ofRows
private theorem box17503_3_gram612_run0_eq : (box17503_3_gram611_left.bind (run row17503Orientation.signs 8 0x903191a4605254a19381215053a851a850a882a584a1a381a081)) = box17503_3_gram612_run0 := by decide +kernel

private def box17503_3_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram612_run0.bind (run row17503Orientation.signs 5 0x903191a4605254a19381))).map Grid.toRows)
private def box17503_3_gram612_run8 : Option (Grid 11) := box17503_3_gram612_run8Rows.map Grid.ofRows
private theorem box17503_3_gram612_run8_eq : (box17503_3_gram612_run0.bind (run row17503Orientation.signs 5 0x903191a4605254a19381)) = box17503_3_gram612_run8 := by decide +kernel

private theorem box17503_3_gram612_run : box17503_3_gram611_left.bind (run row17503Orientation.signs 13 0x903191a4605254a19381215053a851a850a882a584a1a381a081) = box17503_3_gram612_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x903191a4605254a19381215053a851a850a882a584a1a381a081 box17503_3_gram612_run0_eq (box17503_3_gram612_run8_eq)

private def box17503_3_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram612_run8 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram612_left : Option (Grid 11) := box17503_3_gram612_leftRows.map Grid.ofRows
private theorem box17503_3_gram612_left_eq : splitChild? row17503Orientation.signs box17503_3_gram612_run8 0 0 1 8 (108809617486595) false = box17503_3_gram612_left := by decide +kernel

private def box17503_3_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram612_run8 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram612_right : Option (Grid 11) := box17503_3_gram612_rightRows.map Grid.ofRows
private theorem box17503_3_gram612_right_eq : splitChild? row17503Orientation.signs box17503_3_gram612_run8 0 0 1 8 (108809617486595) true = box17503_3_gram612_right := by decide +kernel

private def box17503_3_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram612_left.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981a38193814381a0814081a25180312180))).map Grid.toRows)
private def box17503_3_gram613_run0 : Option (Grid 11) := box17503_3_gram613_run0Rows.map Grid.ofRows
private theorem box17503_3_gram613_run0_eq : (box17503_3_gram612_left.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981a38193814381a0814081a25180312180)) = box17503_3_gram613_run0 := by decide +kernel

private def box17503_3_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram613_run0.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981))).map Grid.toRows)
private def box17503_3_gram613_run8 : Option (Grid 11) := box17503_3_gram613_run8Rows.map Grid.ofRows
private theorem box17503_3_gram613_run8_eq : (box17503_3_gram613_run0.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981)) = box17503_3_gram613_run8 := by decide +kernel

private def box17503_3_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram613_run8.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram613_run16 : Option (Grid 11) := box17503_3_gram613_run16Rows.map Grid.ofRows
private theorem box17503_3_gram613_run16_eq : (box17503_3_gram613_run8.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a985)) = box17503_3_gram613_run16 := by decide +kernel

private def box17503_3_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram613_run16.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a0))).map Grid.toRows)
private def box17503_3_gram613_run24 : Option (Grid 11) := box17503_3_gram613_run24Rows.map Grid.ofRows
private theorem box17503_3_gram613_run24_eq : (box17503_3_gram613_run16.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a0)) = box17503_3_gram613_run24 := by decide +kernel

private def box17503_3_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram613_run24.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4))).map Grid.toRows)
private def box17503_3_gram613_run32 : Option (Grid 11) := box17503_3_gram613_run32Rows.map Grid.ofRows
private theorem box17503_3_gram613_run32_eq : (box17503_3_gram613_run24.bind (run row17503Orientation.signs 8 0x219882a721a7729672a5a285928591a4)) = box17503_3_gram613_run32 := by decide +kernel

private theorem box17503_3_gram613_run : box17503_3_gram612_left.bind (run row17503Orientation.signs 40 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981a38193814381a0814081a25180312180) = box17503_3_gram613_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981a38193814381a0814081a25180312180 box17503_3_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981 box17503_3_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a985 box17503_3_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a0 box17503_3_gram613_run24_eq (box17503_3_gram613_run32_eq))))

def box17503_3_gram613 : Tree 11 := .close 40 0x219882a721a7729672a5a285928591a4a943954354a197819381438184a082a091802180a25075a853a851a850a8a9859184908487a39543906284a192a1a981a38193814381a0814081a25180312180
private theorem box17503_3_gram613_checked : box17503_3_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram612_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram613_run (by decide +kernel)

private def box17503_3_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram612_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4938182a02180a250215091a850a8a985a9439543a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram614_run0 : Option (Grid 11) := box17503_3_gram614_run0Rows.map Grid.ofRows
private theorem box17503_3_gram614_run0_eq : (box17503_3_gram612_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4938182a02180a250215091a850a8a985a9439543a38193814381a0818031)) = box17503_3_gram614_run0 := by decide +kernel

private def box17503_3_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram614_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4938182a02180a250215091a850a8))).map Grid.toRows)
private def box17503_3_gram614_run8 : Option (Grid 11) := box17503_3_gram614_run8Rows.map Grid.ofRows
private theorem box17503_3_gram614_run8_eq : (box17503_3_gram614_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4938182a02180a250215091a850a8)) = box17503_3_gram614_run8 := by decide +kernel

private def box17503_3_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram614_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_3_gram614_run16 : Option (Grid 11) := box17503_3_gram614_run16Rows.map Grid.ofRows
private theorem box17503_3_gram614_run16_eq : (box17503_3_gram614_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_3_gram614_run16 := by decide +kernel

private theorem box17503_3_gram614_run : box17503_3_gram612_right.bind (run row17503Orientation.signs 20 0x321032a921a9a28591a4938182a02180a250215091a850a8a985a9439543a38193814381a0818031) = box17503_3_gram614_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a28591a4938182a02180a250215091a850a8a985a9439543a38193814381a0818031 box17503_3_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28591a4938182a02180a250215091a850a8 box17503_3_gram614_run8_eq (box17503_3_gram614_run16_eq))

def box17503_3_gram614 : Tree 11 := .close 20 0x321032a921a9a28591a4938182a02180a250215091a850a8a985a9439543a38193814381a0818031
private theorem box17503_3_gram614_checked : box17503_3_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram612_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram614_run (by decide +kernel)

def box17503_3_gram612 : Tree 11 := .split 13 0x903191a4605254a19381215053a851a850a882a584a1a381a081 1 8 (108809617486595) box17503_3_gram613 box17503_3_gram614
private theorem box17503_3_gram612_checked : box17503_3_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram611_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram612_run box17503_3_gram612_left_eq box17503_3_gram612_right_eq box17503_3_gram613_checked box17503_3_gram614_checked

private def box17503_3_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram611_right.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a251904184a053a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram615_run0 : Option (Grid 11) := box17503_3_gram615_run0Rows.map Grid.ofRows
private theorem box17503_3_gram615_run0_eq : (box17503_3_gram611_right.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a251904184a053a851a850a884a140a1a381a081)) = box17503_3_gram615_run0 := by decide +kernel

private def box17503_3_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram615_run0.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a2519041))).map Grid.toRows)
private def box17503_3_gram615_run8 : Option (Grid 11) := box17503_3_gram615_run8Rows.map Grid.ofRows
private theorem box17503_3_gram615_run8_eq : (box17503_3_gram615_run0.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a2519041)) = box17503_3_gram615_run8 := by decide +kernel

private def box17503_3_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram615_run8.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a2859184))).map Grid.toRows)
private def box17503_3_gram615_run16 : Option (Grid 11) := box17503_3_gram615_run16Rows.map Grid.ofRows
private theorem box17503_3_gram615_run16_eq : (box17503_3_gram615_run8.bind (run row17503Orientation.signs 8 0x809490a29052a0424298a2859285954393814381408184a082a0a2859184)) = box17503_3_gram615_run16 := by decide +kernel

private def box17503_3_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram615_run16.bind (run row17503Orientation.signs 7 0x809490a29052a0424298a2859285))).map Grid.toRows)
private def box17503_3_gram615_run24 : Option (Grid 11) := box17503_3_gram615_run24Rows.map Grid.ofRows
private theorem box17503_3_gram615_run24_eq : (box17503_3_gram615_run16.bind (run row17503Orientation.signs 7 0x809490a29052a0424298a2859285)) = box17503_3_gram615_run24 := by decide +kernel

private theorem box17503_3_gram615_run : box17503_3_gram611_right.bind (run row17503Orientation.signs 31 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a251904184a053a851a850a884a140a1a381a081) = box17503_3_gram615_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a251904184a053a851a850a884a140a1a381a081 box17503_3_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a2519041 box17503_3_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a0424298a2859285954393814381408184a082a0a2859184 box17503_3_gram615_run16_eq (box17503_3_gram615_run24_eq)))

def box17503_3_gram615 : Tree 11 := .close 31 0x809490a29052a0424298a2859285954393814381408184a082a0a28591844081425184a082a054a14081a251904184a053a851a850a884a140a1a381a081
private theorem box17503_3_gram615_checked : box17503_3_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram611_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram615_run (by decide +kernel)

def box17503_3_gram611 : Tree 11 := .split 3 0xa98191a451a4 8 10 (-105890682301291) box17503_3_gram612 box17503_3_gram615
private theorem box17503_3_gram611_checked : box17503_3_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram610_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram611_run box17503_3_gram611_left_eq box17503_3_gram611_right_eq box17503_3_gram612_checked box17503_3_gram615_checked

private def box17503_3_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram610_right.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a981438191a451a4a981a041))).map Grid.toRows)
private def box17503_3_gram616_run0 : Option (Grid 11) := box17503_3_gram616_run0Rows.map Grid.ofRows
private theorem box17503_3_gram616_run0_eq : (box17503_3_gram610_right.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a981438191a451a4a981a041)) = box17503_3_gram616_run0 := by decide +kernel

private def box17503_3_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram616_run0.bind (run row17503Orientation.signs 3 0x903191a4a981))).map Grid.toRows)
private def box17503_3_gram616_run8 : Option (Grid 11) := box17503_3_gram616_run8Rows.map Grid.ofRows
private theorem box17503_3_gram616_run8_eq : (box17503_3_gram616_run0.bind (run row17503Orientation.signs 3 0x903191a4a981)) = box17503_3_gram616_run8 := by decide +kernel

private theorem box17503_3_gram616_run : box17503_3_gram610_right.bind (run row17503Orientation.signs 11 0x903191a4a981938191a4a981438191a451a4a981a041) = box17503_3_gram616_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x903191a4a981938191a4a981438191a451a4a981a041 box17503_3_gram616_run0_eq (box17503_3_gram616_run8_eq)

private def box17503_3_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram616_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram616_left : Option (Grid 11) := box17503_3_gram616_leftRows.map Grid.ofRows
private theorem box17503_3_gram616_left_eq : splitChild? row17503Orientation.signs box17503_3_gram616_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram616_left := by decide +kernel

private def box17503_3_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram616_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram616_right : Option (Grid 11) := box17503_3_gram616_rightRows.map Grid.ofRows
private theorem box17503_3_gram616_right_eq : splitChild? row17503Orientation.signs box17503_3_gram616_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram616_right := by decide +kernel

private def box17503_3_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram616_left.bind (run row17503Orientation.signs 4 0x53a891a884a1a381))).map Grid.toRows)
private def box17503_3_gram617_run0 : Option (Grid 11) := box17503_3_gram617_run0Rows.map Grid.ofRows
private theorem box17503_3_gram617_run0_eq : (box17503_3_gram616_left.bind (run row17503Orientation.signs 4 0x53a891a884a1a381)) = box17503_3_gram617_run0 := by decide +kernel

private theorem box17503_3_gram617_run : box17503_3_gram616_left.bind (run row17503Orientation.signs 4 0x53a891a884a1a381) = box17503_3_gram617_run0 :=
  box17503_3_gram617_run0_eq

private def box17503_3_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram617_run0 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram617_left : Option (Grid 11) := box17503_3_gram617_leftRows.map Grid.ofRows
private theorem box17503_3_gram617_left_eq : splitChild? row17503Orientation.signs box17503_3_gram617_run0 0 0 1 8 (108809617486595) false = box17503_3_gram617_left := by decide +kernel

private def box17503_3_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram617_run0 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram617_right : Option (Grid 11) := box17503_3_gram617_rightRows.map Grid.ofRows
private theorem box17503_3_gram617_right_eq : splitChild? row17503Orientation.signs box17503_3_gram617_run0 0 0 1 8 (108809617486595) true = box17503_3_gram617_right := by decide +kernel

private def box17503_3_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram617_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a0a250215051a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_3_gram618_run0 : Option (Grid 11) := box17503_3_gram618_run0Rows.map Grid.ofRows
private theorem box17503_3_gram618_run0_eq : (box17503_3_gram617_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a0a250215051a850a891a484a1a981a381a0818031)) = box17503_3_gram618_run0 := by decide +kernel

private def box17503_3_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram618_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a0a2502150))).map Grid.toRows)
private def box17503_3_gram618_run8 : Option (Grid 11) := box17503_3_gram618_run8Rows.map Grid.ofRows
private theorem box17503_3_gram618_run8_eq : (box17503_3_gram618_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a0a2502150)) = box17503_3_gram618_run8 := by decide +kernel

private def box17503_3_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram618_run8.bind (run row17503Orientation.signs 6 0x321032a92198a285928591a4))).map Grid.toRows)
private def box17503_3_gram618_run16 : Option (Grid 11) := box17503_3_gram618_run16Rows.map Grid.ofRows
private theorem box17503_3_gram618_run16_eq : (box17503_3_gram618_run8.bind (run row17503Orientation.signs 6 0x321032a92198a285928591a4)) = box17503_3_gram618_run16 := by decide +kernel

private theorem box17503_3_gram618_run : box17503_3_gram617_left.bind (run row17503Orientation.signs 22 0x321032a92198a285928591a4a943954354a19381438182a0a250215051a850a891a484a1a981a381a0818031) = box17503_3_gram618_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a92198a285928591a4a943954354a19381438182a0a250215051a850a891a484a1a981a381a0818031 box17503_3_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a92198a285928591a4a943954354a19381438182a0a2502150 box17503_3_gram618_run8_eq (box17503_3_gram618_run16_eq))

def box17503_3_gram618 : Tree 11 := .close 22 0x321032a92198a285928591a4a943954354a19381438182a0a250215051a850a891a484a1a981a381a0818031
private theorem box17503_3_gram618_checked : box17503_3_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram617_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram618_run (by decide +kernel)

private def box17503_3_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram617_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a0a250215051a850a85198a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram619_run0 : Option (Grid 11) := box17503_3_gram619_run0Rows.map Grid.ofRows
private theorem box17503_3_gram619_run0_eq : (box17503_3_gram617_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a0a250215051a850a85198a98595a3a943a38193814381a0818031)) = box17503_3_gram619_run0 := by decide +kernel

private def box17503_3_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram619_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a0a250215051a850a85198))).map Grid.toRows)
private def box17503_3_gram619_run8 : Option (Grid 11) := box17503_3_gram619_run8Rows.map Grid.ofRows
private theorem box17503_3_gram619_run8_eq : (box17503_3_gram619_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a0a250215051a850a85198)) = box17503_3_gram619_run8 := by decide +kernel

private def box17503_3_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram619_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_3_gram619_run16 : Option (Grid 11) := box17503_3_gram619_run16Rows.map Grid.ofRows
private theorem box17503_3_gram619_run16_eq : (box17503_3_gram619_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_3_gram619_run16 := by decide +kernel

private theorem box17503_3_gram619_run : box17503_3_gram617_right.bind (run row17503Orientation.signs 19 0x321032a921a9a28591a482a0a250215051a850a85198a98595a3a943a38193814381a0818031) = box17503_3_gram619_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a28591a482a0a250215051a850a85198a98595a3a943a38193814381a0818031 box17503_3_gram619_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a28591a482a0a250215051a850a85198 box17503_3_gram619_run8_eq (box17503_3_gram619_run16_eq))

def box17503_3_gram619 : Tree 11 := .close 19 0x321032a921a9a28591a482a0a250215051a850a85198a98595a3a943a38193814381a0818031
private theorem box17503_3_gram619_checked : box17503_3_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram617_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram619_run (by decide +kernel)

def box17503_3_gram617 : Tree 11 := .split 4 0x53a891a884a1a381 1 8 (108809617486595) box17503_3_gram618 box17503_3_gram619
private theorem box17503_3_gram617_checked : box17503_3_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram616_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram617_run box17503_3_gram617_left_eq box17503_3_gram617_right_eq box17503_3_gram618_checked box17503_3_gram619_checked

private def box17503_3_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram616_right.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28582a0954354a1a251215053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_3_gram620_run0 : Option (Grid 11) := box17503_3_gram620_run0Rows.map Grid.ofRows
private theorem box17503_3_gram620_run0_eq : (box17503_3_gram616_right.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28582a0954354a1a251215053a851a850a884a1a381a081)) = box17503_3_gram620_run0 := by decide +kernel

private def box17503_3_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram620_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28582a0954354a1))).map Grid.toRows)
private def box17503_3_gram620_run8 : Option (Grid 11) := box17503_3_gram620_run8Rows.map Grid.ofRows
private theorem box17503_3_gram620_run8_eq : (box17503_3_gram620_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28582a0954354a1)) = box17503_3_gram620_run8 := by decide +kernel

private theorem box17503_3_gram620_run : box17503_3_gram616_right.bind (run row17503Orientation.signs 16 0x321021a0a28582a0a28582a0954354a1a251215053a851a850a884a1a381a081) = box17503_3_gram620_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a0a28582a0a28582a0954354a1a251215053a851a850a884a1a381a081 box17503_3_gram620_run0_eq (box17503_3_gram620_run8_eq)

private def box17503_3_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram620_run8 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram620_left : Option (Grid 11) := box17503_3_gram620_leftRows.map Grid.ofRows
private theorem box17503_3_gram620_left_eq : splitChild? row17503Orientation.signs box17503_3_gram620_run8 0 0 1 8 (108809617486595) false = box17503_3_gram620_left := by decide +kernel

private def box17503_3_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram620_run8 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram620_right : Option (Grid 11) := box17503_3_gram620_rightRows.map Grid.ofRows
private theorem box17503_3_gram620_right_eq : splitChild? row17503Orientation.signs box17503_3_gram620_run8 0 0 1 8 (108809617486595) true = box17503_3_gram620_right := by decide +kernel

private def box17503_3_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram620_left.bind (run row17503Orientation.signs 8 0xa84084104098905284a192a1a981a081408180312180))).map Grid.toRows)
private def box17503_3_gram621_run0 : Option (Grid 11) := box17503_3_gram621_run0Rows.map Grid.ofRows
private theorem box17503_3_gram621_run0_eq : (box17503_3_gram620_left.bind (run row17503Orientation.signs 8 0xa84084104098905284a192a1a981a081408180312180)) = box17503_3_gram621_run0 := by decide +kernel

private def box17503_3_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram621_run0.bind (run row17503Orientation.signs 3 0xa84084104098))).map Grid.toRows)
private def box17503_3_gram621_run8 : Option (Grid 11) := box17503_3_gram621_run8Rows.map Grid.ofRows
private theorem box17503_3_gram621_run8_eq : (box17503_3_gram621_run0.bind (run row17503Orientation.signs 3 0xa84084104098)) = box17503_3_gram621_run8 := by decide +kernel

private theorem box17503_3_gram621_run : box17503_3_gram620_left.bind (run row17503Orientation.signs 11 0xa84084104098905284a192a1a981a081408180312180) = box17503_3_gram621_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa84084104098905284a192a1a981a081408180312180 box17503_3_gram621_run0_eq (box17503_3_gram621_run8_eq)

def box17503_3_gram621 : Tree 11 := .close 11 0xa84084104098905284a192a1a981a081408180312180
private theorem box17503_3_gram621_checked : box17503_3_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram620_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram621_run (by decide +kernel)

private def box17503_3_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram620_right.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2905292a1a981a3819381438140818031))).map Grid.toRows)
private def box17503_3_gram622_run0 : Option (Grid 11) := box17503_3_gram622_run0Rows.map Grid.ofRows
private theorem box17503_3_gram622_run0_eq : (box17503_3_gram620_right.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2905292a1a981a3819381438140818031)) = box17503_3_gram622_run0 := by decide +kernel

private def box17503_3_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram622_run0.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2))).map Grid.toRows)
private def box17503_3_gram622_run8 : Option (Grid 11) := box17503_3_gram622_run8Rows.map Grid.ofRows
private theorem box17503_3_gram622_run8_eq : (box17503_3_gram622_run0.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2)) = box17503_3_gram622_run8 := by decide +kernel

private def box17503_3_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram622_run8.bind (run row17503Orientation.signs 6 0xa932a92191802130321032a9))).map Grid.toRows)
private def box17503_3_gram622_run16 : Option (Grid 11) := box17503_3_gram622_run16Rows.map Grid.ofRows
private theorem box17503_3_gram622_run16_eq : (box17503_3_gram622_run8.bind (run row17503Orientation.signs 6 0xa932a92191802130321032a9)) = box17503_3_gram622_run16 := by decide +kernel

private theorem box17503_3_gram622_run : box17503_3_gram620_right.bind (run row17503Orientation.signs 22 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2905292a1a981a3819381438140818031) = box17503_3_gram622_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2905292a1a981a3819381438140818031 box17503_3_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2 box17503_3_gram622_run8_eq (box17503_3_gram622_run16_eq))

def box17503_3_gram622 : Tree 11 := .close 22 0xa932a92191802130321032a921a9a98591a4a9439543904393a291a2905292a1a981a3819381438140818031
private theorem box17503_3_gram622_checked : box17503_3_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram620_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram622_run (by decide +kernel)

def box17503_3_gram620 : Tree 11 := .split 16 0x321021a0a28582a0a28582a0954354a1a251215053a851a850a884a1a381a081 1 8 (108809617486595) box17503_3_gram621 box17503_3_gram622
private theorem box17503_3_gram620_checked : box17503_3_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram620_run box17503_3_gram620_left_eq box17503_3_gram620_right_eq box17503_3_gram621_checked box17503_3_gram622_checked

def box17503_3_gram616 : Tree 11 := .split 11 0x903191a4a981938191a4a981438191a451a4a981a041 8 10 (-105890682301291) box17503_3_gram617 box17503_3_gram620
private theorem box17503_3_gram616_checked : box17503_3_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram610_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram616_run box17503_3_gram616_left_eq box17503_3_gram616_right_eq box17503_3_gram617_checked box17503_3_gram620_checked

def box17503_3_gram610 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram611 box17503_3_gram616
private theorem box17503_3_gram610_checked : box17503_3_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram610_run box17503_3_gram610_left_eq box17503_3_gram610_right_eq box17503_3_gram611_checked box17503_3_gram616_checked

private def box17503_3_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram609_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_3_gram623_run0 : Option (Grid 11) := box17503_3_gram623_run0Rows.map Grid.ofRows
private theorem box17503_3_gram623_run0_eq : (box17503_3_gram609_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_3_gram623_run0 := by decide +kernel

private theorem box17503_3_gram623_run : box17503_3_gram609_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_3_gram623_run0 :=
  box17503_3_gram623_run0_eq

private def box17503_3_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram623_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram623_left : Option (Grid 11) := box17503_3_gram623_leftRows.map Grid.ofRows
private theorem box17503_3_gram623_left_eq : splitChild? row17503Orientation.signs box17503_3_gram623_run0 0 0 1 10 (157345831954457) false = box17503_3_gram623_left := by decide +kernel

private def box17503_3_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram623_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram623_right : Option (Grid 11) := box17503_3_gram623_rightRows.map Grid.ofRows
private theorem box17503_3_gram623_right_eq : splitChild? row17503Orientation.signs box17503_3_gram623_run0 0 0 1 10 (157345831954457) true = box17503_3_gram623_right := by decide +kernel

private def box17503_3_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram623_left.bind (run row17503Orientation.signs 8 0x438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_3_gram624_run0 : Option (Grid 11) := box17503_3_gram624_run0Rows.map Grid.ofRows
private theorem box17503_3_gram624_run0_eq : (box17503_3_gram623_left.bind (run row17503Orientation.signs 8 0x438153a851a891a451a484a140a1a371)) = box17503_3_gram624_run0 := by decide +kernel

private theorem box17503_3_gram624_run : box17503_3_gram623_left.bind (run row17503Orientation.signs 8 0x438153a851a891a451a484a140a1a371) = box17503_3_gram624_run0 :=
  box17503_3_gram624_run0_eq

private def box17503_3_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram624_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram624_left : Option (Grid 11) := box17503_3_gram624_leftRows.map Grid.ofRows
private theorem box17503_3_gram624_left_eq : splitChild? row17503Orientation.signs box17503_3_gram624_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram624_left := by decide +kernel

private def box17503_3_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram624_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram624_right : Option (Grid 11) := box17503_3_gram624_rightRows.map Grid.ofRows
private theorem box17503_3_gram624_right_eq : splitChild? row17503Orientation.signs box17503_3_gram624_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram624_right := by decide +kernel

private def box17503_3_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram624_left.bind (run row17503Orientation.signs 8 0x54a153a891a851a891a4504384a154a1a981a381))).map Grid.toRows)
private def box17503_3_gram625_run0 : Option (Grid 11) := box17503_3_gram625_run0Rows.map Grid.ofRows
private theorem box17503_3_gram625_run0_eq : (box17503_3_gram624_left.bind (run row17503Orientation.signs 8 0x54a153a891a851a891a4504384a154a1a981a381)) = box17503_3_gram625_run0 := by decide +kernel

private def box17503_3_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram625_run0.bind (run row17503Orientation.signs 2 0x54a153a8))).map Grid.toRows)
private def box17503_3_gram625_run8 : Option (Grid 11) := box17503_3_gram625_run8Rows.map Grid.ofRows
private theorem box17503_3_gram625_run8_eq : (box17503_3_gram625_run0.bind (run row17503Orientation.signs 2 0x54a153a8)) = box17503_3_gram625_run8 := by decide +kernel

private theorem box17503_3_gram625_run : box17503_3_gram624_left.bind (run row17503Orientation.signs 10 0x54a153a891a851a891a4504384a154a1a981a381) = box17503_3_gram625_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a153a891a851a891a4504384a154a1a981a381 box17503_3_gram625_run0_eq (box17503_3_gram625_run8_eq)

private def box17503_3_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram625_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram625_left : Option (Grid 11) := box17503_3_gram625_leftRows.map Grid.ofRows
private theorem box17503_3_gram625_left_eq : splitChild? row17503Orientation.signs box17503_3_gram625_run8 0 0 1 8 (133703210831663) false = box17503_3_gram625_left := by decide +kernel

private def box17503_3_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram625_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram625_right : Option (Grid 11) := box17503_3_gram625_rightRows.map Grid.ofRows
private theorem box17503_3_gram625_right_eq : splitChild? row17503Orientation.signs box17503_3_gram625_run8 0 0 1 8 (133703210831663) true = box17503_3_gram625_right := by decide +kernel

private def box17503_3_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram625_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215051a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram626_run0 : Option (Grid 11) := box17503_3_gram626_run0Rows.map Grid.ofRows
private theorem box17503_3_gram626_run0_eq : (box17503_3_gram625_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215051a850a8a985954384a1a38193814381a0818031)) = box17503_3_gram626_run0 := by decide +kernel

private def box17503_3_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram626_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215051a850a8))).map Grid.toRows)
private def box17503_3_gram626_run8 : Option (Grid 11) := box17503_3_gram626_run8Rows.map Grid.ofRows
private theorem box17503_3_gram626_run8_eq : (box17503_3_gram626_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215051a850a8)) = box17503_3_gram626_run8 := by decide +kernel

private def box17503_3_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram626_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_3_gram626_run16 : Option (Grid 11) := box17503_3_gram626_run16Rows.map Grid.ofRows
private theorem box17503_3_gram626_run16_eq : (box17503_3_gram626_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_3_gram626_run16 := by decide +kernel

private theorem box17503_3_gram626_run : box17503_3_gram625_left.bind (run row17503Orientation.signs 20 0x321032a921a9a28591a4a943438182a0a250215051a850a8a985954384a1a38193814381a0818031) = box17503_3_gram626_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a28591a4a943438182a0a250215051a850a8a985954384a1a38193814381a0818031 box17503_3_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28591a4a943438182a0a250215051a850a8 box17503_3_gram626_run8_eq (box17503_3_gram626_run16_eq))

def box17503_3_gram626 : Tree 11 := .close 20 0x321032a921a9a28591a4a943438182a0a250215051a850a8a985954384a1a38193814381a0818031
private theorem box17503_3_gram626_checked : box17503_3_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram626_run (by decide +kernel)

private def box17503_3_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram625_right.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram627_run0 : Option (Grid 11) := box17503_3_gram627_run0Rows.map Grid.ofRows
private theorem box17503_3_gram627_run0_eq : (box17503_3_gram625_right.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031)) = box17503_3_gram627_run0 := by decide +kernel

private def box17503_3_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram627_run0.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4))).map Grid.toRows)
private def box17503_3_gram627_run8 : Option (Grid 11) := box17503_3_gram627_run8Rows.map Grid.ofRows
private theorem box17503_3_gram627_run8_eq : (box17503_3_gram627_run0.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4)) = box17503_3_gram627_run8 := by decide +kernel

private def box17503_3_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram627_run8.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941))).map Grid.toRows)
private def box17503_3_gram627_run16 : Option (Grid 11) := box17503_3_gram627_run16Rows.map Grid.ofRows
private theorem box17503_3_gram627_run16_eq : (box17503_3_gram627_run8.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941)) = box17503_3_gram627_run16 := by decide +kernel

private def box17503_3_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram627_run16.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a1))).map Grid.toRows)
private def box17503_3_gram627_run24 : Option (Grid 11) := box17503_3_gram627_run24Rows.map Grid.ofRows
private theorem box17503_3_gram627_run24_eq : (box17503_3_gram627_run16.bind (run row17503Orientation.signs 8 0x312032a921977296927697a491a474a1)) = box17503_3_gram627_run24 := by decide +kernel

private theorem box17503_3_gram627_run : box17503_3_gram625_right.bind (run row17503Orientation.signs 32 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031) = box17503_3_gram627_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031 box17503_3_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4 box17503_3_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941 box17503_3_gram627_run16_eq (box17503_3_gram627_run24_eq)))

def box17503_3_gram627 : Tree 11 := .close 32 0x312032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031
private theorem box17503_3_gram627_checked : box17503_3_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram627_run (by decide +kernel)

def box17503_3_gram625 : Tree 11 := .split 10 0x54a153a891a851a891a4504384a154a1a981a381 1 8 (133703210831663) box17503_3_gram626 box17503_3_gram627
private theorem box17503_3_gram625_checked : box17503_3_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram625_run box17503_3_gram625_left_eq box17503_3_gram625_right_eq box17503_3_gram626_checked box17503_3_gram627_checked

private def box17503_3_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram624_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_3_gram628_run0 : Option (Grid 11) := box17503_3_gram628_run0Rows.map Grid.ofRows
private theorem box17503_3_gram628_run0_eq : (box17503_3_gram624_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_3_gram628_run0 := by decide +kernel

private theorem box17503_3_gram628_run : box17503_3_gram624_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_3_gram628_run0 :=
  box17503_3_gram628_run0_eq

private def box17503_3_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram628_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram628_left : Option (Grid 11) := box17503_3_gram628_leftRows.map Grid.ofRows
private theorem box17503_3_gram628_left_eq : splitChild? row17503Orientation.signs box17503_3_gram628_run0 0 0 1 8 (133703210831663) false = box17503_3_gram628_left := by decide +kernel

private def box17503_3_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram628_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram628_right : Option (Grid 11) := box17503_3_gram628_rightRows.map Grid.ofRows
private theorem box17503_3_gram628_right_eq : splitChild? row17503Orientation.signs box17503_3_gram628_run0 0 0 1 8 (133703210831663) true = box17503_3_gram628_right := by decide +kernel

private def box17503_3_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram628_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram629_run0 : Option (Grid 11) := box17503_3_gram629_run0Rows.map Grid.ofRows
private theorem box17503_3_gram629_run0_eq : (box17503_3_gram628_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8a985954384a1a38193814381a0818031)) = box17503_3_gram629_run0 := by decide +kernel

private def box17503_3_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram629_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8))).map Grid.toRows)
private def box17503_3_gram629_run8 : Option (Grid 11) := box17503_3_gram629_run8Rows.map Grid.ofRows
private theorem box17503_3_gram629_run8_eq : (box17503_3_gram629_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8)) = box17503_3_gram629_run8 := by decide +kernel

private def box17503_3_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram629_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a985a28591a4a943))).map Grid.toRows)
private def box17503_3_gram629_run16 : Option (Grid 11) := box17503_3_gram629_run16Rows.map Grid.ofRows
private theorem box17503_3_gram629_run16_eq : (box17503_3_gram629_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a985a28591a4a943)) = box17503_3_gram629_run16 := by decide +kernel

private theorem box17503_3_gram629_run : box17503_3_gram628_left.bind (run row17503Orientation.signs 23 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8a985954384a1a38193814381a0818031) = box17503_3_gram629_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8a985954384a1a38193814381a0818031 box17503_3_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8 box17503_3_gram629_run8_eq (box17503_3_gram629_run16_eq))

def box17503_3_gram629 : Tree 11 := .close 23 0x321032a921a9a985a28591a4a94395439381438182a0a250215091a850a8a985954384a1a38193814381a0818031
private theorem box17503_3_gram629_checked : box17503_3_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram628_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram629_run (by decide +kernel)

private def box17503_3_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram628_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram630_run0 : Option (Grid 11) := box17503_3_gram630_run0Rows.map Grid.ofRows
private theorem box17503_3_gram630_run0_eq : (box17503_3_gram628_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031)) = box17503_3_gram630_run0 := by decide +kernel

private def box17503_3_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram630_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4))).map Grid.toRows)
private def box17503_3_gram630_run8 : Option (Grid 11) := box17503_3_gram630_run8Rows.map Grid.ofRows
private theorem box17503_3_gram630_run8_eq : (box17503_3_gram630_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4)) = box17503_3_gram630_run8 := by decide +kernel

private def box17503_3_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram630_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a94393814381))).map Grid.toRows)
private def box17503_3_gram630_run16 : Option (Grid 11) := box17503_3_gram630_run16Rows.map Grid.ofRows
private theorem box17503_3_gram630_run16_eq : (box17503_3_gram630_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a94393814381)) = box17503_3_gram630_run16 := by decide +kernel

private theorem box17503_3_gram630_run : box17503_3_gram628_right.bind (run row17503Orientation.signs 24 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031) = box17503_3_gram630_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031 box17503_3_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4 box17503_3_gram630_run8_eq (box17503_3_gram630_run16_eq))

def box17503_3_gram630 : Tree 11 := .close 24 0x321032a921a9a28591a4a9439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031
private theorem box17503_3_gram630_checked : box17503_3_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram628_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram630_run (by decide +kernel)

def box17503_3_gram628 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (133703210831663) box17503_3_gram629 box17503_3_gram630
private theorem box17503_3_gram628_checked : box17503_3_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram628_run box17503_3_gram628_left_eq box17503_3_gram628_right_eq box17503_3_gram629_checked box17503_3_gram630_checked

def box17503_3_gram624 : Tree 11 := .split 8 0x438153a851a891a451a484a140a1a371 8 10 (-105890682301291) box17503_3_gram625 box17503_3_gram628
private theorem box17503_3_gram624_checked : box17503_3_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram623_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram624_run box17503_3_gram624_left_eq box17503_3_gram624_right_eq box17503_3_gram625_checked box17503_3_gram628_checked

private def box17503_3_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram623_right.bind (run row17503Orientation.signs 8 0x938153a891a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a981a381))).map Grid.toRows)
private def box17503_3_gram631_run0 : Option (Grid 11) := box17503_3_gram631_run0Rows.map Grid.ofRows
private theorem box17503_3_gram631_run0_eq : (box17503_3_gram623_right.bind (run row17503Orientation.signs 8 0x938153a891a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a981a381)) = box17503_3_gram631_run0 := by decide +kernel

private def box17503_3_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram631_run0.bind (run row17503Orientation.signs 8 0x938153a891a451a4504354a14381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_3_gram631_run8 : Option (Grid 11) := box17503_3_gram631_run8Rows.map Grid.ofRows
private theorem box17503_3_gram631_run8_eq : (box17503_3_gram631_run0.bind (run row17503Orientation.signs 8 0x938153a891a451a4504354a14381a371a94153a891a851a8)) = box17503_3_gram631_run8 := by decide +kernel

private def box17503_3_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram631_run8.bind (run row17503Orientation.signs 4 0x938153a891a451a4))).map Grid.toRows)
private def box17503_3_gram631_run16 : Option (Grid 11) := box17503_3_gram631_run16Rows.map Grid.ofRows
private theorem box17503_3_gram631_run16_eq : (box17503_3_gram631_run8.bind (run row17503Orientation.signs 4 0x938153a891a451a4)) = box17503_3_gram631_run16 := by decide +kernel

private theorem box17503_3_gram631_run : box17503_3_gram623_right.bind (run row17503Orientation.signs 20 0x938153a891a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a981a381) = box17503_3_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x938153a891a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a981a381 box17503_3_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x938153a891a451a4504354a14381a371a94153a891a851a8 box17503_3_gram631_run8_eq (box17503_3_gram631_run16_eq))

private def box17503_3_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram631_run16 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram631_left : Option (Grid 11) := box17503_3_gram631_leftRows.map Grid.ofRows
private theorem box17503_3_gram631_left_eq : splitChild? row17503Orientation.signs box17503_3_gram631_run16 0 0 8 10 (-105890682301291) false = box17503_3_gram631_left := by decide +kernel

private def box17503_3_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram631_run16 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram631_right : Option (Grid 11) := box17503_3_gram631_rightRows.map Grid.ofRows
private theorem box17503_3_gram631_right_eq : splitChild? row17503Orientation.signs box17503_3_gram631_run16 0 0 8 10 (-105890682301291) true = box17503_3_gram631_right := by decide +kernel

private def box17503_3_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram631_left.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a851a850a8a98595a3718387a1a981a081))).map Grid.toRows)
private def box17503_3_gram632_run0 : Option (Grid 11) := box17503_3_gram632_run0Rows.map Grid.ofRows
private theorem box17503_3_gram632_run0_eq : (box17503_3_gram631_left.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a851a850a8a98595a3718387a1a981a081)) = box17503_3_gram632_run0 := by decide +kernel

private def box17503_3_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram632_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a8))).map Grid.toRows)
private def box17503_3_gram632_run8 : Option (Grid 11) := box17503_3_gram632_run8Rows.map Grid.ofRows
private theorem box17503_3_gram632_run8_eq : (box17503_3_gram632_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a8)) = box17503_3_gram632_run8 := by decide +kernel

private def box17503_3_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram632_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a9412150))).map Grid.toRows)
private def box17503_3_gram632_run16 : Option (Grid 11) := box17503_3_gram632_run16Rows.map Grid.ofRows
private theorem box17503_3_gram632_run16_eq : (box17503_3_gram632_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a251a9412150)) = box17503_3_gram632_run16 := by decide +kernel

private theorem box17503_3_gram632_run : box17503_3_gram631_left.bind (run row17503Orientation.signs 24 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a851a850a8a98595a3718387a1a981a081) = box17503_3_gram632_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a851a850a8a98595a3718387a1a981a081 box17503_3_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a8 box17503_3_gram632_run8_eq (box17503_3_gram632_run16_eq))

def box17503_3_gram632 : Tree 11 := .close 24 0x321032a921a991a4a253a251a941215053a891a85198a98591a4a37195a891a851a850a8a98595a3718387a1a981a081
private theorem box17503_3_gram632_checked : box17503_3_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram632_run (by decide +kernel)

private def box17503_3_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram631_right.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8))).map Grid.toRows)
private def box17503_3_gram633_run0 : Option (Grid 11) := box17503_3_gram633_run0Rows.map Grid.ofRows
private theorem box17503_3_gram633_run0_eq : (box17503_3_gram631_right.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8)) = box17503_3_gram633_run0 := by decide +kernel

private def box17503_3_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram633_run0.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4))).map Grid.toRows)
private def box17503_3_gram633_run8 : Option (Grid 11) := box17503_3_gram633_run8Rows.map Grid.ofRows
private theorem box17503_3_gram633_run8_eq : (box17503_3_gram633_run0.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4)) = box17503_3_gram633_run8 := by decide +kernel

private def box17503_3_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram633_run8.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_3_gram633_run16 : Option (Grid 11) := box17503_3_gram633_run16Rows.map Grid.ofRows
private theorem box17503_3_gram633_run16_eq : (box17503_3_gram633_run8.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4)) = box17503_3_gram633_run16 := by decide +kernel

private def box17503_3_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram633_run16.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8))).map Grid.toRows)
private def box17503_3_gram633_run24 : Option (Grid 11) := box17503_3_gram633_run24Rows.map Grid.ofRows
private theorem box17503_3_gram633_run24_eq : (box17503_3_gram633_run16.bind (run row17503Orientation.signs 8 0x90529231903191802130329591a490529381a9419231903195a891a8)) = box17503_3_gram633_run24 := by decide +kernel

private def box17503_3_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram633_run24.bind (run row17503Orientation.signs 6 0x905292319031918021303295))).map Grid.toRows)
private def box17503_3_gram633_run32 : Option (Grid 11) := box17503_3_gram633_run32Rows.map Grid.ofRows
private theorem box17503_3_gram633_run32_eq : (box17503_3_gram633_run24.bind (run row17503Orientation.signs 6 0x905292319031918021303295)) = box17503_3_gram633_run32 := by decide +kernel

private theorem box17503_3_gram633_run : box17503_3_gram631_right.bind (run row17503Orientation.signs 38 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8) = box17503_3_gram633_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8 box17503_3_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4 box17503_3_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4 box17503_3_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x90529231903191802130329591a490529381a9419231903195a891a8 box17503_3_gram633_run24_eq (box17503_3_gram633_run32_eq))))

def box17503_3_gram633 : Tree 11 := .close 38 0x90529231903191802130329591a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8
private theorem box17503_3_gram633_checked : box17503_3_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram631_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram633_run (by decide +kernel)

def box17503_3_gram631 : Tree 11 := .split 20 0x938153a891a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a981a381 8 10 (-105890682301291) box17503_3_gram632 box17503_3_gram633
private theorem box17503_3_gram631_checked : box17503_3_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram623_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram631_run box17503_3_gram631_left_eq box17503_3_gram631_right_eq box17503_3_gram632_checked box17503_3_gram633_checked

def box17503_3_gram623 : Tree 11 := .split 2 0xa0818031 1 10 (157345831954457) box17503_3_gram624 box17503_3_gram631
private theorem box17503_3_gram623_checked : box17503_3_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram609_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram623_run box17503_3_gram623_left_eq box17503_3_gram623_right_eq box17503_3_gram624_checked box17503_3_gram631_checked

def box17503_3_gram609 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram610 box17503_3_gram623
private theorem box17503_3_gram609_checked : box17503_3_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram595_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram609_run box17503_3_gram609_left_eq box17503_3_gram609_right_eq box17503_3_gram610_checked box17503_3_gram623_checked

def box17503_3_gram595 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram596 box17503_3_gram609
theorem box17503_3_gram595_checked : box17503_3_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram594_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram595_run box17503_3_gram595_left_eq box17503_3_gram595_right_eq box17503_3_gram596_checked box17503_3_gram609_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
