module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram274_right.bind (run row36647Orientation.signs 5 0x907285a682a642a6a265))).map Grid.toRows)
private def box36647_11_gram294_run0 : Option (Grid 11) := box36647_11_gram294_run0Rows.map Grid.ofRows
private theorem box36647_11_gram294_run0_eq : (box36647_11_gram274_right.bind (run row36647Orientation.signs 5 0x907285a682a642a6a265)) = box36647_11_gram294_run0 := by decide +kernel

private theorem box36647_11_gram294_run : box36647_11_gram274_right.bind (run row36647Orientation.signs 5 0x907285a682a642a6a265) = box36647_11_gram294_run0 :=
  box36647_11_gram294_run0_eq

private def box36647_11_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram294_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram294_left : Option (Grid 11) := box36647_11_gram294_leftRows.map Grid.ofRows
private theorem box36647_11_gram294_left_eq : splitChild? row36647Orientation.signs box36647_11_gram294_run0 0 0 4 5 (37184014893587) false = box36647_11_gram294_left := by decide +kernel

private def box36647_11_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram294_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram294_right : Option (Grid 11) := box36647_11_gram294_rightRows.map Grid.ofRows
private theorem box36647_11_gram294_right_eq : splitChild? row36647Orientation.signs box36647_11_gram294_run0 0 0 4 5 (37184014893587) true = box36647_11_gram294_right := by decide +kernel

private def box36647_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram294_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_11_gram295_run0 : Option (Grid 11) := box36647_11_gram295_run0Rows.map Grid.ofRows
private theorem box36647_11_gram295_run0_eq : (box36647_11_gram294_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_11_gram295_run0 := by decide +kernel

private theorem box36647_11_gram295_run : box36647_11_gram294_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_11_gram295_run0 :=
  box36647_11_gram295_run0_eq

private def box36647_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram295_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram295_left : Option (Grid 11) := box36647_11_gram295_leftRows.map Grid.ofRows
private theorem box36647_11_gram295_left_eq : splitChild? row36647Orientation.signs box36647_11_gram295_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram295_left := by decide +kernel

private def box36647_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram295_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram295_right : Option (Grid 11) := box36647_11_gram295_rightRows.map Grid.ofRows
private theorem box36647_11_gram295_right_eq : splitChild? row36647Orientation.signs box36647_11_gram295_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram295_right := by decide +kernel

private def box36647_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram295_left.bind (run row36647Orientation.signs 8 0xa96421a6a46561949854915485a6a496869498649564))).map Grid.toRows)
private def box36647_11_gram296_run0 : Option (Grid 11) := box36647_11_gram296_run0Rows.map Grid.ofRows
private theorem box36647_11_gram296_run0_eq : (box36647_11_gram295_left.bind (run row36647Orientation.signs 8 0xa96421a6a46561949854915485a6a496869498649564)) = box36647_11_gram296_run0 := by decide +kernel

private def box36647_11_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram296_run0.bind (run row36647Orientation.signs 3 0xa96421a6a465))).map Grid.toRows)
private def box36647_11_gram296_run8 : Option (Grid 11) := box36647_11_gram296_run8Rows.map Grid.ofRows
private theorem box36647_11_gram296_run8_eq : (box36647_11_gram296_run0.bind (run row36647Orientation.signs 3 0xa96421a6a465)) = box36647_11_gram296_run8 := by decide +kernel

private theorem box36647_11_gram296_run : box36647_11_gram295_left.bind (run row36647Orientation.signs 11 0xa96421a6a46561949854915485a6a496869498649564) = box36647_11_gram296_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa96421a6a46561949854915485a6a496869498649564 box36647_11_gram296_run0_eq (box36647_11_gram296_run8_eq)

private def box36647_11_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram296_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram296_left : Option (Grid 11) := box36647_11_gram296_leftRows.map Grid.ofRows
private theorem box36647_11_gram296_left_eq : splitChild? row36647Orientation.signs box36647_11_gram296_run8 0 0 5 6 (136994537865100) false = box36647_11_gram296_left := by decide +kernel

private def box36647_11_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram296_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram296_right : Option (Grid 11) := box36647_11_gram296_rightRows.map Grid.ofRows
private theorem box36647_11_gram296_right_eq : splitChild? row36647Orientation.signs box36647_11_gram296_run8 0 0 5 6 (136994537865100) true = box36647_11_gram296_right := by decide +kernel

private def box36647_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram296_left.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251502182a985a6a465a265426521656154))).map Grid.toRows)
private def box36647_11_gram297_run0 : Option (Grid 11) := box36647_11_gram297_run0Rows.map Grid.ofRows
private theorem box36647_11_gram297_run0_eq : (box36647_11_gram296_left.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251502182a985a6a465a265426521656154)) = box36647_11_gram297_run0 := by decide +kernel

private def box36647_11_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run0.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251))).map Grid.toRows)
private def box36647_11_gram297_run8 : Option (Grid 11) := box36647_11_gram297_run8Rows.map Grid.ofRows
private theorem box36647_11_gram297_run8_eq : (box36647_11_gram297_run0.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251)) = box36647_11_gram297_run8 := by decide +kernel

private def box36647_11_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run8.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a6865460525061))).map Grid.toRows)
private def box36647_11_gram297_run16 : Option (Grid 11) := box36647_11_gram297_run16Rows.map Grid.ofRows
private theorem box36647_11_gram297_run16_eq : (box36647_11_gram297_run8.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a6865460525061)) = box36647_11_gram297_run16 := by decide +kernel

private def box36647_11_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run16.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154))).map Grid.toRows)
private def box36647_11_gram297_run24 : Option (Grid 11) := box36647_11_gram297_run24Rows.map Grid.ofRows
private theorem box36647_11_gram297_run24_eq : (box36647_11_gram297_run16.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154)) = box36647_11_gram297_run24 := by decide +kernel

private def box36647_11_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run24.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084))).map Grid.toRows)
private def box36647_11_gram297_run32 : Option (Grid 11) := box36647_11_gram297_run32Rows.map Grid.ofRows
private theorem box36647_11_gram297_run32_eq : (box36647_11_gram297_run24.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084)) = box36647_11_gram297_run32 := by decide +kernel

private def box36647_11_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run32.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a6))).map Grid.toRows)
private def box36647_11_gram297_run40 : Option (Grid 11) := box36647_11_gram297_run40Rows.map Grid.ofRows
private theorem box36647_11_gram297_run40_eq : (box36647_11_gram297_run32.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a6)) = box36647_11_gram297_run40 := by decide +kernel

private def box36647_11_gram297_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run40.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065))).map Grid.toRows)
private def box36647_11_gram297_run48 : Option (Grid 11) := box36647_11_gram297_run48Rows.map Grid.ofRows
private theorem box36647_11_gram297_run48_eq : (box36647_11_gram297_run40.bind (run row36647Orientation.signs 8 0x40a84085a0654065a08450846052504240814051812082a68065)) = box36647_11_gram297_run48 := by decide +kernel

private def box36647_11_gram297_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram297_run48.bind (run row36647Orientation.signs 5 0x40a84085a0654065a084))).map Grid.toRows)
private def box36647_11_gram297_run56 : Option (Grid 11) := box36647_11_gram297_run56Rows.map Grid.ofRows
private theorem box36647_11_gram297_run56_eq : (box36647_11_gram297_run48.bind (run row36647Orientation.signs 5 0x40a84085a0654065a084)) = box36647_11_gram297_run56 := by decide +kernel

private theorem box36647_11_gram297_run : box36647_11_gram296_left.bind (run row36647Orientation.signs 61 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251502182a985a6a465a265426521656154) = box36647_11_gram297_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251502182a985a6a465a265426521656154 box36647_11_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251 box36647_11_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a6865460525061 box36647_11_gram297_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154 box36647_11_gram297_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084 box36647_11_gram297_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a6 box36647_11_gram297_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84085a0654065a08450846052504240814051812082a68065 box36647_11_gram297_run48_eq (box36647_11_gram297_run56_eq)))))))

def box36647_11_gram297 : Tree 11 := .close 61 0x40a84085a0654065a08450846052504240814051812082a68065508486546052408180615061812085a680655084865460524081804185a65084865481544081804185a682a686548154405185a68654506185a686546052506185a681a6a16586548652615260524251502182a985a6a465a265426521656154
private theorem box36647_11_gram297_checked : box36647_11_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram296_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram297_run (by decide +kernel)

private def box36647_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram296_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6a465a265426521659564a06261526052))).map Grid.toRows)
private def box36647_11_gram298_run0 : Option (Grid 11) := box36647_11_gram298_run0Rows.map Grid.ofRows
private theorem box36647_11_gram298_run0_eq : (box36647_11_gram296_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6a465a265426521659564a06261526052)) = box36647_11_gram298_run0 := by decide +kernel

private def box36647_11_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram298_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6))).map Grid.toRows)
private def box36647_11_gram298_run8 : Option (Grid 11) := box36647_11_gram298_run8Rows.map Grid.ofRows
private theorem box36647_11_gram298_run8_eq : (box36647_11_gram298_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6)) = box36647_11_gram298_run8 := by decide +kernel

private def box36647_11_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram298_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6))).map Grid.toRows)
private def box36647_11_gram298_run16 : Option (Grid 11) := box36647_11_gram298_run16Rows.map Grid.ofRows
private theorem box36647_11_gram298_run16_eq : (box36647_11_gram298_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865486726152312082a985a6)) = box36647_11_gram298_run16 := by decide +kernel

private def box36647_11_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram298_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_11_gram298_run24 : Option (Grid 11) := box36647_11_gram298_run24Rows.map Grid.ofRows
private theorem box36647_11_gram298_run24_eq : (box36647_11_gram298_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_11_gram298_run24 := by decide +kernel

private theorem box36647_11_gram298_run : box36647_11_gram296_right.bind (run row36647Orientation.signs 27 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6a465a265426521659564a06261526052) = box36647_11_gram298_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6a465a265426521659564a06261526052 box36647_11_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6 box36647_11_gram298_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865486726152312082a985a6 box36647_11_gram298_run16_eq (box36647_11_gram298_run24_eq)))

private def box36647_11_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram298_run24 0 0 4 5 (30945857207867) false).map Grid.toRows)
private def box36647_11_gram298_left : Option (Grid 11) := box36647_11_gram298_leftRows.map Grid.ofRows
private theorem box36647_11_gram298_left_eq : splitChild? row36647Orientation.signs box36647_11_gram298_run24 0 0 4 5 (30945857207867) false = box36647_11_gram298_left := by decide +kernel

private def box36647_11_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram298_run24 0 0 4 5 (30945857207867) true).map Grid.toRows)
private def box36647_11_gram298_right : Option (Grid 11) := box36647_11_gram298_rightRows.map Grid.ofRows
private theorem box36647_11_gram298_right_eq : splitChild? row36647Orientation.signs box36647_11_gram298_run24 0 0 4 5 (30945857207867) true = box36647_11_gram298_right := by decide +kernel

private def box36647_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram298_left.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a4654265a165216595648654915461544251))).map Grid.toRows)
private def box36647_11_gram299_run0 : Option (Grid 11) := box36647_11_gram299_run0Rows.map Grid.ofRows
private theorem box36647_11_gram299_run0_eq : (box36647_11_gram298_left.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a4654265a165216595648654915461544251)) = box36647_11_gram299_run0 := by decide +kernel

private def box36647_11_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram299_run0.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a465))).map Grid.toRows)
private def box36647_11_gram299_run8 : Option (Grid 11) := box36647_11_gram299_run8Rows.map Grid.ofRows
private theorem box36647_11_gram299_run8_eq : (box36647_11_gram299_run0.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a465)) = box36647_11_gram299_run8 := by decide +kernel

private def box36647_11_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram299_run8.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a692768065985486547654915481542154))).map Grid.toRows)
private def box36647_11_gram299_run16 : Option (Grid 11) := box36647_11_gram299_run16Rows.map Grid.ofRows
private theorem box36647_11_gram299_run16_eq : (box36647_11_gram299_run8.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a692768065985486547654915481542154)) = box36647_11_gram299_run16 := by decide +kernel

private def box36647_11_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram299_run16.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a6))).map Grid.toRows)
private def box36647_11_gram299_run24 : Option (Grid 11) := box36647_11_gram299_run24Rows.map Grid.ofRows
private theorem box36647_11_gram299_run24_eq : (box36647_11_gram299_run16.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a6)) = box36647_11_gram299_run24 := by decide +kernel

private def box36647_11_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram299_run24.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081))).map Grid.toRows)
private def box36647_11_gram299_run32 : Option (Grid 11) := box36647_11_gram299_run32Rows.map Grid.ofRows
private theorem box36647_11_gram299_run32_eq : (box36647_11_gram299_run24.bind (run row36647Orientation.signs 8 0x40a8a4984085a065a08450848054605250424081)) = box36647_11_gram299_run32 := by decide +kernel

private def box36647_11_gram299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram299_run32.bind (run row36647Orientation.signs 2 0x40a8a498))).map Grid.toRows)
private def box36647_11_gram299_run40 : Option (Grid 11) := box36647_11_gram299_run40Rows.map Grid.ofRows
private theorem box36647_11_gram299_run40_eq : (box36647_11_gram299_run32.bind (run row36647Orientation.signs 2 0x40a8a498)) = box36647_11_gram299_run40 := by decide +kernel

private theorem box36647_11_gram299_run : box36647_11_gram298_left.bind (run row36647Orientation.signs 42 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a4654265a165216595648654915461544251) = box36647_11_gram299_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a4654265a165216595648654915461544251 box36647_11_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a465 box36647_11_gram299_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a692768065985486547654915481542154 box36647_11_gram299_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a6 box36647_11_gram299_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a4984085a065a08450848054605250424081 box36647_11_gram299_run32_eq (box36647_11_gram299_run40_eq)))))

def box36647_11_gram299 : Tree 11 := .close 42 0x40a8a4984085a065a08450848054605250424081a9615061405150218120821082a985a69276806598548654765491548154215461526052a9615061502185a681a6a4654265a165216595648654915461544251
private theorem box36647_11_gram299_checked : box36647_11_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram298_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram299_run (by decide +kernel)

private def box36647_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram298_right.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a16521659564985463549154615442514051))).map Grid.toRows)
private def box36647_11_gram300_run0 : Option (Grid 11) := box36647_11_gram300_run0Rows.map Grid.ofRows
private theorem box36647_11_gram300_run0_eq : (box36647_11_gram298_right.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a16521659564985463549154615442514051)) = box36647_11_gram300_run0 := by decide +kernel

private def box36647_11_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram300_run0.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a165))).map Grid.toRows)
private def box36647_11_gram300_run8 : Option (Grid 11) := box36647_11_gram300_run8Rows.map Grid.ofRows
private theorem box36647_11_gram300_run8_eq : (box36647_11_gram300_run0.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a165)) = box36647_11_gram300_run8 := by decide +kernel

private def box36647_11_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram300_run8.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361))).map Grid.toRows)
private def box36647_11_gram300_run16 : Option (Grid 11) := box36647_11_gram300_run16Rows.map Grid.ofRows
private theorem box36647_11_gram300_run16_eq : (box36647_11_gram300_run8.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361)) = box36647_11_gram300_run16 := by decide +kernel

private def box36647_11_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram300_run16.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498))).map Grid.toRows)
private def box36647_11_gram300_run24 : Option (Grid 11) := box36647_11_gram300_run24Rows.map Grid.ofRows
private theorem box36647_11_gram300_run24_eq : (box36647_11_gram300_run16.bind (run row36647Orientation.signs 8 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498)) = box36647_11_gram300_run24 := by decide +kernel

private def box36647_11_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram300_run24.bind (run row36647Orientation.signs 6 0xa651a120a210a0989854a083))).map Grid.toRows)
private def box36647_11_gram300_run32 : Option (Grid 11) := box36647_11_gram300_run32Rows.map Grid.ofRows
private theorem box36647_11_gram300_run32_eq : (box36647_11_gram300_run24.bind (run row36647Orientation.signs 6 0xa651a120a210a0989854a083)) = box36647_11_gram300_run32 := by decide +kernel

private theorem box36647_11_gram300_run : box36647_11_gram298_right.bind (run row36647Orientation.signs 38 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a16521659564985463549154615442514051) = box36647_11_gram300_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a16521659564985463549154615442514051 box36647_11_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a165 box36647_11_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361 box36647_11_gram300_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498 box36647_11_gram300_run24_eq (box36647_11_gram300_run32_eq))))

def box36647_11_gram300 : Tree 11 := .close 38 0xa651a120a210a0989854a083a34290a1a961a061804185a943a8a498915481542154905461526052a961a361506140519041502181a6a4654265a16521659564985463549154615442514051
private theorem box36647_11_gram300_checked : box36647_11_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram300_run (by decide +kernel)

def box36647_11_gram298 : Tree 11 := .split 27 0x85a6865485a6865485a6865486726152312082a985a6a9649854215486726372425182a985a6a465a265426521659564a06261526052 4 5 (30945857207867) box36647_11_gram299 box36647_11_gram300
private theorem box36647_11_gram298_checked : box36647_11_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram296_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram298_run box36647_11_gram298_left_eq box36647_11_gram298_right_eq box36647_11_gram299_checked box36647_11_gram300_checked

def box36647_11_gram296 : Tree 11 := .split 11 0xa96421a6a46561949854915485a6a496869498649564 5 6 (136994537865100) box36647_11_gram297 box36647_11_gram298
private theorem box36647_11_gram296_checked : box36647_11_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram296_run box36647_11_gram296_left_eq box36647_11_gram296_right_eq box36647_11_gram297_checked box36647_11_gram298_checked

private def box36647_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram295_right.bind (run row36647Orientation.signs 8 0x615261542154a0525061425121656194a9649154615221a64265619498649564))).map Grid.toRows)
private def box36647_11_gram301_run0 : Option (Grid 11) := box36647_11_gram301_run0Rows.map Grid.ofRows
private theorem box36647_11_gram301_run0_eq : (box36647_11_gram295_right.bind (run row36647Orientation.signs 8 0x615261542154a0525061425121656194a9649154615221a64265619498649564)) = box36647_11_gram301_run0 := by decide +kernel

private def box36647_11_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram301_run0.bind (run row36647Orientation.signs 8 0x615261542154a0525061425121656194))).map Grid.toRows)
private def box36647_11_gram301_run8 : Option (Grid 11) := box36647_11_gram301_run8Rows.map Grid.ofRows
private theorem box36647_11_gram301_run8_eq : (box36647_11_gram301_run0.bind (run row36647Orientation.signs 8 0x615261542154a0525061425121656194)) = box36647_11_gram301_run8 := by decide +kernel

private theorem box36647_11_gram301_run : box36647_11_gram295_right.bind (run row36647Orientation.signs 16 0x615261542154a0525061425121656194a9649154615221a64265619498649564) = box36647_11_gram301_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x615261542154a0525061425121656194a9649154615221a64265619498649564 box36647_11_gram301_run0_eq (box36647_11_gram301_run8_eq)

private def box36647_11_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram301_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram301_left : Option (Grid 11) := box36647_11_gram301_leftRows.map Grid.ofRows
private theorem box36647_11_gram301_left_eq : splitChild? row36647Orientation.signs box36647_11_gram301_run8 0 0 5 6 (136994537865100) false = box36647_11_gram301_left := by decide +kernel

private def box36647_11_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram301_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram301_right : Option (Grid 11) := box36647_11_gram301_rightRows.map Grid.ofRows
private theorem box36647_11_gram301_right_eq : splitChild? row36647Orientation.signs box36647_11_gram301_run8 0 0 5 6 (136994537865100) true = box36647_11_gram301_right := by decide +kernel

private def box36647_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram301_left.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_11_gram302_run0 : Option (Grid 11) := box36647_11_gram302_run0Rows.map Grid.ofRows
private theorem box36647_11_gram302_run0_eq : (box36647_11_gram301_left.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021a465a2654265a1652165956461546152)) = box36647_11_gram302_run0 := by decide +kernel

private def box36647_11_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram302_run0.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021))).map Grid.toRows)
private def box36647_11_gram302_run8 : Option (Grid 11) := box36647_11_gram302_run8Rows.map Grid.ofRows
private theorem box36647_11_gram302_run8_eq : (box36647_11_gram302_run0.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021)) = box36647_11_gram302_run8 := by decide +kernel

private def box36647_11_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram302_run8.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194))).map Grid.toRows)
private def box36647_11_gram302_run16 : Option (Grid 11) := box36647_11_gram302_run16Rows.map Grid.ofRows
private theorem box36647_11_gram302_run16_eq : (box36647_11_gram302_run8.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194)) = box36647_11_gram302_run16 := by decide +kernel

private def box36647_11_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram302_run16.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654))).map Grid.toRows)
private def box36647_11_gram302_run24 : Option (Grid 11) := box36647_11_gram302_run24Rows.map Grid.ofRows
private theorem box36647_11_gram302_run24_eq : (box36647_11_gram302_run16.bind (run row36647Orientation.signs 8 0x419090a840a89854a06180418120821082a985a698548654)) = box36647_11_gram302_run24 := by decide +kernel

private def box36647_11_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram302_run24.bind (run row36647Orientation.signs 4 0x419090a840a89854))).map Grid.toRows)
private def box36647_11_gram302_run32 : Option (Grid 11) := box36647_11_gram302_run32Rows.map Grid.ofRows
private theorem box36647_11_gram302_run32_eq : (box36647_11_gram302_run24.bind (run row36647Orientation.signs 4 0x419090a840a89854)) = box36647_11_gram302_run32 := by decide +kernel

private theorem box36647_11_gram302_run : box36647_11_gram301_left.bind (run row36647Orientation.signs 36 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021a465a2654265a1652165956461546152) = box36647_11_gram302_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021a465a2654265a1652165956461546152 box36647_11_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021 box36647_11_gram302_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194 box36647_11_gram302_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x419090a840a89854a06180418120821082a985a698548654 box36647_11_gram302_run24_eq (box36647_11_gram302_run32_eq))))

def box36647_11_gram302 : Tree 11 := .close 36 0x419090a840a89854a06180418120821082a985a698548654605250619041804185a681a686a48194916492549154a4526052a96140515021a465a2654265a1652165956461546152
private theorem box36647_11_gram302_checked : box36647_11_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram301_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram302_run (by decide +kernel)

private def box36647_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram301_right.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a2654265a165216595646154615260525061))).map Grid.toRows)
private def box36647_11_gram303_run0 : Option (Grid 11) := box36647_11_gram303_run0Rows.map Grid.ofRows
private theorem box36647_11_gram303_run0_eq : (box36647_11_gram301_right.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a2654265a165216595646154615260525061)) = box36647_11_gram303_run0 := by decide +kernel

private def box36647_11_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram303_run0.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a265))).map Grid.toRows)
private def box36647_11_gram303_run8 : Option (Grid 11) := box36647_11_gram303_run8Rows.map Grid.ofRows
private theorem box36647_11_gram303_run8_eq : (box36647_11_gram303_run0.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a265)) = box36647_11_gram303_run8 := by decide +kernel

private def box36647_11_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram303_run8.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a452))).map Grid.toRows)
private def box36647_11_gram303_run16 : Option (Grid 11) := box36647_11_gram303_run16Rows.map Grid.ofRows
private theorem box36647_11_gram303_run16_eq : (box36647_11_gram303_run8.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a452)) = box36647_11_gram303_run16 := by decide +kernel

private def box36647_11_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram303_run16.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961))).map Grid.toRows)
private def box36647_11_gram303_run24 : Option (Grid 11) := box36647_11_gram303_run24Rows.map Grid.ofRows
private theorem box36647_11_gram303_run24_eq : (box36647_11_gram303_run16.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a89854a961)) = box36647_11_gram303_run24 := by decide +kernel

private def box36647_11_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram303_run24.bind (run row36647Orientation.signs 2 0x10844081))).map Grid.toRows)
private def box36647_11_gram303_run32 : Option (Grid 11) := box36647_11_gram303_run32Rows.map Grid.ofRows
private theorem box36647_11_gram303_run32_eq : (box36647_11_gram303_run24.bind (run row36647Orientation.signs 2 0x10844081)) = box36647_11_gram303_run32 := by decide +kernel

private theorem box36647_11_gram303_run : box36647_11_gram301_right.bind (run row36647Orientation.signs 34 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a2654265a165216595646154615260525061) = box36647_11_gram303_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a2654265a165216595646154615260525061 box36647_11_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a265 box36647_11_gram303_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a452 box36647_11_gram303_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x10844081804181408120821082a940a89854a961 box36647_11_gram303_run24_eq (box36647_11_gram303_run32_eq))))

def box36647_11_gram303 : Tree 11 := .close 34 0x10844081804181408120821082a940a89854a961a0614051804185a681a686a49154a4526152605250614051a0215021a465a2654265a165216595646154615260525061
private theorem box36647_11_gram303_checked : box36647_11_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram303_run (by decide +kernel)

def box36647_11_gram301 : Tree 11 := .split 16 0x615261542154a0525061425121656194a9649154615221a64265619498649564 5 6 (136994537865100) box36647_11_gram302 box36647_11_gram303
private theorem box36647_11_gram301_checked : box36647_11_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram295_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram301_run box36647_11_gram301_left_eq box36647_11_gram301_right_eq box36647_11_gram302_checked box36647_11_gram303_checked

def box36647_11_gram295 : Tree 11 := .split 2 0x91549564 4 6 (-186899799350857) box36647_11_gram296 box36647_11_gram301
private theorem box36647_11_gram295_checked : box36647_11_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram295_run box36647_11_gram295_left_eq box36647_11_gram295_right_eq box36647_11_gram296_checked box36647_11_gram301_checked

private theorem box36647_11_gram304_run : box36647_11_gram294_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram294_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram294_right

private def box36647_11_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram294_right 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram304_left : Option (Grid 11) := box36647_11_gram304_leftRows.map Grid.ofRows
private theorem box36647_11_gram304_left_eq : splitChild? row36647Orientation.signs box36647_11_gram294_right 0 0 4 6 (-186899799350857) false = box36647_11_gram304_left := by decide +kernel

private def box36647_11_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram294_right 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram304_right : Option (Grid 11) := box36647_11_gram304_rightRows.map Grid.ofRows
private theorem box36647_11_gram304_right_eq : splitChild? row36647Orientation.signs box36647_11_gram294_right 0 0 4 6 (-186899799350857) true = box36647_11_gram304_right := by decide +kernel

private def box36647_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram304_left.bind (run row36647Orientation.signs 8 0x21a66194a9649864915442a6a49686949564))).map Grid.toRows)
private def box36647_11_gram305_run0 : Option (Grid 11) := box36647_11_gram305_run0Rows.map Grid.ofRows
private theorem box36647_11_gram305_run0_eq : (box36647_11_gram304_left.bind (run row36647Orientation.signs 8 0x21a66194a9649864915442a6a49686949564)) = box36647_11_gram305_run0 := by decide +kernel

private def box36647_11_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram305_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_11_gram305_run8 : Option (Grid 11) := box36647_11_gram305_run8Rows.map Grid.ofRows
private theorem box36647_11_gram305_run8_eq : (box36647_11_gram305_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_11_gram305_run8 := by decide +kernel

private theorem box36647_11_gram305_run : box36647_11_gram304_left.bind (run row36647Orientation.signs 9 0x21a66194a9649864915442a6a49686949564) = box36647_11_gram305_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a66194a9649864915442a6a49686949564 box36647_11_gram305_run0_eq (box36647_11_gram305_run8_eq)

private def box36647_11_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram305_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram305_left : Option (Grid 11) := box36647_11_gram305_leftRows.map Grid.ofRows
private theorem box36647_11_gram305_left_eq : splitChild? row36647Orientation.signs box36647_11_gram305_run8 0 0 5 6 (136994537865100) false = box36647_11_gram305_left := by decide +kernel

private def box36647_11_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram305_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram305_right : Option (Grid 11) := box36647_11_gram305_rightRows.map Grid.ofRows
private theorem box36647_11_gram305_right_eq : splitChild? row36647Orientation.signs box36647_11_gram305_run8 0 0 5 6 (136994537865100) true = box36647_11_gram305_right := by decide +kernel

private def box36647_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram305_left.bind (run row36647Orientation.signs 8 0x312085a6865485a681a62165865461546372865282a96194985491546152a052a961506185a6a265216595646152))).map Grid.toRows)
private def box36647_11_gram306_run0 : Option (Grid 11) := box36647_11_gram306_run0Rows.map Grid.ofRows
private theorem box36647_11_gram306_run0_eq : (box36647_11_gram305_left.bind (run row36647Orientation.signs 8 0x312085a6865485a681a62165865461546372865282a96194985491546152a052a961506185a6a265216595646152)) = box36647_11_gram306_run0 := by decide +kernel

private def box36647_11_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram306_run0.bind (run row36647Orientation.signs 8 0x312085a6865485a681a62165865461546372865282a96194985491546152))).map Grid.toRows)
private def box36647_11_gram306_run8 : Option (Grid 11) := box36647_11_gram306_run8Rows.map Grid.ofRows
private theorem box36647_11_gram306_run8_eq : (box36647_11_gram306_run0.bind (run row36647Orientation.signs 8 0x312085a6865485a681a62165865461546372865282a96194985491546152)) = box36647_11_gram306_run8 := by decide +kernel

private def box36647_11_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram306_run8.bind (run row36647Orientation.signs 7 0x312085a6865485a681a621658654))).map Grid.toRows)
private def box36647_11_gram306_run16 : Option (Grid 11) := box36647_11_gram306_run16Rows.map Grid.ofRows
private theorem box36647_11_gram306_run16_eq : (box36647_11_gram306_run8.bind (run row36647Orientation.signs 7 0x312085a6865485a681a621658654)) = box36647_11_gram306_run16 := by decide +kernel

private theorem box36647_11_gram306_run : box36647_11_gram305_left.bind (run row36647Orientation.signs 23 0x312085a6865485a681a62165865461546372865282a96194985491546152a052a961506185a6a265216595646152) = box36647_11_gram306_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x312085a6865485a681a62165865461546372865282a96194985491546152a052a961506185a6a265216595646152 box36647_11_gram306_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x312085a6865485a681a62165865461546372865282a96194985491546152 box36647_11_gram306_run8_eq (box36647_11_gram306_run16_eq))

private def box36647_11_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram306_run16 0 0 4 5 (43422172579306) false).map Grid.toRows)
private def box36647_11_gram306_left : Option (Grid 11) := box36647_11_gram306_leftRows.map Grid.ofRows
private theorem box36647_11_gram306_left_eq : splitChild? row36647Orientation.signs box36647_11_gram306_run16 0 0 4 5 (43422172579306) false = box36647_11_gram306_left := by decide +kernel

private def box36647_11_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram306_run16 0 0 4 5 (43422172579306) true).map Grid.toRows)
private def box36647_11_gram306_right : Option (Grid 11) := box36647_11_gram306_rightRows.map Grid.ofRows
private theorem box36647_11_gram306_right_eq : splitChild? row36647Orientation.signs box36647_11_gram306_run16 0 0 4 5 (43422172579306) true = box36647_11_gram306_right := by decide +kernel

private def box36647_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram306_left.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6a4654265a16521659564865461544251))).map Grid.toRows)
private def box36647_11_gram307_run0 : Option (Grid 11) := box36647_11_gram307_run0Rows.map Grid.ofRows
private theorem box36647_11_gram307_run0_eq : (box36647_11_gram306_left.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6a4654265a16521659564865461544251)) = box36647_11_gram307_run0 := by decide +kernel

private def box36647_11_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram307_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6))).map Grid.toRows)
private def box36647_11_gram307_run8 : Option (Grid 11) := box36647_11_gram307_run8Rows.map Grid.ofRows
private theorem box36647_11_gram307_run8_eq : (box36647_11_gram307_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6)) = box36647_11_gram307_run8 := by decide +kernel

private def box36647_11_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram307_run8.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154))).map Grid.toRows)
private def box36647_11_gram307_run16 : Option (Grid 11) := box36647_11_gram307_run16Rows.map Grid.ofRows
private theorem box36647_11_gram307_run16_eq : (box36647_11_gram307_run8.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154)) = box36647_11_gram307_run16 := by decide +kernel

private def box36647_11_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram307_run16.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854))).map Grid.toRows)
private def box36647_11_gram307_run24 : Option (Grid 11) := box36647_11_gram307_run24Rows.map Grid.ofRows
private theorem box36647_11_gram307_run24_eq : (box36647_11_gram307_run16.bind (run row36647Orientation.signs 8 0x2051504140a8a498408550844081a0618041812085a982a99854)) = box36647_11_gram307_run24 := by decide +kernel

private def box36647_11_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram307_run24.bind (run row36647Orientation.signs 5 0x2051504140a8a4984085))).map Grid.toRows)
private def box36647_11_gram307_run32 : Option (Grid 11) := box36647_11_gram307_run32Rows.map Grid.ofRows
private theorem box36647_11_gram307_run32_eq : (box36647_11_gram307_run24.bind (run row36647Orientation.signs 5 0x2051504140a8a4984085)) = box36647_11_gram307_run32 := by decide +kernel

private theorem box36647_11_gram307_run : box36647_11_gram306_left.bind (run row36647Orientation.signs 37 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6a4654265a16521659564865461544251) = box36647_11_gram307_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6a4654265a16521659564865461544251 box36647_11_gram307_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6 box36647_11_gram307_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154 box36647_11_gram307_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x2051504140a8a498408550844081a0618041812085a982a99854 box36647_11_gram307_run24_eq (box36647_11_gram307_run32_eq))))

def box36647_11_gram307 : Tree 11 := .close 37 0x2051504140a8a498408550844081a0618041812085a982a99854a96140518041502185a6927686549154815421546052506176514051502185a6a4654265a16521659564865461544251
private theorem box36647_11_gram307_checked : box36647_11_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram306_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram307_run (by decide +kernel)

private def box36647_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram306_right.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361a4654265a16595646354915461544251))).map Grid.toRows)
private def box36647_11_gram308_run0 : Option (Grid 11) := box36647_11_gram308_run0Rows.map Grid.ofRows
private theorem box36647_11_gram308_run0_eq : (box36647_11_gram306_right.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361a4654265a16595646354915461544251)) = box36647_11_gram308_run0 := by decide +kernel

private def box36647_11_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram308_run0.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361))).map Grid.toRows)
private def box36647_11_gram308_run8 : Option (Grid 11) := box36647_11_gram308_run8Rows.map Grid.ofRows
private theorem box36647_11_gram308_run8_eq : (box36647_11_gram308_run0.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361)) = box36647_11_gram308_run8 := by decide +kernel

private def box36647_11_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram308_run8.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a342))).map Grid.toRows)
private def box36647_11_gram308_run16 : Option (Grid 11) := box36647_11_gram308_run16Rows.map Grid.ofRows
private theorem box36647_11_gram308_run16_eq : (box36647_11_gram308_run8.bind (run row36647Orientation.signs 8 0x543043a840a8539740854081a061804193a8985481546052a342)) = box36647_11_gram308_run16 := by decide +kernel

private def box36647_11_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram308_run16.bind (run row36647Orientation.signs 5 0x543043a840a853974085))).map Grid.toRows)
private def box36647_11_gram308_run24 : Option (Grid 11) := box36647_11_gram308_run24Rows.map Grid.ofRows
private theorem box36647_11_gram308_run24_eq : (box36647_11_gram308_run16.bind (run row36647Orientation.signs 5 0x543043a840a853974085)) = box36647_11_gram308_run24 := by decide +kernel

private theorem box36647_11_gram308_run : box36647_11_gram306_right.bind (run row36647Orientation.signs 29 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361a4654265a16595646354915461544251) = box36647_11_gram308_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361a4654265a16595646354915461544251 box36647_11_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361 box36647_11_gram308_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x543043a840a8539740854081a061804193a8985481546052a342 box36647_11_gram308_run16_eq (box36647_11_gram308_run24_eq)))

def box36647_11_gram308 : Tree 11 := .close 29 0x543043a840a8539740854081a061804193a8985481546052a34250614051502185a943a82154a961a361a4654265a16595646354915461544251
private theorem box36647_11_gram308_checked : box36647_11_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram306_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram308_run (by decide +kernel)

def box36647_11_gram306 : Tree 11 := .split 23 0x312085a6865485a681a62165865461546372865282a96194985491546152a052a961506185a6a265216595646152 4 5 (43422172579306) box36647_11_gram307 box36647_11_gram308
private theorem box36647_11_gram306_checked : box36647_11_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram305_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram306_run box36647_11_gram306_left_eq box36647_11_gram306_right_eq box36647_11_gram307_checked box36647_11_gram308_checked

private def box36647_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram305_right.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961425181a921656194a96491546372615285a621a69276a465a265426595647652))).map Grid.toRows)
private def box36647_11_gram309_run0 : Option (Grid 11) := box36647_11_gram309_run0Rows.map Grid.ofRows
private theorem box36647_11_gram309_run0_eq : (box36647_11_gram305_right.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961425181a921656194a96491546372615285a621a69276a465a265426595647652)) = box36647_11_gram309_run0 := by decide +kernel

private def box36647_11_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram309_run0.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961425181a921656194a964915463726152))).map Grid.toRows)
private def box36647_11_gram309_run8 : Option (Grid 11) := box36647_11_gram309_run8Rows.map Grid.ofRows
private theorem box36647_11_gram309_run8_eq : (box36647_11_gram309_run0.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961425181a921656194a964915463726152)) = box36647_11_gram309_run8 := by decide +kernel

private def box36647_11_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram309_run8.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961))).map Grid.toRows)
private def box36647_11_gram309_run16 : Option (Grid 11) := box36647_11_gram309_run16Rows.map Grid.ofRows
private theorem box36647_11_gram309_run16_eq : (box36647_11_gram309_run8.bind (run row36647Orientation.signs 8 0x429692546152312085a94296985492542154a961)) = box36647_11_gram309_run16 := by decide +kernel

private def box36647_11_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram309_run16.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_11_gram309_run24 : Option (Grid 11) := box36647_11_gram309_run24Rows.map Grid.ofRows
private theorem box36647_11_gram309_run24_eq : (box36647_11_gram309_run16.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_11_gram309_run24 := by decide +kernel

private theorem box36647_11_gram309_run : box36647_11_gram305_right.bind (run row36647Orientation.signs 26 0x429692546152312085a94296985492542154a961425181a921656194a96491546372615285a621a69276a465a265426595647652) = box36647_11_gram309_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x429692546152312085a94296985492542154a961425181a921656194a96491546372615285a621a69276a465a265426595647652 box36647_11_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x429692546152312085a94296985492542154a961425181a921656194a964915463726152 box36647_11_gram309_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x429692546152312085a94296985492542154a961 box36647_11_gram309_run16_eq (box36647_11_gram309_run24_eq)))

private def box36647_11_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram309_run24 0 0 4 5 (43422172579306) false).map Grid.toRows)
private def box36647_11_gram309_left : Option (Grid 11) := box36647_11_gram309_leftRows.map Grid.ofRows
private theorem box36647_11_gram309_left_eq : splitChild? row36647Orientation.signs box36647_11_gram309_run24 0 0 4 5 (43422172579306) false = box36647_11_gram309_left := by decide +kernel

private def box36647_11_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram309_run24 0 0 4 5 (43422172579306) true).map Grid.toRows)
private def box36647_11_gram309_right : Option (Grid 11) := box36647_11_gram309_rightRows.map Grid.ofRows
private theorem box36647_11_gram309_right_eq : splitChild? row36647Orientation.signs box36647_11_gram309_run24 0 0 4 5 (43422172579306) true = box36647_11_gram309_right := by decide +kernel

private def box36647_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram309_left.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a94265a16595649854635491546154a961))).map Grid.toRows)
private def box36647_11_gram310_run0 : Option (Grid 11) := box36647_11_gram310_run0Rows.map Grid.ofRows
private theorem box36647_11_gram310_run0_eq : (box36647_11_gram309_left.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a94265a16595649854635491546154a961)) = box36647_11_gram310_run0 := by decide +kernel

private def box36647_11_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram310_run0.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a9))).map Grid.toRows)
private def box36647_11_gram310_run8 : Option (Grid 11) := box36647_11_gram310_run8Rows.map Grid.ofRows
private theorem box36647_11_gram310_run8_eq : (box36647_11_gram310_run0.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a9)) = box36647_11_gram310_run8 := by decide +kernel

private def box36647_11_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram310_run8.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854))).map Grid.toRows)
private def box36647_11_gram310_run16 : Option (Grid 11) := box36647_11_gram310_run16Rows.map Grid.ofRows
private theorem box36647_11_gram310_run16_eq : (box36647_11_gram310_run8.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854)) = box36647_11_gram310_run16 := by decide +kernel

private def box36647_11_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram310_run16.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081))).map Grid.toRows)
private def box36647_11_gram310_run24 : Option (Grid 11) := box36647_11_gram310_run24Rows.map Grid.ofRows
private theorem box36647_11_gram310_run24_eq : (box36647_11_gram310_run16.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081)) = box36647_11_gram310_run24 := by decide +kernel

private def box36647_11_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram310_run24.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a9))).map Grid.toRows)
private def box36647_11_gram310_run32 : Option (Grid 11) := box36647_11_gram310_run32Rows.map Grid.ofRows
private theorem box36647_11_gram310_run32_eq : (box36647_11_gram310_run24.bind (run row36647Orientation.signs 8 0x60a55084a08350826052a34250424081802132808210321085a982a9)) = box36647_11_gram310_run32 := by decide +kernel

private def box36647_11_gram310_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram310_run32.bind (run row36647Orientation.signs 6 0x60a55084a08350826052a342))).map Grid.toRows)
private def box36647_11_gram310_run40 : Option (Grid 11) := box36647_11_gram310_run40Rows.map Grid.ofRows
private theorem box36647_11_gram310_run40_eq : (box36647_11_gram310_run32.bind (run row36647Orientation.signs 6 0x60a55084a08350826052a342)) = box36647_11_gram310_run40 := by decide +kernel

private theorem box36647_11_gram310_run : box36647_11_gram309_left.bind (run row36647Orientation.signs 46 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a94265a16595649854635491546154a961) = box36647_11_gram310_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a94265a16595649854635491546154a961 box36647_11_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a9 box36647_11_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854 box36647_11_gram310_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081 box36647_11_gram310_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x60a55084a08350826052a34250424081802132808210321085a982a9 box36647_11_gram310_run32_eq (box36647_11_gram310_run40_eq)))))

def box36647_11_gram310 : Tree 11 := .close 46 0x60a55084a08350826052a34250424081802132808210321085a982a943a831845084985481548054a3424081a96140518041502185a943a8a4989854915481542154a961a3614051502185a94265a16595649854635491546154a961
private theorem box36647_11_gram310_checked : box36647_11_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram309_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram310_run (by decide +kernel)

private def box36647_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram309_right.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194956498549254915421549542a9614251))).map Grid.toRows)
private def box36647_11_gram311_run0 : Option (Grid 11) := box36647_11_gram311_run0Rows.map Grid.ofRows
private theorem box36647_11_gram311_run0_eq : (box36647_11_gram309_right.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194956498549254915421549542a9614251)) = box36647_11_gram311_run0 := by decide +kernel

private def box36647_11_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run0.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194))).map Grid.toRows)
private def box36647_11_gram311_run8 : Option (Grid 11) := box36647_11_gram311_run8Rows.map Grid.ofRows
private theorem box36647_11_gram311_run8_eq : (box36647_11_gram311_run0.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194)) = box36647_11_gram311_run8 := by decide +kernel

private def box36647_11_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run8.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a165985492549154815461542154))).map Grid.toRows)
private def box36647_11_gram311_run16 : Option (Grid 11) := box36647_11_gram311_run16Rows.map Grid.ofRows
private theorem box36647_11_gram311_run16_eq : (box36647_11_gram311_run8.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a165985492549154815461542154)) = box36647_11_gram311_run16 := by decide +kernel

private def box36647_11_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run16.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a9))).map Grid.toRows)
private def box36647_11_gram311_run24 : Option (Grid 11) := box36647_11_gram311_run24Rows.map Grid.ofRows
private theorem box36647_11_gram311_run24_eq : (box36647_11_gram311_run16.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a9)) = box36647_11_gram311_run24 := by decide +kernel

private def box36647_11_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run24.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154))).map Grid.toRows)
private def box36647_11_gram311_run32 : Option (Grid 11) := box36647_11_gram311_run32Rows.map Grid.ofRows
private theorem box36647_11_gram311_run32_eq : (box36647_11_gram311_run24.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021821085a982a942969854925481542154)) = box36647_11_gram311_run32 := by decide +kernel

private def box36647_11_gram311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run32.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021))).map Grid.toRows)
private def box36647_11_gram311_run40 : Option (Grid 11) := box36647_11_gram311_run40Rows.map Grid.ofRows
private theorem box36647_11_gram311_run40_eq : (box36647_11_gram311_run32.bind (run row36647Orientation.signs 8 0x8520821050848054508250424081405180415021)) = box36647_11_gram311_run40 := by decide +kernel

private def box36647_11_gram311_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram311_run40.bind (run row36647Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box36647_11_gram311_run48 : Option (Grid 11) := box36647_11_gram311_run48Rows.map Grid.ofRows
private theorem box36647_11_gram311_run48_eq : (box36647_11_gram311_run40.bind (run row36647Orientation.signs 2 0x85208210)) = box36647_11_gram311_run48 := by decide +kernel

private theorem box36647_11_gram311_run : box36647_11_gram309_right.bind (run row36647Orientation.signs 50 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194956498549254915421549542a9614251) = box36647_11_gram311_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194956498549254915421549542a9614251 box36647_11_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194 box36647_11_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a165985492549154815461542154 box36647_11_gram311_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a9 box36647_11_gram311_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x8520821050848054508250424081405180415021821085a982a942969854925481542154 box36647_11_gram311_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x8520821050848054508250424081405180415021 box36647_11_gram311_run40_eq (box36647_11_gram311_run48_eq))))))

def box36647_11_gram311 : Tree 11 := .close 50 0x8520821050848054508250424081405180415021821085a982a942969854925481542154805495624081a96140518041502185a94296a16598549254915481546154215461529542a9614051502185a942966194956498549254915421549542a9614251
private theorem box36647_11_gram311_checked : box36647_11_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram309_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram311_run (by decide +kernel)

def box36647_11_gram309 : Tree 11 := .split 26 0x429692546152312085a94296985492542154a961425181a921656194a96491546372615285a621a69276a465a265426595647652 4 5 (43422172579306) box36647_11_gram310 box36647_11_gram311
private theorem box36647_11_gram309_checked : box36647_11_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram305_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram309_run box36647_11_gram309_left_eq box36647_11_gram309_right_eq box36647_11_gram310_checked box36647_11_gram311_checked

def box36647_11_gram305 : Tree 11 := .split 9 0x21a66194a9649864915442a6a49686949564 5 6 (136994537865100) box36647_11_gram306 box36647_11_gram309
private theorem box36647_11_gram305_checked : box36647_11_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram304_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram305_run box36647_11_gram305_left_eq box36647_11_gram305_right_eq box36647_11_gram306_checked box36647_11_gram309_checked

private def box36647_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram304_right.bind (run row36647Orientation.signs 8 0x6152a9612154a06261526052425121a642656194a964915442a698649564))).map Grid.toRows)
private def box36647_11_gram312_run0 : Option (Grid 11) := box36647_11_gram312_run0Rows.map Grid.ofRows
private theorem box36647_11_gram312_run0_eq : (box36647_11_gram304_right.bind (run row36647Orientation.signs 8 0x6152a9612154a06261526052425121a642656194a964915442a698649564)) = box36647_11_gram312_run0 := by decide +kernel

private def box36647_11_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram312_run0.bind (run row36647Orientation.signs 7 0x6152a9612154a062615260524251))).map Grid.toRows)
private def box36647_11_gram312_run8 : Option (Grid 11) := box36647_11_gram312_run8Rows.map Grid.ofRows
private theorem box36647_11_gram312_run8_eq : (box36647_11_gram312_run0.bind (run row36647Orientation.signs 7 0x6152a9612154a062615260524251)) = box36647_11_gram312_run8 := by decide +kernel

private theorem box36647_11_gram312_run : box36647_11_gram304_right.bind (run row36647Orientation.signs 15 0x6152a9612154a06261526052425121a642656194a964915442a698649564) = box36647_11_gram312_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6152a9612154a06261526052425121a642656194a964915442a698649564 box36647_11_gram312_run0_eq (box36647_11_gram312_run8_eq)

private def box36647_11_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram312_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram312_left : Option (Grid 11) := box36647_11_gram312_leftRows.map Grid.ofRows
private theorem box36647_11_gram312_left_eq : splitChild? row36647Orientation.signs box36647_11_gram312_run8 0 0 5 6 (136994537865100) false = box36647_11_gram312_left := by decide +kernel

private def box36647_11_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram312_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram312_right : Option (Grid 11) := box36647_11_gram312_rightRows.map Grid.ofRows
private theorem box36647_11_gram312_right_eq : splitChild? row36647Orientation.signs box36647_11_gram312_run8 0 0 5 6 (136994537865100) true = box36647_11_gram312_right := by decide +kernel

private def box36647_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram312_left.bind (run row36647Orientation.signs 8 0x914090a840a8a4659854a061804185a981a99054a4526052a961506140515021a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_11_gram313_run0 : Option (Grid 11) := box36647_11_gram313_run0Rows.map Grid.ofRows
private theorem box36647_11_gram313_run0_eq : (box36647_11_gram312_left.bind (run row36647Orientation.signs 8 0x914090a840a8a4659854a061804185a981a99054a4526052a961506140515021a2654265a1652165956461546152)) = box36647_11_gram313_run0 := by decide +kernel

private def box36647_11_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram313_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4659854a061804185a981a99054a4526052a96150614051))).map Grid.toRows)
private def box36647_11_gram313_run8 : Option (Grid 11) := box36647_11_gram313_run8Rows.map Grid.ofRows
private theorem box36647_11_gram313_run8_eq : (box36647_11_gram313_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a4659854a061804185a981a99054a4526052a96150614051)) = box36647_11_gram313_run8 := by decide +kernel

private def box36647_11_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram313_run8.bind (run row36647Orientation.signs 7 0x914090a840a8a4659854a0618041))).map Grid.toRows)
private def box36647_11_gram313_run16 : Option (Grid 11) := box36647_11_gram313_run16Rows.map Grid.ofRows
private theorem box36647_11_gram313_run16_eq : (box36647_11_gram313_run8.bind (run row36647Orientation.signs 7 0x914090a840a8a4659854a0618041)) = box36647_11_gram313_run16 := by decide +kernel

private theorem box36647_11_gram313_run : box36647_11_gram312_left.bind (run row36647Orientation.signs 23 0x914090a840a8a4659854a061804185a981a99054a4526052a961506140515021a2654265a1652165956461546152) = box36647_11_gram313_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x914090a840a8a4659854a061804185a981a99054a4526052a961506140515021a2654265a1652165956461546152 box36647_11_gram313_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a8a4659854a061804185a981a99054a4526052a96150614051 box36647_11_gram313_run8_eq (box36647_11_gram313_run16_eq))

def box36647_11_gram313 : Tree 11 := .close 23 0x914090a840a8a4659854a061804185a981a99054a4526052a961506140515021a2654265a1652165956461546152
private theorem box36647_11_gram313_checked : box36647_11_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram312_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram313_run (by decide +kernel)

private def box36647_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram312_right.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a2654265a165216595646154615260525061))).map Grid.toRows)
private def box36647_11_gram314_run0 : Option (Grid 11) := box36647_11_gram314_run0Rows.map Grid.ofRows
private theorem box36647_11_gram314_run0_eq : (box36647_11_gram312_right.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a2654265a165216595646154615260525061)) = box36647_11_gram314_run0 := by decide +kernel

private def box36647_11_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram314_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a265))).map Grid.toRows)
private def box36647_11_gram314_run8 : Option (Grid 11) := box36647_11_gram314_run8Rows.map Grid.ofRows
private theorem box36647_11_gram314_run8_eq : (box36647_11_gram314_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a265)) = box36647_11_gram314_run8 := by decide +kernel

private def box36647_11_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram314_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a452))).map Grid.toRows)
private def box36647_11_gram314_run16 : Option (Grid 11) := box36647_11_gram314_run16Rows.map Grid.ofRows
private theorem box36647_11_gram314_run16_eq : (box36647_11_gram314_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a89854a961a0614051804185a981a998549154a452)) = box36647_11_gram314_run16 := by decide +kernel

private def box36647_11_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram314_run16.bind (run row36647Orientation.signs 6 0x8140812082a940a89854a961))).map Grid.toRows)
private def box36647_11_gram314_run24 : Option (Grid 11) := box36647_11_gram314_run24Rows.map Grid.ofRows
private theorem box36647_11_gram314_run24_eq : (box36647_11_gram314_run16.bind (run row36647Orientation.signs 6 0x8140812082a940a89854a961)) = box36647_11_gram314_run24 := by decide +kernel

private theorem box36647_11_gram314_run : box36647_11_gram312_right.bind (run row36647Orientation.signs 30 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a2654265a165216595646154615260525061) = box36647_11_gram314_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a2654265a165216595646154615260525061 box36647_11_gram314_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a265 box36647_11_gram314_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8140812082a940a89854a961a0614051804185a981a998549154a452 box36647_11_gram314_run16_eq (box36647_11_gram314_run24_eq)))

def box36647_11_gram314 : Tree 11 := .close 30 0x8140812082a940a89854a961a0614051804185a981a998549154a4526052a96150614051502185a9a465a2654265a165216595646154615260525061
private theorem box36647_11_gram314_checked : box36647_11_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram312_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram314_run (by decide +kernel)

def box36647_11_gram312 : Tree 11 := .split 15 0x6152a9612154a06261526052425121a642656194a964915442a698649564 5 6 (136994537865100) box36647_11_gram313 box36647_11_gram314
private theorem box36647_11_gram312_checked : box36647_11_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram304_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram312_run box36647_11_gram312_left_eq box36647_11_gram312_right_eq box36647_11_gram313_checked box36647_11_gram314_checked

def box36647_11_gram304 : Tree 11 := .split 0 0x0 4 6 (-186899799350857) box36647_11_gram305 box36647_11_gram312
private theorem box36647_11_gram304_checked : box36647_11_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram304_run box36647_11_gram304_left_eq box36647_11_gram304_right_eq box36647_11_gram305_checked box36647_11_gram312_checked

def box36647_11_gram294 : Tree 11 := .split 5 0x907285a682a642a6a265 4 5 (37184014893587) box36647_11_gram295 box36647_11_gram304
theorem box36647_11_gram294_checked : box36647_11_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram274_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram294_run box36647_11_gram294_left_eq box36647_11_gram294_right_eq box36647_11_gram295_checked box36647_11_gram304_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
