module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram625_run : box17503_11_gram597_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram597_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram597_right

private def box17503_11_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram597_right 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram625_left : Option (Grid 11) := box17503_11_gram625_leftRows.map Grid.ofRows
private theorem box17503_11_gram625_left_eq : splitChild? row17503Orientation.signs box17503_11_gram597_right 0 0 1 8 (54068895662763) false = box17503_11_gram625_left := by decide +kernel

private def box17503_11_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram597_right 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram625_right : Option (Grid 11) := box17503_11_gram625_rightRows.map Grid.ofRows
private theorem box17503_11_gram625_right_eq : splitChild? row17503Orientation.signs box17503_11_gram597_right 0 0 1 8 (54068895662763) true = box17503_11_gram625_right := by decide +kernel

private def box17503_11_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram625_left.bind (run row17503Orientation.signs 2 0x43818731))).map Grid.toRows)
private def box17503_11_gram626_run0 : Option (Grid 11) := box17503_11_gram626_run0Rows.map Grid.ofRows
private theorem box17503_11_gram626_run0_eq : (box17503_11_gram625_left.bind (run row17503Orientation.signs 2 0x43818731)) = box17503_11_gram626_run0 := by decide +kernel

private theorem box17503_11_gram626_run : box17503_11_gram625_left.bind (run row17503Orientation.signs 2 0x43818731) = box17503_11_gram626_run0 :=
  box17503_11_gram626_run0_eq

private def box17503_11_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram626_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram626_left : Option (Grid 11) := box17503_11_gram626_leftRows.map Grid.ofRows
private theorem box17503_11_gram626_left_eq : splitChild? row17503Orientation.signs box17503_11_gram626_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram626_left := by decide +kernel

private def box17503_11_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram626_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram626_right : Option (Grid 11) := box17503_11_gram626_rightRows.map Grid.ofRows
private theorem box17503_11_gram626_right_eq : splitChild? row17503Orientation.signs box17503_11_gram626_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram626_right := by decide +kernel

private def box17503_11_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram626_left.bind (run row17503Orientation.signs 7 0x4031431040314310403182a5a285))).map Grid.toRows)
private def box17503_11_gram627_run0 : Option (Grid 11) := box17503_11_gram627_run0Rows.map Grid.ofRows
private theorem box17503_11_gram627_run0_eq : (box17503_11_gram626_left.bind (run row17503Orientation.signs 7 0x4031431040314310403182a5a285)) = box17503_11_gram627_run0 := by decide +kernel

private theorem box17503_11_gram627_run : box17503_11_gram626_left.bind (run row17503Orientation.signs 7 0x4031431040314310403182a5a285) = box17503_11_gram627_run0 :=
  box17503_11_gram627_run0_eq

private def box17503_11_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram627_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram627_left : Option (Grid 11) := box17503_11_gram627_leftRows.map Grid.ofRows
private theorem box17503_11_gram627_left_eq : splitChild? row17503Orientation.signs box17503_11_gram627_run0 0 0 1 10 (124518222493661) false = box17503_11_gram627_left := by decide +kernel

private def box17503_11_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram627_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram627_right : Option (Grid 11) := box17503_11_gram627_rightRows.map Grid.ofRows
private theorem box17503_11_gram627_right_eq : splitChild? row17503Orientation.signs box17503_11_gram627_run0 0 0 1 10 (124518222493661) true = box17503_11_gram627_right := by decide +kernel

private def box17503_11_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram627_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_11_gram628_run0 : Option (Grid 11) := box17503_11_gram628_run0Rows.map Grid.ofRows
private theorem box17503_11_gram628_run0_eq : (box17503_11_gram627_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_11_gram628_run0 := by decide +kernel

private theorem box17503_11_gram628_run : box17503_11_gram627_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_11_gram628_run0 :=
  box17503_11_gram628_run0_eq

def box17503_11_gram628 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_11_gram628_checked : box17503_11_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram627_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram628_run (by decide +kernel)

private def box17503_11_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram627_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram629_run0 : Option (Grid 11) := box17503_11_gram629_run0Rows.map Grid.ofRows
private theorem box17503_11_gram629_run0_eq : (box17503_11_gram627_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram629_run0 := by decide +kernel

private theorem box17503_11_gram629_run : box17503_11_gram627_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram629_run0 :=
  box17503_11_gram629_run0_eq

private def box17503_11_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram629_run0 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram629_left : Option (Grid 11) := box17503_11_gram629_leftRows.map Grid.ofRows
private theorem box17503_11_gram629_left_eq : splitChild? row17503Orientation.signs box17503_11_gram629_run0 0 0 1 8 (29851025819508) false = box17503_11_gram629_left := by decide +kernel

private def box17503_11_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram629_run0 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram629_right : Option (Grid 11) := box17503_11_gram629_rightRows.map Grid.ofRows
private theorem box17503_11_gram629_right_eq : splitChild? row17503Orientation.signs box17503_11_gram629_run0 0 0 1 8 (29851025819508) true = box17503_11_gram629_right := by decide +kernel

private def box17503_11_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram629_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a081408184314310))).map Grid.toRows)
private def box17503_11_gram630_run0 : Option (Grid 11) := box17503_11_gram630_run0Rows.map Grid.ofRows
private theorem box17503_11_gram630_run0_eq : (box17503_11_gram629_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a081408184314310)) = box17503_11_gram630_run0 := by decide +kernel

private theorem box17503_11_gram630_run : box17503_11_gram629_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a081408184314310) = box17503_11_gram630_run0 :=
  box17503_11_gram630_run0_eq

def box17503_11_gram630 : Tree 11 := .close 8 0x8041403184a04381a081408184314310
private theorem box17503_11_gram630_checked : box17503_11_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram630_run (by decide +kernel)

private def box17503_11_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram629_right.bind (run row17503Orientation.signs 8 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a850a2a081908140819041843180314310))).map Grid.toRows)
private def box17503_11_gram631_run0 : Option (Grid 11) := box17503_11_gram631_run0Rows.map Grid.ofRows
private theorem box17503_11_gram631_run0_eq : (box17503_11_gram629_right.bind (run row17503Orientation.signs 8 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a850a2a081908140819041843180314310)) = box17503_11_gram631_run0 := by decide +kernel

private def box17503_11_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram631_run0.bind (run row17503Orientation.signs 8 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a8))).map Grid.toRows)
private def box17503_11_gram631_run8 : Option (Grid 11) := box17503_11_gram631_run8Rows.map Grid.ofRows
private theorem box17503_11_gram631_run8_eq : (box17503_11_gram631_run0.bind (run row17503Orientation.signs 8 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a8)) = box17503_11_gram631_run8 := by decide +kernel

private def box17503_11_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram631_run8.bind (run row17503Orientation.signs 7 0x8291928182a02180821021a9a285))).map Grid.toRows)
private def box17503_11_gram631_run16 : Option (Grid 11) := box17503_11_gram631_run16Rows.map Grid.ofRows
private theorem box17503_11_gram631_run16_eq : (box17503_11_gram631_run8.bind (run row17503Orientation.signs 7 0x8291928182a02180821021a9a285)) = box17503_11_gram631_run16 := by decide +kernel

private theorem box17503_11_gram631_run : box17503_11_gram629_right.bind (run row17503Orientation.signs 23 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a850a2a081908140819041843180314310) = box17503_11_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a850a2a081908140819041843180314310 box17503_11_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a8 box17503_11_gram631_run8_eq (box17503_11_gram631_run16_eq))

def box17503_11_gram631 : Tree 11 := .close 23 0x8291928182a02180821021a9a285918482a1804184a0a9802180a25050a850a2a081908140819041843180314310
private theorem box17503_11_gram631_checked : box17503_11_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram629_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram631_run (by decide +kernel)

def box17503_11_gram629 : Tree 11 := .split 1 0xa041 1 8 (29851025819508) box17503_11_gram630 box17503_11_gram631
private theorem box17503_11_gram629_checked : box17503_11_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram627_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram629_run box17503_11_gram629_left_eq box17503_11_gram629_right_eq box17503_11_gram630_checked box17503_11_gram631_checked

def box17503_11_gram627 : Tree 11 := .split 7 0x4031431040314310403182a5a285 1 10 (124518222493661) box17503_11_gram628 box17503_11_gram629
private theorem box17503_11_gram627_checked : box17503_11_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram626_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram627_run box17503_11_gram627_left_eq box17503_11_gram627_right_eq box17503_11_gram628_checked box17503_11_gram629_checked

private def box17503_11_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram626_right.bind (run row17503Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box17503_11_gram632_run0 : Option (Grid 11) := box17503_11_gram632_run0Rows.map Grid.ofRows
private theorem box17503_11_gram632_run0_eq : (box17503_11_gram626_right.bind (run row17503Orientation.signs 3 0x403143104031)) = box17503_11_gram632_run0 := by decide +kernel

private theorem box17503_11_gram632_run : box17503_11_gram626_right.bind (run row17503Orientation.signs 3 0x403143104031) = box17503_11_gram632_run0 :=
  box17503_11_gram632_run0_eq

private def box17503_11_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram632_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram632_left : Option (Grid 11) := box17503_11_gram632_leftRows.map Grid.ofRows
private theorem box17503_11_gram632_left_eq : splitChild? row17503Orientation.signs box17503_11_gram632_run0 0 0 1 10 (124518222493661) false = box17503_11_gram632_left := by decide +kernel

private def box17503_11_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram632_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram632_right : Option (Grid 11) := box17503_11_gram632_rightRows.map Grid.ofRows
private theorem box17503_11_gram632_right_eq : splitChild? row17503Orientation.signs box17503_11_gram632_run0 0 0 1 10 (124518222493661) true = box17503_11_gram632_right := by decide +kernel

private def box17503_11_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram632_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_11_gram633_run0 : Option (Grid 11) := box17503_11_gram633_run0Rows.map Grid.ofRows
private theorem box17503_11_gram633_run0_eq : (box17503_11_gram632_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_11_gram633_run0 := by decide +kernel

private theorem box17503_11_gram633_run : box17503_11_gram632_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_11_gram633_run0 :=
  box17503_11_gram633_run0_eq

def box17503_11_gram633 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_11_gram633_checked : box17503_11_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram632_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram633_run (by decide +kernel)

private def box17503_11_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram632_right.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a450a280a140a1a381a081a04140314310))).map Grid.toRows)
private def box17503_11_gram634_run0 : Option (Grid 11) := box17503_11_gram634_run0Rows.map Grid.ofRows
private theorem box17503_11_gram634_run0_eq : (box17503_11_gram632_right.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a450a280a140a1a381a081a04140314310)) = box17503_11_gram634_run0 := by decide +kernel

private def box17503_11_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram634_run0.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a4))).map Grid.toRows)
private def box17503_11_gram634_run8 : Option (Grid 11) := box17503_11_gram634_run8Rows.map Grid.ofRows
private theorem box17503_11_gram634_run8_eq : (box17503_11_gram634_run0.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a4)) = box17503_11_gram634_run8 := by decide +kernel

private def box17503_11_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram634_run8.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041))).map Grid.toRows)
private def box17503_11_gram634_run16 : Option (Grid 11) := box17503_11_gram634_run16Rows.map Grid.ofRows
private theorem box17503_11_gram634_run16_eq : (box17503_11_gram634_run8.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041)) = box17503_11_gram634_run16 := by decide +kernel

private def box17503_11_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram634_run16.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250))).map Grid.toRows)
private def box17503_11_gram634_run24 : Option (Grid 11) := box17503_11_gram634_run24Rows.map Grid.ofRows
private theorem box17503_11_gram634_run24_eq : (box17503_11_gram634_run16.bind (run row17503Orientation.signs 8 0x905292819081804184a092a082a0a980958092808250)) = box17503_11_gram634_run24 := by decide +kernel

private def box17503_11_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram634_run24.bind (run row17503Orientation.signs 3 0x905292819081))).map Grid.toRows)
private def box17503_11_gram634_run32 : Option (Grid 11) := box17503_11_gram634_run32Rows.map Grid.ofRows
private theorem box17503_11_gram634_run32_eq : (box17503_11_gram634_run24.bind (run row17503Orientation.signs 3 0x905292819081)) = box17503_11_gram634_run32 := by decide +kernel

private theorem box17503_11_gram634_run : box17503_11_gram632_right.bind (run row17503Orientation.signs 35 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a450a280a140a1a381a081a04140314310) = box17503_11_gram634_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a450a280a140a1a381a081a04140314310 box17503_11_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a4 box17503_11_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041 box17503_11_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292819081804184a092a082a0a980958092808250 box17503_11_gram634_run24_eq (box17503_11_gram634_run32_eq))))

def box17503_11_gram634 : Tree 11 := .close 35 0x905292819081804184a092a082a0a980958092808250213050a8a28591849084908140819041804184a082a032a081a0a25050a891a450a280a140a1a381a081a04140314310
private theorem box17503_11_gram634_checked : box17503_11_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram632_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram634_run (by decide +kernel)

def box17503_11_gram632 : Tree 11 := .split 3 0x403143104031 1 10 (124518222493661) box17503_11_gram633 box17503_11_gram634
private theorem box17503_11_gram632_checked : box17503_11_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram626_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram632_run box17503_11_gram632_left_eq box17503_11_gram632_right_eq box17503_11_gram633_checked box17503_11_gram634_checked

def box17503_11_gram626 : Tree 11 := .split 2 0x43818731 8 10 (-124518222493662) box17503_11_gram627 box17503_11_gram632
private theorem box17503_11_gram626_checked : box17503_11_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram625_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram626_run box17503_11_gram626_left_eq box17503_11_gram626_right_eq box17503_11_gram627_checked box17503_11_gram632_checked

private theorem box17503_11_gram635_run : box17503_11_gram625_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram625_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram625_right

private def box17503_11_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram625_right 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram635_left : Option (Grid 11) := box17503_11_gram635_leftRows.map Grid.ofRows
private theorem box17503_11_gram635_left_eq : splitChild? row17503Orientation.signs box17503_11_gram625_right 0 0 8 10 (-124518222493662) false = box17503_11_gram635_left := by decide +kernel

private def box17503_11_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram625_right 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram635_right : Option (Grid 11) := box17503_11_gram635_rightRows.map Grid.ofRows
private theorem box17503_11_gram635_right_eq : splitChild? row17503Orientation.signs box17503_11_gram625_right 0 0 8 10 (-124518222493662) true = box17503_11_gram635_right := by decide +kernel

private def box17503_11_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram635_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_11_gram636_run0 : Option (Grid 11) := box17503_11_gram636_run0Rows.map Grid.ofRows
private theorem box17503_11_gram636_run0_eq : (box17503_11_gram635_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram636_run0 := by decide +kernel

private theorem box17503_11_gram636_run : box17503_11_gram635_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_11_gram636_run0 :=
  box17503_11_gram636_run0_eq

private def box17503_11_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram636_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram636_left : Option (Grid 11) := box17503_11_gram636_leftRows.map Grid.ofRows
private theorem box17503_11_gram636_left_eq : splitChild? row17503Orientation.signs box17503_11_gram636_run0 0 0 1 10 (124518222493661) false = box17503_11_gram636_left := by decide +kernel

private def box17503_11_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram636_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram636_right : Option (Grid 11) := box17503_11_gram636_rightRows.map Grid.ofRows
private theorem box17503_11_gram636_right_eq : splitChild? row17503Orientation.signs box17503_11_gram636_run0 0 0 1 10 (124518222493661) true = box17503_11_gram636_right := by decide +kernel

private def box17503_11_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram636_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram637_run0 : Option (Grid 11) := box17503_11_gram637_run0Rows.map Grid.ofRows
private theorem box17503_11_gram637_run0_eq : (box17503_11_gram636_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram637_run0 := by decide +kernel

private theorem box17503_11_gram637_run : box17503_11_gram636_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram637_run0 :=
  box17503_11_gram637_run0_eq

private def box17503_11_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram637_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram637_left : Option (Grid 11) := box17503_11_gram637_leftRows.map Grid.ofRows
private theorem box17503_11_gram637_left_eq : splitChild? row17503Orientation.signs box17503_11_gram637_run0 0 0 1 8 (78286765506018) false = box17503_11_gram637_left := by decide +kernel

private def box17503_11_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram637_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram637_right : Option (Grid 11) := box17503_11_gram637_rightRows.map Grid.ofRows
private theorem box17503_11_gram637_right_eq : splitChild? row17503Orientation.signs box17503_11_gram637_run0 0 0 1 8 (78286765506018) true = box17503_11_gram637_right := by decide +kernel

private def box17503_11_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram637_left.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285918482a1408184a02180a08140818031))).map Grid.toRows)
private def box17503_11_gram638_run0 : Option (Grid 11) := box17503_11_gram638_run0Rows.map Grid.ofRows
private theorem box17503_11_gram638_run0_eq : (box17503_11_gram637_left.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285918482a1408184a02180a08140818031)) = box17503_11_gram638_run0 := by decide +kernel

private def box17503_11_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram638_run0.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285))).map Grid.toRows)
private def box17503_11_gram638_run8 : Option (Grid 11) := box17503_11_gram638_run8Rows.map Grid.ofRows
private theorem box17503_11_gram638_run8_eq : (box17503_11_gram638_run0.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285)) = box17503_11_gram638_run8 := by decide +kernel

private def box17503_11_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram638_run8.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a192819241))).map Grid.toRows)
private def box17503_11_gram638_run16 : Option (Grid 11) := box17503_11_gram638_run16Rows.map Grid.ofRows
private theorem box17503_11_gram638_run16_eq : (box17503_11_gram638_run8.bind (run row17503Orientation.signs 8 0x219821a77296a2859184976272a192819241)) = box17503_11_gram638_run16 := by decide +kernel

private def box17503_11_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram638_run16.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_11_gram638_run24 : Option (Grid 11) := box17503_11_gram638_run24Rows.map Grid.ofRows
private theorem box17503_11_gram638_run24_eq : (box17503_11_gram638_run16.bind (run row17503Orientation.signs 1 0x2198)) = box17503_11_gram638_run24 := by decide +kernel

private theorem box17503_11_gram638_run : box17503_11_gram637_left.bind (run row17503Orientation.signs 25 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285918482a1408184a02180a08140818031) = box17503_11_gram638_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285918482a1408184a02180a08140818031 box17503_11_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285 box17503_11_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296a2859184976272a192819241 box17503_11_gram638_run16_eq (box17503_11_gram638_run24_eq)))

def box17503_11_gram638 : Tree 11 := .close 25 0x219821a77296a2859184976272a19281924184a082a0428021808210421021a8a285918482a1408184a02180a08140818031
private theorem box17503_11_gram638_checked : box17503_11_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram637_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram638_run (by decide +kernel)

private def box17503_11_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram637_right.bind (run row17503Orientation.signs 8 0x90419184408184a05183408184a053a8a381a08140818031))).map Grid.toRows)
private def box17503_11_gram639_run0 : Option (Grid 11) := box17503_11_gram639_run0Rows.map Grid.ofRows
private theorem box17503_11_gram639_run0_eq : (box17503_11_gram637_right.bind (run row17503Orientation.signs 8 0x90419184408184a05183408184a053a8a381a08140818031)) = box17503_11_gram639_run0 := by decide +kernel

private def box17503_11_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram639_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0))).map Grid.toRows)
private def box17503_11_gram639_run8 : Option (Grid 11) := box17503_11_gram639_run8Rows.map Grid.ofRows
private theorem box17503_11_gram639_run8_eq : (box17503_11_gram639_run0.bind (run row17503Orientation.signs 4 0x90419184408184a0)) = box17503_11_gram639_run8 := by decide +kernel

private theorem box17503_11_gram639_run : box17503_11_gram637_right.bind (run row17503Orientation.signs 12 0x90419184408184a05183408184a053a8a381a08140818031) = box17503_11_gram639_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90419184408184a05183408184a053a8a381a08140818031 box17503_11_gram639_run0_eq (box17503_11_gram639_run8_eq)

private def box17503_11_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram639_run8 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram639_left : Option (Grid 11) := box17503_11_gram639_leftRows.map Grid.ofRows
private theorem box17503_11_gram639_left_eq : splitChild? row17503Orientation.signs box17503_11_gram639_run8 0 0 1 10 (112041907122222) false = box17503_11_gram639_left := by decide +kernel

private def box17503_11_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram639_run8 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram639_right : Option (Grid 11) := box17503_11_gram639_rightRows.map Grid.ofRows
private theorem box17503_11_gram639_right_eq : splitChild? row17503Orientation.signs box17503_11_gram639_run8 0 0 1 10 (112041907122222) true = box17503_11_gram639_right := by decide +kernel

private def box17503_11_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram639_left.bind (run row17503Orientation.signs 8 0x408184a0a087873170317183708387a1a081))).map Grid.toRows)
private def box17503_11_gram640_run0 : Option (Grid 11) := box17503_11_gram640_run0Rows.map Grid.ofRows
private theorem box17503_11_gram640_run0_eq : (box17503_11_gram639_left.bind (run row17503Orientation.signs 8 0x408184a0a087873170317183708387a1a081)) = box17503_11_gram640_run0 := by decide +kernel

private def box17503_11_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram640_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_11_gram640_run8 : Option (Grid 11) := box17503_11_gram640_run8Rows.map Grid.ofRows
private theorem box17503_11_gram640_run8_eq : (box17503_11_gram640_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_11_gram640_run8 := by decide +kernel

private theorem box17503_11_gram640_run : box17503_11_gram639_left.bind (run row17503Orientation.signs 9 0x408184a0a087873170317183708387a1a081) = box17503_11_gram640_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x408184a0a087873170317183708387a1a081 box17503_11_gram640_run0_eq (box17503_11_gram640_run8_eq)

private def box17503_11_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram640_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram640_left : Option (Grid 11) := box17503_11_gram640_leftRows.map Grid.ofRows
private theorem box17503_11_gram640_left_eq : splitChild? row17503Orientation.signs box17503_11_gram640_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram640_left := by decide +kernel

private def box17503_11_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram640_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram640_right : Option (Grid 11) := box17503_11_gram640_rightRows.map Grid.ofRows
private theorem box17503_11_gram640_right_eq : splitChild? row17503Orientation.signs box17503_11_gram640_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram640_right := by decide +kernel

private def box17503_11_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram640_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2818271a25184a0a9809580218051a850a882a59084a081408184a0))).map Grid.toRows)
private def box17503_11_gram641_run0 : Option (Grid 11) := box17503_11_gram641_run0Rows.map Grid.ofRows
private theorem box17503_11_gram641_run0_eq : (box17503_11_gram640_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2818271a25184a0a9809580218051a850a882a59084a081408184a0)) = box17503_11_gram641_run0 := by decide +kernel

private def box17503_11_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram641_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2818271a25184a0a9809580))).map Grid.toRows)
private def box17503_11_gram641_run8 : Option (Grid 11) := box17503_11_gram641_run8Rows.map Grid.ofRows
private theorem box17503_11_gram641_run8_eq : (box17503_11_gram641_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2818271a25184a0a9809580)) = box17503_11_gram641_run8 := by decide +kernel

private def box17503_11_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram641_run8.bind (run row17503Orientation.signs 4 0x809490a2a0829052))).map Grid.toRows)
private def box17503_11_gram641_run16 : Option (Grid 11) := box17503_11_gram641_run16Rows.map Grid.ofRows
private theorem box17503_11_gram641_run16_eq : (box17503_11_gram641_run8.bind (run row17503Orientation.signs 4 0x809490a2a0829052)) = box17503_11_gram641_run16 := by decide +kernel

private theorem box17503_11_gram641_run : box17503_11_gram640_left.bind (run row17503Orientation.signs 20 0x809490a2a082905292a182a1a2818271a25184a0a9809580218051a850a882a59084a081408184a0) = box17503_11_gram641_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2a082905292a182a1a2818271a25184a0a9809580218051a850a882a59084a081408184a0 box17503_11_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a082905292a182a1a2818271a25184a0a9809580 box17503_11_gram641_run8_eq (box17503_11_gram641_run16_eq))

def box17503_11_gram641 : Tree 11 := .close 20 0x809490a2a082905292a182a1a2818271a25184a0a9809580218051a850a882a59084a081408184a0
private theorem box17503_11_gram641_checked : box17503_11_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram641_run (by decide +kernel)

private def box17503_11_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram640_right.bind (run row17503Orientation.signs 8 0x8094905292a1a28140818271a25184a095802180215051a850a8a087a9849184908450a287a1a08184a0))).map Grid.toRows)
private def box17503_11_gram642_run0 : Option (Grid 11) := box17503_11_gram642_run0Rows.map Grid.ofRows
private theorem box17503_11_gram642_run0_eq : (box17503_11_gram640_right.bind (run row17503Orientation.signs 8 0x8094905292a1a28140818271a25184a095802180215051a850a8a087a9849184908450a287a1a08184a0)) = box17503_11_gram642_run0 := by decide +kernel

private def box17503_11_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram642_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a28140818271a25184a095802180215051a850a8))).map Grid.toRows)
private def box17503_11_gram642_run8 : Option (Grid 11) := box17503_11_gram642_run8Rows.map Grid.ofRows
private theorem box17503_11_gram642_run8_eq : (box17503_11_gram642_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a28140818271a25184a095802180215051a850a8)) = box17503_11_gram642_run8 := by decide +kernel

private def box17503_11_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram642_run8.bind (run row17503Orientation.signs 5 0x8094905292a1a2814081))).map Grid.toRows)
private def box17503_11_gram642_run16 : Option (Grid 11) := box17503_11_gram642_run16Rows.map Grid.ofRows
private theorem box17503_11_gram642_run16_eq : (box17503_11_gram642_run8.bind (run row17503Orientation.signs 5 0x8094905292a1a2814081)) = box17503_11_gram642_run16 := by decide +kernel

private theorem box17503_11_gram642_run : box17503_11_gram640_right.bind (run row17503Orientation.signs 21 0x8094905292a1a28140818271a25184a095802180215051a850a8a087a9849184908450a287a1a08184a0) = box17503_11_gram642_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a28140818271a25184a095802180215051a850a8a087a9849184908450a287a1a08184a0 box17503_11_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a28140818271a25184a095802180215051a850a8 box17503_11_gram642_run8_eq (box17503_11_gram642_run16_eq))

def box17503_11_gram642 : Tree 11 := .close 21 0x8094905292a1a28140818271a25184a095802180215051a850a8a087a9849184908450a287a1a08184a0
private theorem box17503_11_gram642_checked : box17503_11_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram642_run (by decide +kernel)

def box17503_11_gram640 : Tree 11 := .split 9 0x408184a0a087873170317183708387a1a081 8 10 (-136994537865101) box17503_11_gram641 box17503_11_gram642
private theorem box17503_11_gram640_checked : box17503_11_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram639_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram640_run box17503_11_gram640_left_eq box17503_11_gram640_right_eq box17503_11_gram641_checked box17503_11_gram642_checked

private def box17503_11_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram639_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a041))).map Grid.toRows)
private def box17503_11_gram643_run0 : Option (Grid 11) := box17503_11_gram643_run0Rows.map Grid.ofRows
private theorem box17503_11_gram643_run0_eq : (box17503_11_gram639_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a041)) = box17503_11_gram643_run0 := by decide +kernel

private theorem box17503_11_gram643_run : box17503_11_gram639_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a041) = box17503_11_gram643_run0 :=
  box17503_11_gram643_run0_eq

private def box17503_11_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram643_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram643_left : Option (Grid 11) := box17503_11_gram643_leftRows.map Grid.ofRows
private theorem box17503_11_gram643_left_eq : splitChild? row17503Orientation.signs box17503_11_gram643_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram643_left := by decide +kernel

private def box17503_11_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram643_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram643_right : Option (Grid 11) := box17503_11_gram643_rightRows.map Grid.ofRows
private theorem box17503_11_gram643_right_eq : splitChild? row17503Orientation.signs box17503_11_gram643_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram643_right := by decide +kernel

private def box17503_11_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram643_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a182a17281a251a980218051a882a591849084718387a184a0))).map Grid.toRows)
private def box17503_11_gram644_run0 : Option (Grid 11) := box17503_11_gram644_run0Rows.map Grid.ofRows
private theorem box17503_11_gram644_run0_eq : (box17503_11_gram643_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a182a17281a251a980218051a882a591849084718387a184a0)) = box17503_11_gram644_run0 := by decide +kernel

private def box17503_11_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram644_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a182a17281a251a980))).map Grid.toRows)
private def box17503_11_gram644_run8 : Option (Grid 11) := box17503_11_gram644_run8Rows.map Grid.ofRows
private theorem box17503_11_gram644_run8_eq : (box17503_11_gram644_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a182a17281a251a980)) = box17503_11_gram644_run8 := by decide +kernel

private def box17503_11_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram644_run8.bind (run row17503Orientation.signs 4 0x219882a721a77296))).map Grid.toRows)
private def box17503_11_gram644_run16 : Option (Grid 11) := box17503_11_gram644_run16Rows.map Grid.ofRows
private theorem box17503_11_gram644_run16_eq : (box17503_11_gram644_run8.bind (run row17503Orientation.signs 4 0x219882a721a77296)) = box17503_11_gram644_run16 := by decide +kernel

private theorem box17503_11_gram644_run : box17503_11_gram643_left.bind (run row17503Orientation.signs 20 0x219882a721a772969276a28597a192a182a17281a251a980218051a882a591849084718387a184a0) = box17503_11_gram644_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x219882a721a772969276a28597a192a182a17281a251a980218051a882a591849084718387a184a0 box17503_11_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a721a772969276a28597a192a182a17281a251a980 box17503_11_gram644_run8_eq (box17503_11_gram644_run16_eq))

def box17503_11_gram644 : Tree 11 := .close 20 0x219882a721a772969276a28597a192a182a17281a251a980218051a882a591849084718387a184a0
private theorem box17503_11_gram644_checked : box17503_11_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram643_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram644_run (by decide +kernel)

private def box17503_11_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram643_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a371873184a051a8718387a1a381a081408184a0))).map Grid.toRows)
private def box17503_11_gram645_run0 : Option (Grid 11) := box17503_11_gram645_run0Rows.map Grid.ofRows
private theorem box17503_11_gram645_run0_eq : (box17503_11_gram643_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a371873184a051a8718387a1a381a081408184a0)) = box17503_11_gram645_run0 := by decide +kernel

private def box17503_11_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram645_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a3718731))).map Grid.toRows)
private def box17503_11_gram645_run8 : Option (Grid 11) := box17503_11_gram645_run8Rows.map Grid.ofRows
private theorem box17503_11_gram645_run8_eq : (box17503_11_gram645_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a3718731)) = box17503_11_gram645_run8 := by decide +kernel

private def box17503_11_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram645_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a981))).map Grid.toRows)
private def box17503_11_gram645_run16 : Option (Grid 11) := box17503_11_gram645_run16Rows.map Grid.ofRows
private theorem box17503_11_gram645_run16_eq : (box17503_11_gram645_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182717296918492a1a981)) = box17503_11_gram645_run16 := by decide +kernel

private def box17503_11_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram645_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a285))).map Grid.toRows)
private def box17503_11_gram645_run24 : Option (Grid 11) := box17503_11_gram645_run24Rows.map Grid.ofRows
private theorem box17503_11_gram645_run24_eq : (box17503_11_gram645_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a285)) = box17503_11_gram645_run24 := by decide +kernel

private theorem box17503_11_gram645_run : box17503_11_gram643_right.bind (run row17503Orientation.signs 29 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a371873184a051a8718387a1a381a081408184a0) = box17503_11_gram645_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a371873184a051a8718387a1a381a081408184a0 box17503_11_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a3718731 box17503_11_gram645_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a89276a2857285a981978182717296918492a1a981 box17503_11_gram645_run16_eq (box17503_11_gram645_run24_eq)))

def box17503_11_gram645 : Tree 11 := .close 29 0x312021a932a89276a2857285a981978182717296918492a1a9819781725184a075a891844081a371873184a051a8718387a1a381a081408184a0
private theorem box17503_11_gram645_checked : box17503_11_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram643_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram645_run (by decide +kernel)

def box17503_11_gram643 : Tree 11 := .split 5 0x408184a0408184a0a041 8 10 (-136994537865101) box17503_11_gram644 box17503_11_gram645
private theorem box17503_11_gram643_checked : box17503_11_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram639_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram643_run box17503_11_gram643_left_eq box17503_11_gram643_right_eq box17503_11_gram644_checked box17503_11_gram645_checked

def box17503_11_gram639 : Tree 11 := .split 12 0x90419184408184a05183408184a053a8a381a08140818031 1 10 (112041907122222) box17503_11_gram640 box17503_11_gram643
private theorem box17503_11_gram639_checked : box17503_11_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram637_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram639_run box17503_11_gram639_left_eq box17503_11_gram639_right_eq box17503_11_gram640_checked box17503_11_gram643_checked

def box17503_11_gram637 : Tree 11 := .split 3 0xa041408184a1 1 8 (78286765506018) box17503_11_gram638 box17503_11_gram639
private theorem box17503_11_gram637_checked : box17503_11_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram636_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram637_run box17503_11_gram637_left_eq box17503_11_gram637_right_eq box17503_11_gram638_checked box17503_11_gram639_checked

private def box17503_11_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram636_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_11_gram646_run0 : Option (Grid 11) := box17503_11_gram646_run0Rows.map Grid.ofRows
private theorem box17503_11_gram646_run0_eq : (box17503_11_gram636_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_11_gram646_run0 := by decide +kernel

private theorem box17503_11_gram646_run : box17503_11_gram636_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_11_gram646_run0 :=
  box17503_11_gram646_run0_eq

private def box17503_11_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram646_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram646_left : Option (Grid 11) := box17503_11_gram646_leftRows.map Grid.ofRows
private theorem box17503_11_gram646_left_eq : splitChild? row17503Orientation.signs box17503_11_gram646_run0 0 0 1 8 (78286765506018) false = box17503_11_gram646_left := by decide +kernel

private def box17503_11_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram646_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram646_right : Option (Grid 11) := box17503_11_gram646_rightRows.map Grid.ofRows
private theorem box17503_11_gram646_right_eq : splitChild? row17503Orientation.signs box17503_11_gram646_run0 0 0 1 8 (78286765506018) true = box17503_11_gram646_right := by decide +kernel

private def box17503_11_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram646_left.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a08190814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_11_gram647_run0 : Option (Grid 11) := box17503_11_gram647_run0Rows.map Grid.ofRows
private theorem box17503_11_gram647_run0_eq : (box17503_11_gram646_left.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a08190814081a0419041218084a140818031)) = box17503_11_gram647_run0 := by decide +kernel

private def box17503_11_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram647_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a081))).map Grid.toRows)
private def box17503_11_gram647_run8 : Option (Grid 11) := box17503_11_gram647_run8Rows.map Grid.ofRows
private theorem box17503_11_gram647_run8_eq : (box17503_11_gram647_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a081)) = box17503_11_gram647_run8 := by decide +kernel

private def box17503_11_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram647_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a491849084))).map Grid.toRows)
private def box17503_11_gram647_run16 : Option (Grid 11) := box17503_11_gram647_run16Rows.map Grid.ofRows
private theorem box17503_11_gram647_run16_eq : (box17503_11_gram647_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849052928184a082a09580a28592a491849084)) = box17503_11_gram647_run16 := by decide +kernel

private def box17503_11_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram647_run16.bind (run row17503Orientation.signs 5 0xa940a920a28590849052))).map Grid.toRows)
private def box17503_11_gram647_run24 : Option (Grid 11) := box17503_11_gram647_run24Rows.map Grid.ofRows
private theorem box17503_11_gram647_run24_eq : (box17503_11_gram647_run16.bind (run row17503Orientation.signs 5 0xa940a920a28590849052)) = box17503_11_gram647_run24 := by decide +kernel

private theorem box17503_11_gram647_run : box17503_11_gram646_left.bind (run row17503Orientation.signs 29 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a08190814081a0419041218084a140818031) = box17503_11_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a08190814081a0419041218084a140818031 box17503_11_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a081 box17503_11_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920a28590849052928184a082a09580a28592a491849084 box17503_11_gram647_run16_eq (box17503_11_gram647_run24_eq)))

def box17503_11_gram647 : Tree 11 := .close 29 0xa940a920a28590849052928184a082a09580a28592a49184908482544281408184a0a980421050a8a08190814081a0419041218084a140818031
private theorem box17503_11_gram647_checked : box17503_11_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram646_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram647_run (by decide +kernel)

private def box17503_11_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram646_right.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_11_gram648_run0 : Option (Grid 11) := box17503_11_gram648_run0Rows.map Grid.ofRows
private theorem box17503_11_gram648_run0_eq : (box17503_11_gram646_right.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_11_gram648_run0 := by decide +kernel

private theorem box17503_11_gram648_run : box17503_11_gram646_right.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_11_gram648_run0 :=
  box17503_11_gram648_run0_eq

private def box17503_11_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram648_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram648_left : Option (Grid 11) := box17503_11_gram648_leftRows.map Grid.ofRows
private theorem box17503_11_gram648_left_eq : splitChild? row17503Orientation.signs box17503_11_gram648_run0 0 0 1 10 (136994537865100) false = box17503_11_gram648_left := by decide +kernel

private def box17503_11_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram648_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram648_right : Option (Grid 11) := box17503_11_gram648_rightRows.map Grid.ofRows
private theorem box17503_11_gram648_right_eq : splitChild? row17503Orientation.signs box17503_11_gram648_run0 0 0 1 10 (136994537865100) true = box17503_11_gram648_right := by decide +kernel

private def box17503_11_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram648_left.bind (run row17503Orientation.signs 7 0x90415183408184a053a8a081a371))).map Grid.toRows)
private def box17503_11_gram649_run0 : Option (Grid 11) := box17503_11_gram649_run0Rows.map Grid.ofRows
private theorem box17503_11_gram649_run0_eq : (box17503_11_gram648_left.bind (run row17503Orientation.signs 7 0x90415183408184a053a8a081a371)) = box17503_11_gram649_run0 := by decide +kernel

private theorem box17503_11_gram649_run : box17503_11_gram648_left.bind (run row17503Orientation.signs 7 0x90415183408184a053a8a081a371) = box17503_11_gram649_run0 :=
  box17503_11_gram649_run0_eq

private def box17503_11_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram649_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram649_left : Option (Grid 11) := box17503_11_gram649_leftRows.map Grid.ofRows
private theorem box17503_11_gram649_left_eq : splitChild? row17503Orientation.signs box17503_11_gram649_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram649_left := by decide +kernel

private def box17503_11_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram649_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram649_right : Option (Grid 11) := box17503_11_gram649_rightRows.map Grid.ofRows
private theorem box17503_11_gram649_right_eq : splitChild? row17503Orientation.signs box17503_11_gram649_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram649_right := by decide +kernel

private def box17503_11_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram649_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a28182a0a98095802180a2859184908482544281408184a042a0218050a882a5a081))).map Grid.toRows)
private def box17503_11_gram650_run0 : Option (Grid 11) := box17503_11_gram650_run0Rows.map Grid.ofRows
private theorem box17503_11_gram650_run0_eq : (box17503_11_gram649_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a28182a0a98095802180a2859184908482544281408184a042a0218050a882a5a081)) = box17503_11_gram650_run0 := by decide +kernel

private def box17503_11_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram650_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a28182a0a98095802180a285918490848254))).map Grid.toRows)
private def box17503_11_gram650_run8 : Option (Grid 11) := box17503_11_gram650_run8Rows.map Grid.ofRows
private theorem box17503_11_gram650_run8_eq : (box17503_11_gram650_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a28182a0a98095802180a285918490848254)) = box17503_11_gram650_run8 := by decide +kernel

private def box17503_11_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram650_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a281))).map Grid.toRows)
private def box17503_11_gram650_run16 : Option (Grid 11) := box17503_11_gram650_run16Rows.map Grid.ofRows
private theorem box17503_11_gram650_run16_eq : (box17503_11_gram650_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590a2a082905292a1a281)) = box17503_11_gram650_run16 := by decide +kernel

private theorem box17503_11_gram650_run : box17503_11_gram649_left.bind (run row17503Orientation.signs 24 0xa940a920a28590a2a082905292a1a28182a0a98095802180a2859184908482544281408184a042a0218050a882a5a081) = box17503_11_gram650_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa940a920a28590a2a082905292a1a28182a0a98095802180a2859184908482544281408184a042a0218050a882a5a081 box17503_11_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a920a28590a2a082905292a1a28182a0a98095802180a285918490848254 box17503_11_gram650_run8_eq (box17503_11_gram650_run16_eq))

def box17503_11_gram650 : Tree 11 := .close 24 0xa940a920a28590a2a082905292a1a28182a0a98095802180a2859184908482544281408184a042a0218050a882a5a081
private theorem box17503_11_gram650_checked : box17503_11_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram650_run (by decide +kernel)

private def box17503_11_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram649_right.bind (run row17503Orientation.signs 8 0x84a09184408184a051a8a081408184a0))).map Grid.toRows)
private def box17503_11_gram651_run0 : Option (Grid 11) := box17503_11_gram651_run0Rows.map Grid.ofRows
private theorem box17503_11_gram651_run0_eq : (box17503_11_gram649_right.bind (run row17503Orientation.signs 8 0x84a09184408184a051a8a081408184a0)) = box17503_11_gram651_run0 := by decide +kernel

private theorem box17503_11_gram651_run : box17503_11_gram649_right.bind (run row17503Orientation.signs 8 0x84a09184408184a051a8a081408184a0) = box17503_11_gram651_run0 :=
  box17503_11_gram651_run0_eq

private def box17503_11_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram651_run0 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram651_left : Option (Grid 11) := box17503_11_gram651_leftRows.map Grid.ofRows
private theorem box17503_11_gram651_left_eq : splitChild? row17503Orientation.signs box17503_11_gram651_run0 0 0 1 8 (90395700427646) false = box17503_11_gram651_left := by decide +kernel

private def box17503_11_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram651_run0 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram651_right : Option (Grid 11) := box17503_11_gram651_rightRows.map Grid.ofRows
private theorem box17503_11_gram651_right_eq : splitChild? row17503Orientation.signs box17503_11_gram651_run0 0 0 1 8 (90395700427646) true = box17503_11_gram651_right := by decide +kernel

private def box17503_11_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram651_left.bind (run row17503Orientation.signs 8 0x312021a932a8a285918482a1a981a381a2512180))).map Grid.toRows)
private def box17503_11_gram652_run0 : Option (Grid 11) := box17503_11_gram652_run0Rows.map Grid.ofRows
private theorem box17503_11_gram652_run0_eq : (box17503_11_gram651_left.bind (run row17503Orientation.signs 8 0x312021a932a8a285918482a1a981a381a2512180)) = box17503_11_gram652_run0 := by decide +kernel

private def box17503_11_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram652_run0.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_11_gram652_run8 : Option (Grid 11) := box17503_11_gram652_run8Rows.map Grid.ofRows
private theorem box17503_11_gram652_run8_eq : (box17503_11_gram652_run0.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_11_gram652_run8 := by decide +kernel

private theorem box17503_11_gram652_run : box17503_11_gram651_left.bind (run row17503Orientation.signs 10 0x312021a932a8a285918482a1a981a381a2512180) = box17503_11_gram652_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312021a932a8a285918482a1a981a381a2512180 box17503_11_gram652_run0_eq (box17503_11_gram652_run8_eq)

def box17503_11_gram652 : Tree 11 := .close 10 0x312021a932a8a285918482a1a981a381a2512180
private theorem box17503_11_gram652_checked : box17503_11_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram651_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram652_run (by decide +kernel)

private def box17503_11_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram651_right.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a2814081a25182a0a980218051a850a89184a08190818031))).map Grid.toRows)
private def box17503_11_gram653_run0 : Option (Grid 11) := box17503_11_gram653_run0Rows.map Grid.ofRows
private theorem box17503_11_gram653_run0_eq : (box17503_11_gram651_right.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a2814081a25182a0a980218051a850a89184a08190818031)) = box17503_11_gram653_run0 := by decide +kernel

private def box17503_11_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram653_run0.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a2814081a25182a0))).map Grid.toRows)
private def box17503_11_gram653_run8 : Option (Grid 11) := box17503_11_gram653_run8Rows.map Grid.ofRows
private theorem box17503_11_gram653_run8_eq : (box17503_11_gram653_run0.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a2814081a25182a0)) = box17503_11_gram653_run8 := by decide +kernel

private def box17503_11_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram653_run8.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_11_gram653_run16 : Option (Grid 11) := box17503_11_gram653_run16Rows.map Grid.ofRows
private theorem box17503_11_gram653_run16_eq : (box17503_11_gram653_run8.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_11_gram653_run16 := by decide +kernel

private theorem box17503_11_gram653_run : box17503_11_gram651_right.bind (run row17503Orientation.signs 18 0x806486926092605292a182a1a2814081a25182a0a980218051a850a89184a08190818031) = box17503_11_gram653_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x806486926092605292a182a1a2814081a25182a0a980218051a850a89184a08190818031 box17503_11_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x806486926092605292a182a1a2814081a25182a0 box17503_11_gram653_run8_eq (box17503_11_gram653_run16_eq))

def box17503_11_gram653 : Tree 11 := .close 18 0x806486926092605292a182a1a2814081a25182a0a980218051a850a89184a08190818031
private theorem box17503_11_gram653_checked : box17503_11_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram651_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram653_run (by decide +kernel)

def box17503_11_gram651 : Tree 11 := .split 8 0x84a09184408184a051a8a081408184a0 1 8 (90395700427646) box17503_11_gram652 box17503_11_gram653
private theorem box17503_11_gram651_checked : box17503_11_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram649_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram651_run box17503_11_gram651_left_eq box17503_11_gram651_right_eq box17503_11_gram652_checked box17503_11_gram653_checked

def box17503_11_gram649 : Tree 11 := .split 7 0x90415183408184a053a8a081a371 8 10 (-136994537865101) box17503_11_gram650 box17503_11_gram651
private theorem box17503_11_gram649_checked : box17503_11_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram648_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram649_run box17503_11_gram649_left_eq box17503_11_gram649_right_eq box17503_11_gram650_checked box17503_11_gram651_checked

private def box17503_11_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram648_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4))).map Grid.toRows)
private def box17503_11_gram654_run0 : Option (Grid 11) := box17503_11_gram654_run0Rows.map Grid.ofRows
private theorem box17503_11_gram654_run0_eq : (box17503_11_gram648_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4)) = box17503_11_gram654_run0 := by decide +kernel

private theorem box17503_11_gram654_run : box17503_11_gram648_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4) = box17503_11_gram654_run0 :=
  box17503_11_gram654_run0_eq

private def box17503_11_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram654_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram654_left : Option (Grid 11) := box17503_11_gram654_leftRows.map Grid.ofRows
private theorem box17503_11_gram654_left_eq : splitChild? row17503Orientation.signs box17503_11_gram654_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram654_left := by decide +kernel

private def box17503_11_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram654_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram654_right : Option (Grid 11) := box17503_11_gram654_rightRows.map Grid.ofRows
private theorem box17503_11_gram654_right_eq : splitChild? row17503Orientation.signs box17503_11_gram654_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram654_right := by decide +kernel

private def box17503_11_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram654_left.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052408184a082a091a850a882a5a285a081))).map Grid.toRows)
private def box17503_11_gram655_run0 : Option (Grid 11) := box17503_11_gram655_run0Rows.map Grid.ofRows
private theorem box17503_11_gram655_run0_eq : (box17503_11_gram654_left.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052408184a082a091a850a882a5a285a081)) = box17503_11_gram655_run0 := by decide +kernel

private def box17503_11_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram655_run0.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052))).map Grid.toRows)
private def box17503_11_gram655_run8 : Option (Grid 11) := box17503_11_gram655_run8Rows.map Grid.ofRows
private theorem box17503_11_gram655_run8_eq : (box17503_11_gram655_run0.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052)) = box17503_11_gram655_run8 := by decide +kernel

private def box17503_11_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram655_run8.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082))).map Grid.toRows)
private def box17503_11_gram655_run16 : Option (Grid 11) := box17503_11_gram655_run16Rows.map Grid.ofRows
private theorem box17503_11_gram655_run16_eq : (box17503_11_gram655_run8.bind (run row17503Orientation.signs 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082)) = box17503_11_gram655_run16 := by decide +kernel

private def box17503_11_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram655_run16.bind (run row17503Orientation.signs 8 0x846242a1823184906480218086208210))).map Grid.toRows)
private def box17503_11_gram655_run24 : Option (Grid 11) := box17503_11_gram655_run24Rows.map Grid.ofRows
private theorem box17503_11_gram655_run24_eq : (box17503_11_gram655_run16.bind (run row17503Orientation.signs 8 0x846242a1823184906480218086208210)) = box17503_11_gram655_run24 := by decide +kernel

private theorem box17503_11_gram655_run : box17503_11_gram654_left.bind (run row17503Orientation.signs 32 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052408184a082a091a850a882a5a285a081) = box17503_11_gram655_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052408184a082a091a850a882a5a285a081 box17503_11_gram655_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052 box17503_11_gram655_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x846242a18231849064802180862082104210321021a9a285608490a28692a082 box17503_11_gram655_run16_eq (box17503_11_gram655_run24_eq)))

def box17503_11_gram655 : Tree 11 := .close 32 0x846242a18231849064802180862082104210321021a9a285608490a28692a082905292a182a0a98095802180a2856052408184a082a091a850a882a5a285a081
private theorem box17503_11_gram655_checked : box17503_11_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram654_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram655_run (by decide +kernel)

private def box17503_11_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram654_right.bind (run row17503Orientation.signs 8 0xa98084a0605254a1408184a051a850a8a081))).map Grid.toRows)
private def box17503_11_gram656_run0 : Option (Grid 11) := box17503_11_gram656_run0Rows.map Grid.ofRows
private theorem box17503_11_gram656_run0_eq : (box17503_11_gram654_right.bind (run row17503Orientation.signs 8 0xa98084a0605254a1408184a051a850a8a081)) = box17503_11_gram656_run0 := by decide +kernel

private def box17503_11_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram656_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_11_gram656_run8 : Option (Grid 11) := box17503_11_gram656_run8Rows.map Grid.ofRows
private theorem box17503_11_gram656_run8_eq : (box17503_11_gram656_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_11_gram656_run8 := by decide +kernel

private theorem box17503_11_gram656_run : box17503_11_gram654_right.bind (run row17503Orientation.signs 9 0xa98084a0605254a1408184a051a850a8a081) = box17503_11_gram656_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98084a0605254a1408184a051a850a8a081 box17503_11_gram656_run0_eq (box17503_11_gram656_run8_eq)

private def box17503_11_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram656_run8 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram656_left : Option (Grid 11) := box17503_11_gram656_leftRows.map Grid.ofRows
private theorem box17503_11_gram656_left_eq : splitChild? row17503Orientation.signs box17503_11_gram656_run8 0 0 1 8 (90395700427646) false = box17503_11_gram656_left := by decide +kernel

private def box17503_11_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram656_run8 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram656_right : Option (Grid 11) := box17503_11_gram656_rightRows.map Grid.ofRows
private theorem box17503_11_gram656_right_eq : splitChild? row17503Orientation.signs box17503_11_gram656_run8 0 0 1 8 (90395700427646) true = box17503_11_gram656_right := by decide +kernel

private def box17503_11_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram656_left.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a280a2859184825492a14281a081425180312180))).map Grid.toRows)
private def box17503_11_gram657_run0 : Option (Grid 11) := box17503_11_gram657_run0Rows.map Grid.ofRows
private theorem box17503_11_gram657_run0_eq : (box17503_11_gram656_left.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a280a2859184825492a14281a081425180312180)) = box17503_11_gram657_run0 := by decide +kernel

private def box17503_11_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram657_run0.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a280a285))).map Grid.toRows)
private def box17503_11_gram657_run8 : Option (Grid 11) := box17503_11_gram657_run8Rows.map Grid.ofRows
private theorem box17503_11_gram657_run8_eq : (box17503_11_gram657_run0.bind (run row17503Orientation.signs 8 0x908290529281908182a09580a280a285)) = box17503_11_gram657_run8 := by decide +kernel

private theorem box17503_11_gram657_run : box17503_11_gram656_left.bind (run row17503Orientation.signs 16 0x908290529281908182a09580a280a2859184825492a14281a081425180312180) = box17503_11_gram657_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x908290529281908182a09580a280a2859184825492a14281a081425180312180 box17503_11_gram657_run0_eq (box17503_11_gram657_run8_eq)

def box17503_11_gram657 : Tree 11 := .close 16 0x908290529281908182a09580a280a2859184825492a14281a081425180312180
private theorem box17503_11_gram657_checked : box17503_11_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram656_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram657_run (by decide +kernel)

private def box17503_11_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram656_right.bind (run row17503Orientation.signs 8 0x8420429692a14281a2514251a98064802180908140818031))).map Grid.toRows)
private def box17503_11_gram658_run0 : Option (Grid 11) := box17503_11_gram658_run0Rows.map Grid.ofRows
private theorem box17503_11_gram658_run0_eq : (box17503_11_gram656_right.bind (run row17503Orientation.signs 8 0x8420429692a14281a2514251a98064802180908140818031)) = box17503_11_gram658_run0 := by decide +kernel

private def box17503_11_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram658_run0.bind (run row17503Orientation.signs 4 0x8420429692a14281))).map Grid.toRows)
private def box17503_11_gram658_run8 : Option (Grid 11) := box17503_11_gram658_run8Rows.map Grid.ofRows
private theorem box17503_11_gram658_run8_eq : (box17503_11_gram658_run0.bind (run row17503Orientation.signs 4 0x8420429692a14281)) = box17503_11_gram658_run8 := by decide +kernel

private theorem box17503_11_gram658_run : box17503_11_gram656_right.bind (run row17503Orientation.signs 12 0x8420429692a14281a2514251a98064802180908140818031) = box17503_11_gram658_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8420429692a14281a2514251a98064802180908140818031 box17503_11_gram658_run0_eq (box17503_11_gram658_run8_eq)

def box17503_11_gram658 : Tree 11 := .close 12 0x8420429692a14281a2514251a98064802180908140818031
private theorem box17503_11_gram658_checked : box17503_11_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram656_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram658_run (by decide +kernel)

def box17503_11_gram656 : Tree 11 := .split 9 0xa98084a0605254a1408184a051a850a8a081 1 8 (90395700427646) box17503_11_gram657 box17503_11_gram658
private theorem box17503_11_gram656_checked : box17503_11_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram656_run box17503_11_gram656_left_eq box17503_11_gram656_right_eq box17503_11_gram657_checked box17503_11_gram658_checked

def box17503_11_gram654 : Tree 11 := .split 4 0x9081904191a451a4 8 10 (-136994537865101) box17503_11_gram655 box17503_11_gram656
private theorem box17503_11_gram654_checked : box17503_11_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram648_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram654_run box17503_11_gram654_left_eq box17503_11_gram654_right_eq box17503_11_gram655_checked box17503_11_gram656_checked

def box17503_11_gram648 : Tree 11 := .split 3 0xa04140818031 1 10 (136994537865100) box17503_11_gram649 box17503_11_gram654
private theorem box17503_11_gram648_checked : box17503_11_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram646_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram648_run box17503_11_gram648_left_eq box17503_11_gram648_right_eq box17503_11_gram649_checked box17503_11_gram654_checked

def box17503_11_gram646 : Tree 11 := .split 2 0x91a484a1 1 8 (78286765506018) box17503_11_gram647 box17503_11_gram648
private theorem box17503_11_gram646_checked : box17503_11_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram636_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram646_run box17503_11_gram646_left_eq box17503_11_gram646_right_eq box17503_11_gram647_checked box17503_11_gram648_checked

def box17503_11_gram636 : Tree 11 := .split 2 0x82a5a285 1 10 (124518222493661) box17503_11_gram637 box17503_11_gram646
private theorem box17503_11_gram636_checked : box17503_11_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram635_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram636_run box17503_11_gram636_left_eq box17503_11_gram636_right_eq box17503_11_gram637_checked box17503_11_gram646_checked

private theorem box17503_11_gram659_run : box17503_11_gram635_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram635_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram635_right

private def box17503_11_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram635_right 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram659_left : Option (Grid 11) := box17503_11_gram659_leftRows.map Grid.ofRows
private theorem box17503_11_gram659_left_eq : splitChild? row17503Orientation.signs box17503_11_gram635_right 0 0 1 10 (124518222493661) false = box17503_11_gram659_left := by decide +kernel

private def box17503_11_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram635_right 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram659_right : Option (Grid 11) := box17503_11_gram659_rightRows.map Grid.ofRows
private theorem box17503_11_gram659_right_eq : splitChild? row17503Orientation.signs box17503_11_gram635_right 0 0 1 10 (124518222493661) true = box17503_11_gram659_right := by decide +kernel

private def box17503_11_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram659_left.bind (run row17503Orientation.signs 8 0x9184408184a0408184a0a081a041408184a1))).map Grid.toRows)
private def box17503_11_gram660_run0 : Option (Grid 11) := box17503_11_gram660_run0Rows.map Grid.ofRows
private theorem box17503_11_gram660_run0_eq : (box17503_11_gram659_left.bind (run row17503Orientation.signs 8 0x9184408184a0408184a0a081a041408184a1)) = box17503_11_gram660_run0 := by decide +kernel

private def box17503_11_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram660_run0.bind (run row17503Orientation.signs 1 0x9184))).map Grid.toRows)
private def box17503_11_gram660_run8 : Option (Grid 11) := box17503_11_gram660_run8Rows.map Grid.ofRows
private theorem box17503_11_gram660_run8_eq : (box17503_11_gram660_run0.bind (run row17503Orientation.signs 1 0x9184)) = box17503_11_gram660_run8 := by decide +kernel

private theorem box17503_11_gram660_run : box17503_11_gram659_left.bind (run row17503Orientation.signs 9 0x9184408184a0408184a0a081a041408184a1) = box17503_11_gram660_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9184408184a0408184a0a081a041408184a1 box17503_11_gram660_run0_eq (box17503_11_gram660_run8_eq)

private def box17503_11_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram660_run8 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram660_left : Option (Grid 11) := box17503_11_gram660_leftRows.map Grid.ofRows
private theorem box17503_11_gram660_left_eq : splitChild? row17503Orientation.signs box17503_11_gram660_run8 0 0 1 8 (78286765506018) false = box17503_11_gram660_left := by decide +kernel

private def box17503_11_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram660_run8 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram660_right : Option (Grid 11) := box17503_11_gram660_rightRows.map Grid.ofRows
private theorem box17503_11_gram660_right_eq : splitChild? row17503Orientation.signs box17503_11_gram660_run8 0 0 1 8 (78286765506018) true = box17503_11_gram660_right := by decide +kernel

private def box17503_11_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram660_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a082a0a25050a850a2a081408190418031))).map Grid.toRows)
private def box17503_11_gram661_run0 : Option (Grid 11) := box17503_11_gram661_run0Rows.map Grid.ofRows
private theorem box17503_11_gram661_run0_eq : (box17503_11_gram660_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a082a0a25050a850a2a081408190418031)) = box17503_11_gram661_run0 := by decide +kernel

private def box17503_11_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram661_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a0))).map Grid.toRows)
private def box17503_11_gram661_run8 : Option (Grid 11) := box17503_11_gram661_run8Rows.map Grid.ofRows
private theorem box17503_11_gram661_run8_eq : (box17503_11_gram661_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a0)) = box17503_11_gram661_run8 := by decide +kernel

private def box17503_11_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram661_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a09580))).map Grid.toRows)
private def box17503_11_gram661_run16 : Option (Grid 11) := box17503_11_gram661_run16Rows.map Grid.ofRows
private theorem box17503_11_gram661_run16_eq : (box17503_11_gram661_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a940a9207296a285905292a1a98182a09580)) = box17503_11_gram661_run16 := by decide +kernel

private def box17503_11_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram661_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a940))).map Grid.toRows)
private def box17503_11_gram661_run24 : Option (Grid 11) := box17503_11_gram661_run24Rows.map Grid.ofRows
private theorem box17503_11_gram661_run24_eq : (box17503_11_gram661_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a940)) = box17503_11_gram661_run24 := by decide +kernel

private theorem box17503_11_gram661_run : box17503_11_gram660_left.bind (run row17503Orientation.signs 29 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a082a0a25050a850a2a081408190418031) = box17503_11_gram661_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a082a0a25050a850a2a081408190418031 box17503_11_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a0 box17503_11_gram661_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a940a9207296a285905292a1a98182a09580 box17503_11_gram661_run16_eq (box17503_11_gram661_run24_eq)))

def box17503_11_gram661 : Tree 11 := .close 29 0x976297a192a172a1a940a9207296a285905292a1a98182a095802130321021a8a28591849084408184a082a0a25050a850a2a081408190418031
private theorem box17503_11_gram661_checked : box17503_11_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram660_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram661_run (by decide +kernel)

private def box17503_11_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram660_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram662_run0 : Option (Grid 11) := box17503_11_gram662_run0Rows.map Grid.ofRows
private theorem box17503_11_gram662_run0_eq : (box17503_11_gram660_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram662_run0 := by decide +kernel

private theorem box17503_11_gram662_run : box17503_11_gram660_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram662_run0 :=
  box17503_11_gram662_run0_eq

private def box17503_11_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram662_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram662_left : Option (Grid 11) := box17503_11_gram662_leftRows.map Grid.ofRows
private theorem box17503_11_gram662_left_eq : splitChild? row17503Orientation.signs box17503_11_gram662_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram662_left := by decide +kernel

private def box17503_11_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram662_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram662_right : Option (Grid 11) := box17503_11_gram662_rightRows.map Grid.ofRows
private theorem box17503_11_gram662_right_eq : splitChild? row17503Orientation.signs box17503_11_gram662_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram662_right := by decide +kernel

private def box17503_11_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram662_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087718387a170a882a587a3a381408184a0))).map Grid.toRows)
private def box17503_11_gram663_run0 : Option (Grid 11) := box17503_11_gram663_run0Rows.map Grid.ofRows
private theorem box17503_11_gram663_run0_eq : (box17503_11_gram662_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087718387a170a882a587a3a381408184a0)) = box17503_11_gram663_run0 := by decide +kernel

private def box17503_11_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram663_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087))).map Grid.toRows)
private def box17503_11_gram663_run8 : Option (Grid 11) := box17503_11_gram663_run8Rows.map Grid.ofRows
private theorem box17503_11_gram663_run8_eq : (box17503_11_gram663_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087)) = box17503_11_gram663_run8 := by decide +kernel

private def box17503_11_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram663_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082404210))).map Grid.toRows)
private def box17503_11_gram663_run16 : Option (Grid 11) := box17503_11_gram663_run16Rows.map Grid.ofRows
private theorem box17503_11_gram663_run16_eq : (box17503_11_gram663_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082404210)) = box17503_11_gram663_run16 := by decide +kernel

private def box17503_11_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram663_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_11_gram663_run24 : Option (Grid 11) := box17503_11_gram663_run24Rows.map Grid.ofRows
private theorem box17503_11_gram663_run24_eq : (box17503_11_gram663_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_11_gram663_run24 := by decide +kernel

private theorem box17503_11_gram663_run : box17503_11_gram662_left.bind (run row17503Orientation.signs 27 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087718387a170a882a587a3a381408184a0) = box17503_11_gram663_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087718387a170a882a587a3a381408184a0 box17503_11_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087 box17503_11_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a28572859184a981978184a082404210 box17503_11_gram663_run16_eq (box17503_11_gram663_run24_eq)))

def box17503_11_gram663 : Tree 11 := .close 27 0x312021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a087718387a170a882a587a3a381408184a0
private theorem box17503_11_gram663_checked : box17503_11_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram662_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram663_run (by decide +kernel)

private def box17503_11_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram662_right.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a070a8918487a350a2a381a081408184a0))).map Grid.toRows)
private def box17503_11_gram664_run0 : Option (Grid 11) := box17503_11_gram664_run0Rows.map Grid.ofRows
private theorem box17503_11_gram664_run0_eq : (box17503_11_gram662_right.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a070a8918487a350a2a381a081408184a0)) = box17503_11_gram664_run0 := by decide +kernel

private def box17503_11_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram664_run0.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a0))).map Grid.toRows)
private def box17503_11_gram664_run8 : Option (Grid 11) := box17503_11_gram664_run8Rows.map Grid.ofRows
private theorem box17503_11_gram664_run8_eq : (box17503_11_gram664_run0.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a0)) = box17503_11_gram664_run8 := by decide +kernel

private def box17503_11_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram664_run8.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a8))).map Grid.toRows)
private def box17503_11_gram664_run16 : Option (Grid 11) := box17503_11_gram664_run16Rows.map Grid.ofRows
private theorem box17503_11_gram664_run16_eq : (box17503_11_gram664_run8.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a8)) = box17503_11_gram664_run16 := by decide +kernel

private def box17503_11_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram664_run16.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a0))).map Grid.toRows)
private def box17503_11_gram664_run24 : Option (Grid 11) := box17503_11_gram664_run24Rows.map Grid.ofRows
private theorem box17503_11_gram664_run24_eq : (box17503_11_gram664_run16.bind (run row17503Orientation.signs 8 0x927672859243978193814381923184a082a0)) = box17503_11_gram664_run24 := by decide +kernel

private def box17503_11_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram664_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_11_gram664_run32 : Option (Grid 11) := box17503_11_gram664_run32Rows.map Grid.ofRows
private theorem box17503_11_gram664_run32_eq : (box17503_11_gram664_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_11_gram664_run32 := by decide +kernel

private theorem box17503_11_gram664_run : box17503_11_gram662_right.bind (run row17503Orientation.signs 33 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a070a8918487a350a2a381a081408184a0) = box17503_11_gram664_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a070a8918487a350a2a381a081408184a0 box17503_11_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a0 box17503_11_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a8 box17503_11_gram664_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x927672859243978193814381923184a082a0 box17503_11_gram664_run24_eq (box17503_11_gram664_run32_eq))))

def box17503_11_gram664 : Tree 11 := .close 33 0x927672859243978193814381923184a082a042a032a03270a2502150723075a851a870a850a8a387a087918487a1938184a070a8918487a350a2a381a081408184a0
private theorem box17503_11_gram664_checked : box17503_11_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram662_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram664_run (by decide +kernel)

def box17503_11_gram662 : Tree 11 := .split 2 0xa0818031 8 10 (-112041907122223) box17503_11_gram663 box17503_11_gram664
private theorem box17503_11_gram662_checked : box17503_11_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram660_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram662_run box17503_11_gram662_left_eq box17503_11_gram662_right_eq box17503_11_gram663_checked box17503_11_gram664_checked

def box17503_11_gram660 : Tree 11 := .split 9 0x9184408184a0408184a0a081a041408184a1 1 8 (78286765506018) box17503_11_gram661 box17503_11_gram662
private theorem box17503_11_gram660_checked : box17503_11_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram660_run box17503_11_gram660_left_eq box17503_11_gram660_right_eq box17503_11_gram661_checked box17503_11_gram662_checked

private def box17503_11_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram659_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_11_gram665_run0 : Option (Grid 11) := box17503_11_gram665_run0Rows.map Grid.ofRows
private theorem box17503_11_gram665_run0_eq : (box17503_11_gram659_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_11_gram665_run0 := by decide +kernel

private theorem box17503_11_gram665_run : box17503_11_gram659_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_11_gram665_run0 :=
  box17503_11_gram665_run0_eq

private def box17503_11_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram665_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram665_left : Option (Grid 11) := box17503_11_gram665_leftRows.map Grid.ofRows
private theorem box17503_11_gram665_left_eq : splitChild? row17503Orientation.signs box17503_11_gram665_run0 0 0 1 8 (78286765506018) false = box17503_11_gram665_left := by decide +kernel

private def box17503_11_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram665_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram665_right : Option (Grid 11) := box17503_11_gram665_rightRows.map Grid.ofRows
private theorem box17503_11_gram665_right_eq : splitChild? row17503Orientation.signs box17503_11_gram665_run0 0 0 1 8 (78286765506018) true = box17503_11_gram665_right := by decide +kernel

private def box17503_11_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram665_left.bind (run row17503Orientation.signs 8 0x2130431032104081904184a042a021a0a381a0818031))).map Grid.toRows)
private def box17503_11_gram666_run0 : Option (Grid 11) := box17503_11_gram666_run0Rows.map Grid.ofRows
private theorem box17503_11_gram666_run0_eq : (box17503_11_gram665_left.bind (run row17503Orientation.signs 8 0x2130431032104081904184a042a021a0a381a0818031)) = box17503_11_gram666_run0 := by decide +kernel

private def box17503_11_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram666_run0.bind (run row17503Orientation.signs 3 0x213043103210))).map Grid.toRows)
private def box17503_11_gram666_run8 : Option (Grid 11) := box17503_11_gram666_run8Rows.map Grid.ofRows
private theorem box17503_11_gram666_run8_eq : (box17503_11_gram666_run0.bind (run row17503Orientation.signs 3 0x213043103210)) = box17503_11_gram666_run8 := by decide +kernel

private theorem box17503_11_gram666_run : box17503_11_gram665_left.bind (run row17503Orientation.signs 11 0x2130431032104081904184a042a021a0a381a0818031) = box17503_11_gram666_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x2130431032104081904184a042a021a0a381a0818031 box17503_11_gram666_run0_eq (box17503_11_gram666_run8_eq)

private def box17503_11_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram666_run8 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram666_left : Option (Grid 11) := box17503_11_gram666_leftRows.map Grid.ofRows
private theorem box17503_11_gram666_left_eq : splitChild? row17503Orientation.signs box17503_11_gram666_run8 0 0 8 10 (-112041907122223) false = box17503_11_gram666_left := by decide +kernel

private def box17503_11_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram666_run8 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram666_right : Option (Grid 11) := box17503_11_gram666_rightRows.map Grid.ofRows
private theorem box17503_11_gram666_right_eq : splitChild? row17503Orientation.signs box17503_11_gram666_run8 0 0 8 10 (-112041907122223) true = box17503_11_gram666_right := by decide +kernel

private def box17503_11_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram666_left.bind (run row17503Orientation.signs 8 0x82919281923182a0a280218021308210321021a9a285a9808240421082a5938491849084408184a0))).map Grid.toRows)
private def box17503_11_gram667_run0 : Option (Grid 11) := box17503_11_gram667_run0Rows.map Grid.ofRows
private theorem box17503_11_gram667_run0_eq : (box17503_11_gram666_left.bind (run row17503Orientation.signs 8 0x82919281923182a0a280218021308210321021a9a285a9808240421082a5938491849084408184a0)) = box17503_11_gram667_run0 := by decide +kernel

private def box17503_11_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram667_run0.bind (run row17503Orientation.signs 8 0x82919281923182a0a280218021308210321021a9a285a980))).map Grid.toRows)
private def box17503_11_gram667_run8 : Option (Grid 11) := box17503_11_gram667_run8Rows.map Grid.ofRows
private theorem box17503_11_gram667_run8_eq : (box17503_11_gram667_run0.bind (run row17503Orientation.signs 8 0x82919281923182a0a280218021308210321021a9a285a980)) = box17503_11_gram667_run8 := by decide +kernel

private def box17503_11_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram667_run8.bind (run row17503Orientation.signs 4 0x82919281923182a0))).map Grid.toRows)
private def box17503_11_gram667_run16 : Option (Grid 11) := box17503_11_gram667_run16Rows.map Grid.ofRows
private theorem box17503_11_gram667_run16_eq : (box17503_11_gram667_run8.bind (run row17503Orientation.signs 4 0x82919281923182a0)) = box17503_11_gram667_run16 := by decide +kernel

private theorem box17503_11_gram667_run : box17503_11_gram666_left.bind (run row17503Orientation.signs 20 0x82919281923182a0a280218021308210321021a9a285a9808240421082a5938491849084408184a0) = box17503_11_gram667_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82919281923182a0a280218021308210321021a9a285a9808240421082a5938491849084408184a0 box17503_11_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281923182a0a280218021308210321021a9a285a980 box17503_11_gram667_run8_eq (box17503_11_gram667_run16_eq))

def box17503_11_gram667 : Tree 11 := .close 20 0x82919281923182a0a280218021308210321021a9a285a9808240421082a5938491849084408184a0
private theorem box17503_11_gram667_checked : box17503_11_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram666_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram667_run (by decide +kernel)

private def box17503_11_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram666_right.bind (run row17503Orientation.signs 8 0x809490529231403184a032a021a09580a25050a893849184908450a24381a08184a0))).map Grid.toRows)
private def box17503_11_gram668_run0 : Option (Grid 11) := box17503_11_gram668_run0Rows.map Grid.ofRows
private theorem box17503_11_gram668_run0_eq : (box17503_11_gram666_right.bind (run row17503Orientation.signs 8 0x809490529231403184a032a021a09580a25050a893849184908450a24381a08184a0)) = box17503_11_gram668_run0 := by decide +kernel

private def box17503_11_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram668_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a032a021a09580a250))).map Grid.toRows)
private def box17503_11_gram668_run8 : Option (Grid 11) := box17503_11_gram668_run8Rows.map Grid.ofRows
private theorem box17503_11_gram668_run8_eq : (box17503_11_gram668_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a032a021a09580a250)) = box17503_11_gram668_run8 := by decide +kernel

private def box17503_11_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram668_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram668_run16 : Option (Grid 11) := box17503_11_gram668_run16Rows.map Grid.ofRows
private theorem box17503_11_gram668_run16_eq : (box17503_11_gram668_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram668_run16 := by decide +kernel

private theorem box17503_11_gram668_run : box17503_11_gram666_right.bind (run row17503Orientation.signs 17 0x809490529231403184a032a021a09580a25050a893849184908450a24381a08184a0) = box17503_11_gram668_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529231403184a032a021a09580a25050a893849184908450a24381a08184a0 box17503_11_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529231403184a032a021a09580a250 box17503_11_gram668_run8_eq (box17503_11_gram668_run16_eq))

def box17503_11_gram668 : Tree 11 := .close 17 0x809490529231403184a032a021a09580a25050a893849184908450a24381a08184a0
private theorem box17503_11_gram668_checked : box17503_11_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram666_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram668_run (by decide +kernel)

def box17503_11_gram666 : Tree 11 := .split 11 0x2130431032104081904184a042a021a0a381a0818031 8 10 (-112041907122223) box17503_11_gram667 box17503_11_gram668
private theorem box17503_11_gram666_checked : box17503_11_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram665_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram666_run box17503_11_gram666_left_eq box17503_11_gram666_right_eq box17503_11_gram667_checked box17503_11_gram668_checked

private def box17503_11_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram665_right.bind (run row17503Orientation.signs 8 0x9580908190419184408184a050a8a08140818031))).map Grid.toRows)
private def box17503_11_gram669_run0 : Option (Grid 11) := box17503_11_gram669_run0Rows.map Grid.ofRows
private theorem box17503_11_gram669_run0_eq : (box17503_11_gram665_right.bind (run row17503Orientation.signs 8 0x9580908190419184408184a050a8a08140818031)) = box17503_11_gram669_run0 := by decide +kernel

private def box17503_11_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram669_run0.bind (run row17503Orientation.signs 2 0x95809081))).map Grid.toRows)
private def box17503_11_gram669_run8 : Option (Grid 11) := box17503_11_gram669_run8Rows.map Grid.ofRows
private theorem box17503_11_gram669_run8_eq : (box17503_11_gram669_run0.bind (run row17503Orientation.signs 2 0x95809081)) = box17503_11_gram669_run8 := by decide +kernel

private theorem box17503_11_gram669_run : box17503_11_gram665_right.bind (run row17503Orientation.signs 10 0x9580908190419184408184a050a8a08140818031) = box17503_11_gram669_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9580908190419184408184a050a8a08140818031 box17503_11_gram669_run0_eq (box17503_11_gram669_run8_eq)

private def box17503_11_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram669_run8 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram669_left : Option (Grid 11) := box17503_11_gram669_leftRows.map Grid.ofRows
private theorem box17503_11_gram669_left_eq : splitChild? row17503Orientation.signs box17503_11_gram669_run8 0 0 8 10 (-112041907122223) false = box17503_11_gram669_left := by decide +kernel

private def box17503_11_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram669_run8 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram669_right : Option (Grid 11) := box17503_11_gram669_rightRows.map Grid.ofRows
private theorem box17503_11_gram669_right_eq : splitChild? row17503Orientation.signs box17503_11_gram669_run8 0 0 8 10 (-112041907122223) true = box17503_11_gram669_right := by decide +kernel

private def box17503_11_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram669_left.bind (run row17503Orientation.signs 5 0x519882a59184408184a0))).map Grid.toRows)
private def box17503_11_gram670_run0 : Option (Grid 11) := box17503_11_gram670_run0Rows.map Grid.ofRows
private theorem box17503_11_gram670_run0_eq : (box17503_11_gram669_left.bind (run row17503Orientation.signs 5 0x519882a59184408184a0)) = box17503_11_gram670_run0 := by decide +kernel

private theorem box17503_11_gram670_run : box17503_11_gram669_left.bind (run row17503Orientation.signs 5 0x519882a59184408184a0) = box17503_11_gram670_run0 :=
  box17503_11_gram670_run0_eq

private def box17503_11_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram670_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram670_left : Option (Grid 11) := box17503_11_gram670_leftRows.map Grid.ofRows
private theorem box17503_11_gram670_left_eq : splitChild? row17503Orientation.signs box17503_11_gram670_run0 0 0 1 10 (136994537865100) false = box17503_11_gram670_left := by decide +kernel

private def box17503_11_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram670_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram670_right : Option (Grid 11) := box17503_11_gram670_rightRows.map Grid.ofRows
private theorem box17503_11_gram670_right_eq : splitChild? row17503Orientation.signs box17503_11_gram670_run0 0 0 1 10 (136994537865100) true = box17503_11_gram670_right := by decide +kernel

private def box17503_11_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram670_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a89084718387a1408184a051a850a887a3a381a081))).map Grid.toRows)
private def box17503_11_gram671_run0 : Option (Grid 11) := box17503_11_gram671_run0Rows.map Grid.ofRows
private theorem box17503_11_gram671_run0_eq : (box17503_11_gram670_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a89084718387a1408184a051a850a887a3a381a081)) = box17503_11_gram671_run0 := by decide +kernel

private def box17503_11_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram671_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a890847183))).map Grid.toRows)
private def box17503_11_gram671_run8 : Option (Grid 11) := box17503_11_gram671_run8Rows.map Grid.ofRows
private theorem box17503_11_gram671_run8_eq : (box17503_11_gram671_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a890847183)) = box17503_11_gram671_run8 := by decide +kernel

private def box17503_11_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram671_run8.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a251))).map Grid.toRows)
private def box17503_11_gram671_run16 : Option (Grid 11) := box17503_11_gram671_run16Rows.map Grid.ofRows
private theorem box17503_11_gram671_run16_eq : (box17503_11_gram671_run8.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a285728582a097819381a251)) = box17503_11_gram671_run16 := by decide +kernel

private def box17503_11_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram671_run16.bind (run row17503Orientation.signs 5 0x93212180213082103210))).map Grid.toRows)
private def box17503_11_gram671_run24 : Option (Grid 11) := box17503_11_gram671_run24Rows.map Grid.ofRows
private theorem box17503_11_gram671_run24_eq : (box17503_11_gram671_run16.bind (run row17503Orientation.signs 5 0x93212180213082103210)) = box17503_11_gram671_run24 := by decide +kernel

private theorem box17503_11_gram671_run : box17503_11_gram670_left.bind (run row17503Orientation.signs 29 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a89084718387a1408184a051a850a887a3a381a081) = box17503_11_gram671_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a89084718387a1408184a051a850a887a3a381a081 box17503_11_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a890847183 box17503_11_gram671_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9321218021308210321021a99276a285728582a097819381a251 box17503_11_gram671_run16_eq (box17503_11_gram671_run24_eq)))

def box17503_11_gram671 : Tree 11 := .close 29 0x9321218021308210321021a99276a285728582a097819381a2515198918484a0a980958075a89084718387a1408184a051a850a887a3a381a081
private theorem box17503_11_gram671_checked : box17503_11_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram671_run (by decide +kernel)

private def box17503_11_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram670_right.bind (run row17503Orientation.signs 6 0x84a0605254a151a850a8a041))).map Grid.toRows)
private def box17503_11_gram672_run0 : Option (Grid 11) := box17503_11_gram672_run0Rows.map Grid.ofRows
private theorem box17503_11_gram672_run0_eq : (box17503_11_gram670_right.bind (run row17503Orientation.signs 6 0x84a0605254a151a850a8a041)) = box17503_11_gram672_run0 := by decide +kernel

private theorem box17503_11_gram672_run : box17503_11_gram670_right.bind (run row17503Orientation.signs 6 0x84a0605254a151a850a8a041) = box17503_11_gram672_run0 :=
  box17503_11_gram672_run0_eq

private def box17503_11_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram672_run0 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram672_left : Option (Grid 11) := box17503_11_gram672_leftRows.map Grid.ofRows
private theorem box17503_11_gram672_left_eq : splitChild? row17503Orientation.signs box17503_11_gram672_run0 0 0 1 8 (90395700427646) false = box17503_11_gram672_left := by decide +kernel

private def box17503_11_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram672_run0 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram672_right : Option (Grid 11) := box17503_11_gram672_rightRows.map Grid.ofRows
private theorem box17503_11_gram672_right_eq : splitChild? row17503Orientation.signs box17503_11_gram672_run0 0 0 1 8 (90395700427646) true = box17503_11_gram672_right := by decide +kernel

private def box17503_11_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram672_left.bind (run row17503Orientation.signs 8 0x3120219832949384918492a182a1a98143814281a251425184a042a02180215051a850a89184a0818031))).map Grid.toRows)
private def box17503_11_gram673_run0 : Option (Grid 11) := box17503_11_gram673_run0Rows.map Grid.ofRows
private theorem box17503_11_gram673_run0_eq : (box17503_11_gram672_left.bind (run row17503Orientation.signs 8 0x3120219832949384918492a182a1a98143814281a251425184a042a02180215051a850a89184a0818031)) = box17503_11_gram673_run0 := by decide +kernel

private def box17503_11_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram673_run0.bind (run row17503Orientation.signs 8 0x3120219832949384918492a182a1a98143814281a251425184a0))).map Grid.toRows)
private def box17503_11_gram673_run8 : Option (Grid 11) := box17503_11_gram673_run8Rows.map Grid.ofRows
private theorem box17503_11_gram673_run8_eq : (box17503_11_gram673_run0.bind (run row17503Orientation.signs 8 0x3120219832949384918492a182a1a98143814281a251425184a0)) = box17503_11_gram673_run8 := by decide +kernel

private def box17503_11_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram673_run8.bind (run row17503Orientation.signs 5 0x31202198329493849184))).map Grid.toRows)
private def box17503_11_gram673_run16 : Option (Grid 11) := box17503_11_gram673_run16Rows.map Grid.ofRows
private theorem box17503_11_gram673_run16_eq : (box17503_11_gram673_run8.bind (run row17503Orientation.signs 5 0x31202198329493849184)) = box17503_11_gram673_run16 := by decide +kernel

private theorem box17503_11_gram673_run : box17503_11_gram672_left.bind (run row17503Orientation.signs 21 0x3120219832949384918492a182a1a98143814281a251425184a042a02180215051a850a89184a0818031) = box17503_11_gram673_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x3120219832949384918492a182a1a98143814281a251425184a042a02180215051a850a89184a0818031 box17503_11_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x3120219832949384918492a182a1a98143814281a251425184a0 box17503_11_gram673_run8_eq (box17503_11_gram673_run16_eq))

def box17503_11_gram673 : Tree 11 := .close 21 0x3120219832949384918492a182a1a98143814281a251425184a042a02180215051a850a89184a0818031
private theorem box17503_11_gram673_checked : box17503_11_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram672_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram673_run (by decide +kernel)

private def box17503_11_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram672_right.bind (run row17503Orientation.signs 8 0x8420821021a94296a28592a182a14281a251425164802180215051a850a8a9818031))).map Grid.toRows)
private def box17503_11_gram674_run0 : Option (Grid 11) := box17503_11_gram674_run0Rows.map Grid.ofRows
private theorem box17503_11_gram674_run0_eq : (box17503_11_gram672_right.bind (run row17503Orientation.signs 8 0x8420821021a94296a28592a182a14281a251425164802180215051a850a8a9818031)) = box17503_11_gram674_run0 := by decide +kernel

private def box17503_11_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram674_run0.bind (run row17503Orientation.signs 8 0x8420821021a94296a28592a182a14281a251))).map Grid.toRows)
private def box17503_11_gram674_run8 : Option (Grid 11) := box17503_11_gram674_run8Rows.map Grid.ofRows
private theorem box17503_11_gram674_run8_eq : (box17503_11_gram674_run0.bind (run row17503Orientation.signs 8 0x8420821021a94296a28592a182a14281a251)) = box17503_11_gram674_run8 := by decide +kernel

private def box17503_11_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram674_run8.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_11_gram674_run16 : Option (Grid 11) := box17503_11_gram674_run16Rows.map Grid.ofRows
private theorem box17503_11_gram674_run16_eq : (box17503_11_gram674_run8.bind (run row17503Orientation.signs 1 0x8420)) = box17503_11_gram674_run16 := by decide +kernel

private theorem box17503_11_gram674_run : box17503_11_gram672_right.bind (run row17503Orientation.signs 17 0x8420821021a94296a28592a182a14281a251425164802180215051a850a8a9818031) = box17503_11_gram674_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8420821021a94296a28592a182a14281a251425164802180215051a850a8a9818031 box17503_11_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8420821021a94296a28592a182a14281a251 box17503_11_gram674_run8_eq (box17503_11_gram674_run16_eq))

def box17503_11_gram674 : Tree 11 := .close 17 0x8420821021a94296a28592a182a14281a251425164802180215051a850a8a9818031
private theorem box17503_11_gram674_checked : box17503_11_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram672_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram674_run (by decide +kernel)

def box17503_11_gram672 : Tree 11 := .split 6 0x84a0605254a151a850a8a041 1 8 (90395700427646) box17503_11_gram673 box17503_11_gram674
private theorem box17503_11_gram672_checked : box17503_11_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram670_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram672_run box17503_11_gram672_left_eq box17503_11_gram672_right_eq box17503_11_gram673_checked box17503_11_gram674_checked

def box17503_11_gram670 : Tree 11 := .split 5 0x519882a59184408184a0 1 10 (136994537865100) box17503_11_gram671 box17503_11_gram672
private theorem box17503_11_gram670_checked : box17503_11_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram669_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram670_run box17503_11_gram670_left_eq box17503_11_gram670_right_eq box17503_11_gram671_checked box17503_11_gram672_checked

private def box17503_11_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram669_right.bind (run row17503Orientation.signs 6 0x5198918484a0a081408184a0))).map Grid.toRows)
private def box17503_11_gram675_run0 : Option (Grid 11) := box17503_11_gram675_run0Rows.map Grid.ofRows
private theorem box17503_11_gram675_run0_eq : (box17503_11_gram669_right.bind (run row17503Orientation.signs 6 0x5198918484a0a081408184a0)) = box17503_11_gram675_run0 := by decide +kernel

private theorem box17503_11_gram675_run : box17503_11_gram669_right.bind (run row17503Orientation.signs 6 0x5198918484a0a081408184a0) = box17503_11_gram675_run0 :=
  box17503_11_gram675_run0_eq

private def box17503_11_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram675_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram675_left : Option (Grid 11) := box17503_11_gram675_leftRows.map Grid.ofRows
private theorem box17503_11_gram675_left_eq : splitChild? row17503Orientation.signs box17503_11_gram675_run0 0 0 1 10 (136994537865100) false = box17503_11_gram675_left := by decide +kernel

private def box17503_11_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram675_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram675_right : Option (Grid 11) := box17503_11_gram675_rightRows.map Grid.ofRows
private theorem box17503_11_gram675_right_eq : splitChild? row17503Orientation.signs box17503_11_gram675_run0 0 0 1 10 (136994537865100) true = box17503_11_gram675_right := by decide +kernel

private def box17503_11_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram675_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a25184a021a075a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_11_gram676_run0 : Option (Grid 11) := box17503_11_gram676_run0Rows.map Grid.ofRows
private theorem box17503_11_gram676_run0_eq : (box17503_11_gram675_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a25184a021a075a851a850a887a3a381a081)) = box17503_11_gram676_run0 := by decide +kernel

private def box17503_11_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram676_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a251))).map Grid.toRows)
private def box17503_11_gram676_run8 : Option (Grid 11) := box17503_11_gram676_run8Rows.map Grid.ofRows
private theorem box17503_11_gram676_run8_eq : (box17503_11_gram676_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a251)) = box17503_11_gram676_run8 := by decide +kernel

private def box17503_11_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram676_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a095807480))).map Grid.toRows)
private def box17503_11_gram676_run16 : Option (Grid 11) := box17503_11_gram676_run16Rows.map Grid.ofRows
private theorem box17503_11_gram676_run16_eq : (box17503_11_gram676_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a1978182a042a095807480)) = box17503_11_gram676_run16 := by decide +kernel

private def box17503_11_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram676_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_11_gram676_run24 : Option (Grid 11) := box17503_11_gram676_run24Rows.map Grid.ofRows
private theorem box17503_11_gram676_run24_eq : (box17503_11_gram676_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_11_gram676_run24 := by decide +kernel

private theorem box17503_11_gram676_run : box17503_11_gram675_left.bind (run row17503Orientation.signs 30 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a25184a021a075a851a850a887a3a381a081) = box17503_11_gram676_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a25184a021a075a851a850a887a3a381a081 box17503_11_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a251 box17503_11_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a2859285728574a1978182a042a095807480 box17503_11_gram676_run16_eq (box17503_11_gram676_run24_eq)))

def box17503_11_gram676 : Tree 11 := .close 30 0x429882a742a772969276a2859285728574a1978182a042a09580748074309084718387a175a143814081a25184a021a075a851a850a887a3a381a081
private theorem box17503_11_gram676_checked : box17503_11_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram675_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram676_run (by decide +kernel)

private def box17503_11_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram675_right.bind (run row17503Orientation.signs 8 0x905292a121a021a9a285a98182a0958091849084a25184a051a850a8a041))).map Grid.toRows)
private def box17503_11_gram677_run0 : Option (Grid 11) := box17503_11_gram677_run0Rows.map Grid.ofRows
private theorem box17503_11_gram677_run0_eq : (box17503_11_gram675_right.bind (run row17503Orientation.signs 8 0x905292a121a021a9a285a98182a0958091849084a25184a051a850a8a041)) = box17503_11_gram677_run0 := by decide +kernel

private def box17503_11_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram677_run0.bind (run row17503Orientation.signs 7 0x905292a121a021a9a285a98182a0))).map Grid.toRows)
private def box17503_11_gram677_run8 : Option (Grid 11) := box17503_11_gram677_run8Rows.map Grid.ofRows
private theorem box17503_11_gram677_run8_eq : (box17503_11_gram677_run0.bind (run row17503Orientation.signs 7 0x905292a121a021a9a285a98182a0)) = box17503_11_gram677_run8 := by decide +kernel

private theorem box17503_11_gram677_run : box17503_11_gram675_right.bind (run row17503Orientation.signs 15 0x905292a121a021a9a285a98182a0958091849084a25184a051a850a8a041) = box17503_11_gram677_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a121a021a9a285a98182a0958091849084a25184a051a850a8a041 box17503_11_gram677_run0_eq (box17503_11_gram677_run8_eq)

def box17503_11_gram677 : Tree 11 := .close 15 0x905292a121a021a9a285a98182a0958091849084a25184a051a850a8a041
private theorem box17503_11_gram677_checked : box17503_11_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram677_run (by decide +kernel)

def box17503_11_gram675 : Tree 11 := .split 6 0x5198918484a0a081408184a0 1 10 (136994537865100) box17503_11_gram676 box17503_11_gram677
private theorem box17503_11_gram675_checked : box17503_11_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram669_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram675_run box17503_11_gram675_left_eq box17503_11_gram675_right_eq box17503_11_gram676_checked box17503_11_gram677_checked

def box17503_11_gram669 : Tree 11 := .split 10 0x9580908190419184408184a050a8a08140818031 8 10 (-112041907122223) box17503_11_gram670 box17503_11_gram675
private theorem box17503_11_gram669_checked : box17503_11_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram665_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram669_run box17503_11_gram669_left_eq box17503_11_gram669_right_eq box17503_11_gram670_checked box17503_11_gram675_checked

def box17503_11_gram665 : Tree 11 := .split 3 0xa041408184a1 1 8 (78286765506018) box17503_11_gram666 box17503_11_gram669
private theorem box17503_11_gram665_checked : box17503_11_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram665_run box17503_11_gram665_left_eq box17503_11_gram665_right_eq box17503_11_gram666_checked box17503_11_gram669_checked

def box17503_11_gram659 : Tree 11 := .split 0 0x0 1 10 (124518222493661) box17503_11_gram660 box17503_11_gram665
private theorem box17503_11_gram659_checked : box17503_11_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram635_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram659_run box17503_11_gram659_left_eq box17503_11_gram659_right_eq box17503_11_gram660_checked box17503_11_gram665_checked

def box17503_11_gram635 : Tree 11 := .split 0 0x0 8 10 (-124518222493662) box17503_11_gram636 box17503_11_gram659
private theorem box17503_11_gram635_checked : box17503_11_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram625_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram635_run box17503_11_gram635_left_eq box17503_11_gram635_right_eq box17503_11_gram636_checked box17503_11_gram659_checked

def box17503_11_gram625 : Tree 11 := .split 0 0x0 1 8 (54068895662763) box17503_11_gram626 box17503_11_gram635
theorem box17503_11_gram625_checked : box17503_11_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram597_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram625_run box17503_11_gram625_left_eq box17503_11_gram625_right_eq box17503_11_gram626_checked box17503_11_gram635_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
