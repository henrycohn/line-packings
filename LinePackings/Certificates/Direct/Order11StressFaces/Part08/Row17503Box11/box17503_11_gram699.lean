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
private def box17503_11_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram698_left.bind (run row17503Orientation.signs 8 0x90414031431091a440314310a983a3414031438170818731))).map Grid.toRows)
private def box17503_11_gram699_run0 : Option (Grid 11) := box17503_11_gram699_run0Rows.map Grid.ofRows
private theorem box17503_11_gram699_run0_eq : (box17503_11_gram698_left.bind (run row17503Orientation.signs 8 0x90414031431091a440314310a983a3414031438170818731)) = box17503_11_gram699_run0 := by decide +kernel

private def box17503_11_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram699_run0.bind (run row17503Orientation.signs 4 0x90414031431091a4))).map Grid.toRows)
private def box17503_11_gram699_run8 : Option (Grid 11) := box17503_11_gram699_run8Rows.map Grid.ofRows
private theorem box17503_11_gram699_run8_eq : (box17503_11_gram699_run0.bind (run row17503Orientation.signs 4 0x90414031431091a4)) = box17503_11_gram699_run8 := by decide +kernel

private theorem box17503_11_gram699_run : box17503_11_gram698_left.bind (run row17503Orientation.signs 12 0x90414031431091a440314310a983a3414031438170818731) = box17503_11_gram699_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90414031431091a440314310a983a3414031438170818731 box17503_11_gram699_run0_eq (box17503_11_gram699_run8_eq)

private def box17503_11_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram699_run8 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram699_left : Option (Grid 11) := box17503_11_gram699_leftRows.map Grid.ofRows
private theorem box17503_11_gram699_left_eq : splitChild? row17503Orientation.signs box17503_11_gram699_run8 0 0 1 10 (174423483979417) false = box17503_11_gram699_left := by decide +kernel

private def box17503_11_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram699_run8 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram699_right : Option (Grid 11) := box17503_11_gram699_rightRows.map Grid.ofRows
private theorem box17503_11_gram699_right_eq : splitChild? row17503Orientation.signs box17503_11_gram699_run8 0 0 1 10 (174423483979417) true = box17503_11_gram699_right := by decide +kernel

private def box17503_11_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram699_left.bind (run row17503Orientation.signs 3 0xa07184314310))).map Grid.toRows)
private def box17503_11_gram700_run0 : Option (Grid 11) := box17503_11_gram700_run0Rows.map Grid.ofRows
private theorem box17503_11_gram700_run0_eq : (box17503_11_gram699_left.bind (run row17503Orientation.signs 3 0xa07184314310)) = box17503_11_gram700_run0 := by decide +kernel

private theorem box17503_11_gram700_run : box17503_11_gram699_left.bind (run row17503Orientation.signs 3 0xa07184314310) = box17503_11_gram700_run0 :=
  box17503_11_gram700_run0_eq

private def box17503_11_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram700_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram700_left : Option (Grid 11) := box17503_11_gram700_leftRows.map Grid.ofRows
private theorem box17503_11_gram700_left_eq : splitChild? row17503Orientation.signs box17503_11_gram700_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram700_left := by decide +kernel

private def box17503_11_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram700_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram700_right : Option (Grid 11) := box17503_11_gram700_rightRows.map Grid.ofRows
private theorem box17503_11_gram700_right_eq : splitChild? row17503Orientation.signs box17503_11_gram700_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram700_right := by decide +kernel

private def box17503_11_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram700_left.bind (run row17503Orientation.signs 6 0x8671619482a5a28591a4a980))).map Grid.toRows)
private def box17503_11_gram701_run0 : Option (Grid 11) := box17503_11_gram701_run0Rows.map Grid.ofRows
private theorem box17503_11_gram701_run0_eq : (box17503_11_gram700_left.bind (run row17503Orientation.signs 6 0x8671619482a5a28591a4a980)) = box17503_11_gram701_run0 := by decide +kernel

private theorem box17503_11_gram701_run : box17503_11_gram700_left.bind (run row17503Orientation.signs 6 0x8671619482a5a28591a4a980) = box17503_11_gram701_run0 :=
  box17503_11_gram701_run0_eq

private def box17503_11_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram701_run0 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram701_left : Option (Grid 11) := box17503_11_gram701_leftRows.map Grid.ofRows
private theorem box17503_11_gram701_left_eq : splitChild? row17503Orientation.signs box17503_11_gram701_run0 0 0 1 8 (29851025819508) false = box17503_11_gram701_left := by decide +kernel

private def box17503_11_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram701_run0 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram701_right : Option (Grid 11) := box17503_11_gram701_rightRows.map Grid.ofRows
private theorem box17503_11_gram701_right_eq : splitChild? row17503Orientation.signs box17503_11_gram701_run0 0 0 1 8 (29851025819508) true = box17503_11_gram701_right := by decide +kernel

private def box17503_11_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram701_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431))).map Grid.toRows)
private def box17503_11_gram702_run0 : Option (Grid 11) := box17503_11_gram702_run0Rows.map Grid.ofRows
private theorem box17503_11_gram702_run0_eq : (box17503_11_gram701_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431)) = box17503_11_gram702_run0 := by decide +kernel

private def box17503_11_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram702_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_11_gram702_run8 : Option (Grid 11) := box17503_11_gram702_run8Rows.map Grid.ofRows
private theorem box17503_11_gram702_run8_eq : (box17503_11_gram702_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_11_gram702_run8 := by decide +kernel

private theorem box17503_11_gram702_run : box17503_11_gram701_left.bind (run row17503Orientation.signs 9 0x8041403184a0431080a14381a08140818431) = box17503_11_gram702_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a0431080a14381a08140818431 box17503_11_gram702_run0_eq (box17503_11_gram702_run8_eq)

def box17503_11_gram702 : Tree 11 := .close 9 0x8041403184a0431080a14381a08140818431
private theorem box17503_11_gram702_checked : box17503_11_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram701_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram702_run (by decide +kernel)

private def box17503_11_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram701_right.bind (run row17503Orientation.signs 8 0x809490a2a940a2859062605292814081927184a082a0218050a860849781a081908140818031))).map Grid.toRows)
private def box17503_11_gram703_run0 : Option (Grid 11) := box17503_11_gram703_run0Rows.map Grid.ofRows
private theorem box17503_11_gram703_run0_eq : (box17503_11_gram701_right.bind (run row17503Orientation.signs 8 0x809490a2a940a2859062605292814081927184a082a0218050a860849781a081908140818031)) = box17503_11_gram703_run0 := by decide +kernel

private def box17503_11_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram703_run0.bind (run row17503Orientation.signs 8 0x809490a2a940a2859062605292814081927184a082a0))).map Grid.toRows)
private def box17503_11_gram703_run8 : Option (Grid 11) := box17503_11_gram703_run8Rows.map Grid.ofRows
private theorem box17503_11_gram703_run8_eq : (box17503_11_gram703_run0.bind (run row17503Orientation.signs 8 0x809490a2a940a2859062605292814081927184a082a0)) = box17503_11_gram703_run8 := by decide +kernel

private def box17503_11_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram703_run8.bind (run row17503Orientation.signs 3 0x809490a2a940))).map Grid.toRows)
private def box17503_11_gram703_run16 : Option (Grid 11) := box17503_11_gram703_run16Rows.map Grid.ofRows
private theorem box17503_11_gram703_run16_eq : (box17503_11_gram703_run8.bind (run row17503Orientation.signs 3 0x809490a2a940)) = box17503_11_gram703_run16 := by decide +kernel

private theorem box17503_11_gram703_run : box17503_11_gram701_right.bind (run row17503Orientation.signs 19 0x809490a2a940a2859062605292814081927184a082a0218050a860849781a081908140818031) = box17503_11_gram703_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2a940a2859062605292814081927184a082a0218050a860849781a081908140818031 box17503_11_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a940a2859062605292814081927184a082a0 box17503_11_gram703_run8_eq (box17503_11_gram703_run16_eq))

def box17503_11_gram703 : Tree 11 := .close 19 0x809490a2a940a2859062605292814081927184a082a0218050a860849781a081908140818031
private theorem box17503_11_gram703_checked : box17503_11_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram701_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram703_run (by decide +kernel)

def box17503_11_gram701 : Tree 11 := .split 6 0x8671619482a5a28591a4a980 1 8 (29851025819508) box17503_11_gram702 box17503_11_gram703
private theorem box17503_11_gram701_checked : box17503_11_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram700_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram701_run box17503_11_gram701_left_eq box17503_11_gram701_right_eq box17503_11_gram702_checked box17503_11_gram703_checked

private def box17503_11_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram700_right.bind (run row17503Orientation.signs 8 0x10838041403184a04310438140818041843184a081a0431040a1a081))).map Grid.toRows)
private def box17503_11_gram704_run0 : Option (Grid 11) := box17503_11_gram704_run0Rows.map Grid.ofRows
private theorem box17503_11_gram704_run0_eq : (box17503_11_gram700_right.bind (run row17503Orientation.signs 8 0x10838041403184a04310438140818041843184a081a0431040a1a081)) = box17503_11_gram704_run0 := by decide +kernel

private def box17503_11_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram704_run0.bind (run row17503Orientation.signs 6 0x10838041403184a043104381))).map Grid.toRows)
private def box17503_11_gram704_run8 : Option (Grid 11) := box17503_11_gram704_run8Rows.map Grid.ofRows
private theorem box17503_11_gram704_run8_eq : (box17503_11_gram704_run0.bind (run row17503Orientation.signs 6 0x10838041403184a043104381)) = box17503_11_gram704_run8 := by decide +kernel

private theorem box17503_11_gram704_run : box17503_11_gram700_right.bind (run row17503Orientation.signs 14 0x10838041403184a04310438140818041843184a081a0431040a1a081) = box17503_11_gram704_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x10838041403184a04310438140818041843184a081a0431040a1a081 box17503_11_gram704_run0_eq (box17503_11_gram704_run8_eq)

def box17503_11_gram704 : Tree 11 := .close 14 0x10838041403184a04310438140818041843184a081a0431040a1a081
private theorem box17503_11_gram704_checked : box17503_11_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram700_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram704_run (by decide +kernel)

def box17503_11_gram700 : Tree 11 := .split 3 0xa07184314310 8 10 (-124518222493662) box17503_11_gram701 box17503_11_gram704
private theorem box17503_11_gram700_checked : box17503_11_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram699_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram700_run box17503_11_gram700_left_eq box17503_11_gram700_right_eq box17503_11_gram701_checked box17503_11_gram704_checked

private def box17503_11_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram699_right.bind (run row17503Orientation.signs 4 0x8431a071a0414310))).map Grid.toRows)
private def box17503_11_gram705_run0 : Option (Grid 11) := box17503_11_gram705_run0Rows.map Grid.ofRows
private theorem box17503_11_gram705_run0_eq : (box17503_11_gram699_right.bind (run row17503Orientation.signs 4 0x8431a071a0414310)) = box17503_11_gram705_run0 := by decide +kernel

private theorem box17503_11_gram705_run : box17503_11_gram699_right.bind (run row17503Orientation.signs 4 0x8431a071a0414310) = box17503_11_gram705_run0 :=
  box17503_11_gram705_run0_eq

private def box17503_11_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram705_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram705_left : Option (Grid 11) := box17503_11_gram705_leftRows.map Grid.ofRows
private theorem box17503_11_gram705_left_eq : splitChild? row17503Orientation.signs box17503_11_gram705_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram705_left := by decide +kernel

private def box17503_11_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram705_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram705_right : Option (Grid 11) := box17503_11_gram705_rightRows.map Grid.ofRows
private theorem box17503_11_gram705_right_eq : splitChild? row17503Orientation.signs box17503_11_gram705_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram705_right := by decide +kernel

private def box17503_11_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram705_left.bind (run row17503Orientation.signs 8 0x908191a4a980908182a5a28591a4a980))).map Grid.toRows)
private def box17503_11_gram706_run0 : Option (Grid 11) := box17503_11_gram706_run0Rows.map Grid.ofRows
private theorem box17503_11_gram706_run0_eq : (box17503_11_gram705_left.bind (run row17503Orientation.signs 8 0x908191a4a980908182a5a28591a4a980)) = box17503_11_gram706_run0 := by decide +kernel

private theorem box17503_11_gram706_run : box17503_11_gram705_left.bind (run row17503Orientation.signs 8 0x908191a4a980908182a5a28591a4a980) = box17503_11_gram706_run0 :=
  box17503_11_gram706_run0_eq

private def box17503_11_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram706_run0 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram706_left : Option (Grid 11) := box17503_11_gram706_leftRows.map Grid.ofRows
private theorem box17503_11_gram706_left_eq : splitChild? row17503Orientation.signs box17503_11_gram706_run0 0 0 1 8 (29851025819508) false = box17503_11_gram706_left := by decide +kernel

private def box17503_11_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram706_run0 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram706_right : Option (Grid 11) := box17503_11_gram706_rightRows.map Grid.ofRows
private theorem box17503_11_gram706_right_eq : splitChild? row17503Orientation.signs box17503_11_gram706_run0 0 0 1 8 (29851025819508) true = box17503_11_gram706_right := by decide +kernel

private def box17503_11_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram706_left.bind (run row17503Orientation.signs 8 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980))).map Grid.toRows)
private def box17503_11_gram707_run0 : Option (Grid 11) := box17503_11_gram707_run0Rows.map Grid.ofRows
private theorem box17503_11_gram707_run0_eq : (box17503_11_gram706_left.bind (run row17503Orientation.signs 8 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980)) = box17503_11_gram707_run0 := by decide +kernel

private def box17503_11_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram707_run0.bind (run row17503Orientation.signs 8 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a46084))).map Grid.toRows)
private def box17503_11_gram707_run8 : Option (Grid 11) := box17503_11_gram707_run8Rows.map Grid.ofRows
private theorem box17503_11_gram707_run8_eq : (box17503_11_gram707_run0.bind (run row17503Orientation.signs 8 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a46084)) = box17503_11_gram707_run8 := by decide +kernel

private def box17503_11_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram707_run8.bind (run row17503Orientation.signs 8 0x431040966094908490626052438192814081927180418431))).map Grid.toRows)
private def box17503_11_gram707_run16 : Option (Grid 11) := box17503_11_gram707_run16Rows.map Grid.ofRows
private theorem box17503_11_gram707_run16_eq : (box17503_11_gram707_run8.bind (run row17503Orientation.signs 8 0x431040966094908490626052438192814081927180418431)) = box17503_11_gram707_run16 := by decide +kernel

private def box17503_11_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram707_run16.bind (run row17503Orientation.signs 4 0x4310409660949084))).map Grid.toRows)
private def box17503_11_gram707_run24 : Option (Grid 11) := box17503_11_gram707_run24Rows.map Grid.ofRows
private theorem box17503_11_gram707_run24_eq : (box17503_11_gram707_run16.bind (run row17503Orientation.signs 4 0x4310409660949084)) = box17503_11_gram707_run24 := by decide +kernel

private theorem box17503_11_gram707_run : box17503_11_gram706_left.bind (run row17503Orientation.signs 28 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980) = box17503_11_gram707_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980 box17503_11_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a46084 box17503_11_gram707_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x431040966094908490626052438192814081927180418431 box17503_11_gram707_run16_eq (box17503_11_gram707_run24_eq)))

def box17503_11_gram707 : Tree 11 := .close 28 0x43104096609490849062605243819281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980
private theorem box17503_11_gram707_checked : box17503_11_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram706_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram707_run (by decide +kernel)

private def box17503_11_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram706_right.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429692716480608497814281867184316120431042106194408184312180431091a440818031a980))).map Grid.toRows)
private def box17503_11_gram708_run0 : Option (Grid 11) := box17503_11_gram708_run0Rows.map Grid.ofRows
private theorem box17503_11_gram708_run0_eq : (box17503_11_gram706_right.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429692716480608497814281867184316120431042106194408184312180431091a440818031a980)) = box17503_11_gram708_run0 := by decide +kernel

private def box17503_11_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram708_run0.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429692716480608497814281867184316120431042106194))).map Grid.toRows)
private def box17503_11_gram708_run8 : Option (Grid 11) := box17503_11_gram708_run8Rows.map Grid.ofRows
private theorem box17503_11_gram708_run8_eq : (box17503_11_gram708_run0.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429692716480608497814281867184316120431042106194)) = box17503_11_gram708_run8 := by decide +kernel

private def box17503_11_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram708_run8.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296927164806084))).map Grid.toRows)
private def box17503_11_gram708_run16 : Option (Grid 11) := box17503_11_gram708_run16Rows.map Grid.ofRows
private theorem box17503_11_gram708_run16_eq : (box17503_11_gram708_run8.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296927164806084)) = box17503_11_gram708_run16 := by decide +kernel

private def box17503_11_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram708_run16.bind (run row17503Orientation.signs 1 0xa240))).map Grid.toRows)
private def box17503_11_gram708_run24 : Option (Grid 11) := box17503_11_gram708_run24Rows.map Grid.ofRows
private theorem box17503_11_gram708_run24_eq : (box17503_11_gram708_run16.bind (run row17503Orientation.signs 1 0xa240)) = box17503_11_gram708_run24 := by decide +kernel

private theorem box17503_11_gram708_run : box17503_11_gram706_right.bind (run row17503Orientation.signs 25 0xa2404296a28582406420429692716480608497814281867184316120431042106194408184312180431091a440818031a980) = box17503_11_gram708_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2404296a28582406420429692716480608497814281867184316120431042106194408184312180431091a440818031a980 box17503_11_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2404296a28582406420429692716480608497814281867184316120431042106194 box17503_11_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2404296a285824064204296927164806084 box17503_11_gram708_run16_eq (box17503_11_gram708_run24_eq)))

def box17503_11_gram708 : Tree 11 := .close 25 0xa2404296a28582406420429692716480608497814281867184316120431042106194408184312180431091a440818031a980
private theorem box17503_11_gram708_checked : box17503_11_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram706_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram708_run (by decide +kernel)

def box17503_11_gram706 : Tree 11 := .split 8 0x908191a4a980908182a5a28591a4a980 1 8 (29851025819508) box17503_11_gram707 box17503_11_gram708
private theorem box17503_11_gram706_checked : box17503_11_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram705_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram706_run box17503_11_gram706_left_eq box17503_11_gram706_right_eq box17503_11_gram707_checked box17503_11_gram708_checked

private def box17503_11_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram705_right.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a285619491844381a0817081804184a082a0a980a081))).map Grid.toRows)
private def box17503_11_gram709_run0 : Option (Grid 11) := box17503_11_gram709_run0Rows.map Grid.ofRows
private theorem box17503_11_gram709_run0_eq : (box17503_11_gram705_right.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a285619491844381a0817081804184a082a0a980a081)) = box17503_11_gram709_run0 := by decide +kernel

private def box17503_11_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram709_run0.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a28561949184))).map Grid.toRows)
private def box17503_11_gram709_run8 : Option (Grid 11) := box17503_11_gram709_run8Rows.map Grid.ofRows
private theorem box17503_11_gram709_run8_eq : (box17503_11_gram709_run0.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a28561949184)) = box17503_11_gram709_run8 := by decide +kernel

private def box17503_11_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram709_run8.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a285918490846084605297818671))).map Grid.toRows)
private def box17503_11_gram709_run16 : Option (Grid 11) := box17503_11_gram709_run16Rows.map Grid.ofRows
private theorem box17503_11_gram709_run16_eq : (box17503_11_gram709_run8.bind (run row17503Orientation.signs 8 0x809490a290629281927121a0a9409076a285918490846084605297818671)) = box17503_11_gram709_run16 := by decide +kernel

private def box17503_11_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram709_run16.bind (run row17503Orientation.signs 7 0x809490a290629281927121a0a940))).map Grid.toRows)
private def box17503_11_gram709_run24 : Option (Grid 11) := box17503_11_gram709_run24Rows.map Grid.ofRows
private theorem box17503_11_gram709_run24_eq : (box17503_11_gram709_run16.bind (run row17503Orientation.signs 7 0x809490a290629281927121a0a940)) = box17503_11_gram709_run24 := by decide +kernel

private theorem box17503_11_gram709_run : box17503_11_gram705_right.bind (run row17503Orientation.signs 31 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a285619491844381a0817081804184a082a0a980a081) = box17503_11_gram709_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a285619491844381a0817081804184a082a0a980a081 box17503_11_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a28561949184 box17503_11_gram709_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a290629281927121a0a9409076a285918490846084605297818671 box17503_11_gram709_run16_eq (box17503_11_gram709_run24_eq)))

def box17503_11_gram709 : Tree 11 := .close 31 0x809490a290629281927121a0a9409076a2859184908460846052978186719041403184a082a050a8a285619491844381a0817081804184a082a0a980a081
private theorem box17503_11_gram709_checked : box17503_11_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram705_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram709_run (by decide +kernel)

def box17503_11_gram705 : Tree 11 := .split 4 0x8431a071a0414310 8 10 (-124518222493662) box17503_11_gram706 box17503_11_gram709
private theorem box17503_11_gram705_checked : box17503_11_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram699_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram705_run box17503_11_gram705_left_eq box17503_11_gram705_right_eq box17503_11_gram706_checked box17503_11_gram709_checked

def box17503_11_gram699 : Tree 11 := .split 12 0x90414031431091a440314310a983a3414031438170818731 1 10 (174423483979417) box17503_11_gram700 box17503_11_gram705
theorem box17503_11_gram699_checked : box17503_11_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram698_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram699_run box17503_11_gram699_left_eq box17503_11_gram699_right_eq box17503_11_gram700_checked box17503_11_gram705_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
