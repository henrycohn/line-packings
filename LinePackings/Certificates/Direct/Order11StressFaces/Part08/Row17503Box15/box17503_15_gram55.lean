module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram54_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_15_gram55_run0 : Option (Grid 11) := box17503_15_gram55_run0Rows.map Grid.ofRows
private theorem box17503_15_gram55_run0_eq : (box17503_15_gram54_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_15_gram55_run0 := by decide +kernel

private theorem box17503_15_gram55_run : box17503_15_gram54_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_15_gram55_run0 :=
  box17503_15_gram55_run0_eq

private def box17503_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram55_run0 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram55_left : Option (Grid 11) := box17503_15_gram55_leftRows.map Grid.ofRows
private theorem box17503_15_gram55_left_eq : splitChild? row17503Orientation.signs box17503_15_gram55_run0 0 0 1 10 (29194608781758) false = box17503_15_gram55_left := by decide +kernel

private def box17503_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram55_run0 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram55_right : Option (Grid 11) := box17503_15_gram55_rightRows.map Grid.ofRows
private theorem box17503_15_gram55_right_eq : splitChild? row17503Orientation.signs box17503_15_gram55_run0 0 0 1 10 (29194608781758) true = box17503_15_gram55_right := by decide +kernel

private def box17503_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram55_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1))).map Grid.toRows)
private def box17503_15_gram56_run0 : Option (Grid 11) := box17503_15_gram56_run0Rows.map Grid.ofRows
private theorem box17503_15_gram56_run0_eq : (box17503_15_gram55_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1)) = box17503_15_gram56_run0 := by decide +kernel

private theorem box17503_15_gram56_run : box17503_15_gram55_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1) = box17503_15_gram56_run0 :=
  box17503_15_gram56_run0_eq

private def box17503_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram56_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram56_left : Option (Grid 11) := box17503_15_gram56_leftRows.map Grid.ofRows
private theorem box17503_15_gram56_left_eq : splitChild? row17503Orientation.signs box17503_15_gram56_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram56_left := by decide +kernel

private def box17503_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram56_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram56_right : Option (Grid 11) := box17503_15_gram56_rightRows.map Grid.ofRows
private theorem box17503_15_gram56_right_eq : splitChild? row17503Orientation.signs box17503_15_gram56_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram56_right := by decide +kernel

private def box17503_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram56_left.bind (run row17503Orientation.signs 3 0x53a8a3414381))).map Grid.toRows)
private def box17503_15_gram57_run0 : Option (Grid 11) := box17503_15_gram57_run0Rows.map Grid.ofRows
private theorem box17503_15_gram57_run0_eq : (box17503_15_gram56_left.bind (run row17503Orientation.signs 3 0x53a8a3414381)) = box17503_15_gram57_run0 := by decide +kernel

private theorem box17503_15_gram57_run : box17503_15_gram56_left.bind (run row17503Orientation.signs 3 0x53a8a3414381) = box17503_15_gram57_run0 :=
  box17503_15_gram57_run0_eq

private def box17503_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram57_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram57_left : Option (Grid 11) := box17503_15_gram57_leftRows.map Grid.ofRows
private theorem box17503_15_gram57_left_eq : splitChild? row17503Orientation.signs box17503_15_gram57_run0 0 0 1 8 (129488755795221) false = box17503_15_gram57_left := by decide +kernel

private def box17503_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram57_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram57_right : Option (Grid 11) := box17503_15_gram57_rightRows.map Grid.ofRows
private theorem box17503_15_gram57_right_eq : splitChild? row17503Orientation.signs box17503_15_gram57_run0 0 0 1 8 (129488755795221) true = box17503_15_gram57_right := by decide +kernel

private def box17503_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram57_left.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4a9845183708387a184a1a38140818031))).map Grid.toRows)
private def box17503_15_gram58_run0 : Option (Grid 11) := box17503_15_gram58_run0Rows.map Grid.ofRows
private theorem box17503_15_gram58_run0_eq : (box17503_15_gram57_left.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4a9845183708387a184a1a38140818031)) = box17503_15_gram58_run0 := by decide +kernel

private def box17503_15_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram58_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4))).map Grid.toRows)
private def box17503_15_gram58_run8 : Option (Grid 11) := box17503_15_gram58_run8Rows.map Grid.ofRows
private theorem box17503_15_gram58_run8_eq : (box17503_15_gram58_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4)) = box17503_15_gram58_run8 := by decide +kernel

private def box17503_15_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram58_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a2))).map Grid.toRows)
private def box17503_15_gram58_run16 : Option (Grid 11) := box17503_15_gram58_run16Rows.map Grid.ofRows
private theorem box17503_15_gram58_run16_eq : (box17503_15_gram58_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a2)) = box17503_15_gram58_run16 := by decide +kernel

private def box17503_15_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram58_run16.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8))).map Grid.toRows)
private def box17503_15_gram58_run24 : Option (Grid 11) := box17503_15_gram58_run24Rows.map Grid.ofRows
private theorem box17503_15_gram58_run24_eq : (box17503_15_gram58_run16.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8)) = box17503_15_gram58_run24 := by decide +kernel

private theorem box17503_15_gram58_run : box17503_15_gram57_left.bind (run row17503Orientation.signs 32 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4a9845183708387a184a1a38140818031) = box17503_15_gram58_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4a9845183708387a184a1a38140818031 box17503_15_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4 box17503_15_gram58_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a2 box17503_15_gram58_run16_eq (box17503_15_gram58_run24_eq)))

def box17503_15_gram58 : Tree 11 := .close 32 0xa0855062605265a160a1a67161a950a8a697518787a5a0856194a073507350a297a175a1a04164a975a851a8518791a4a9845183708387a184a1a38140818031
private theorem box17503_15_gram58_checked : box17503_15_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram58_run (by decide +kernel)

private def box17503_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram57_right.bind (run row17503Orientation.signs 8 0xa04140314381903191a4a984518384a1a0818031))).map Grid.toRows)
private def box17503_15_gram59_run0 : Option (Grid 11) := box17503_15_gram59_run0Rows.map Grid.ofRows
private theorem box17503_15_gram59_run0_eq : (box17503_15_gram57_right.bind (run row17503Orientation.signs 8 0xa04140314381903191a4a984518384a1a0818031)) = box17503_15_gram59_run0 := by decide +kernel

private def box17503_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram59_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_15_gram59_run8 : Option (Grid 11) := box17503_15_gram59_run8Rows.map Grid.ofRows
private theorem box17503_15_gram59_run8_eq : (box17503_15_gram59_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_15_gram59_run8 := by decide +kernel

private theorem box17503_15_gram59_run : box17503_15_gram57_right.bind (run row17503Orientation.signs 10 0xa04140314381903191a4a984518384a1a0818031) = box17503_15_gram59_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381903191a4a984518384a1a0818031 box17503_15_gram59_run0_eq (box17503_15_gram59_run8_eq)

private def box17503_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram59_run8 0 0 1 10 (16915968338578) false).map Grid.toRows)
private def box17503_15_gram59_left : Option (Grid 11) := box17503_15_gram59_leftRows.map Grid.ofRows
private theorem box17503_15_gram59_left_eq : splitChild? row17503Orientation.signs box17503_15_gram59_run8 0 0 1 10 (16915968338578) false = box17503_15_gram59_left := by decide +kernel

private def box17503_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram59_run8 0 0 1 10 (16915968338578) true).map Grid.toRows)
private def box17503_15_gram59_right : Option (Grid 11) := box17503_15_gram59_rightRows.map Grid.ofRows
private theorem box17503_15_gram59_right_eq : splitChild? row17503Orientation.signs box17503_15_gram59_run8 0 0 1 10 (16915968338578) true = box17503_15_gram59_right := by decide +kernel

private def box17503_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram59_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a69791a4a98497a184a1))).map Grid.toRows)
private def box17503_15_gram60_run0 : Option (Grid 11) := box17503_15_gram60_run0Rows.map Grid.ofRows
private theorem box17503_15_gram60_run0_eq : (box17503_15_gram59_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a69791a4a98497a184a1)) = box17503_15_gram60_run0 := by decide +kernel

private def box17503_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram60_run0.bind (run row17503Orientation.signs 3 0x605265a160a1))).map Grid.toRows)
private def box17503_15_gram60_run8 : Option (Grid 11) := box17503_15_gram60_run8Rows.map Grid.ofRows
private theorem box17503_15_gram60_run8_eq : (box17503_15_gram60_run0.bind (run row17503Orientation.signs 3 0x605265a160a1)) = box17503_15_gram60_run8 := by decide +kernel

private theorem box17503_15_gram60_run : box17503_15_gram59_left.bind (run row17503Orientation.signs 11 0x605265a160a1a67161a950a8a69791a4a98497a184a1) = box17503_15_gram60_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x605265a160a1a67161a950a8a69791a4a98497a184a1 box17503_15_gram60_run0_eq (box17503_15_gram60_run8_eq)

def box17503_15_gram60 : Tree 11 := .close 11 0x605265a160a1a67161a950a8a69791a4a98497a184a1
private theorem box17503_15_gram60_checked : box17503_15_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram60_run (by decide +kernel)

private def box17503_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram59_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8a697a984908497a184a190a140a1a081))).map Grid.toRows)
private def box17503_15_gram61_run0 : Option (Grid 11) := box17503_15_gram61_run0Rows.map Grid.ofRows
private theorem box17503_15_gram61_run0_eq : (box17503_15_gram59_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8a697a984908497a184a190a140a1a081)) = box17503_15_gram61_run0 := by decide +kernel

private def box17503_15_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram61_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8))).map Grid.toRows)
private def box17503_15_gram61_run8 : Option (Grid 11) := box17503_15_gram61_run8Rows.map Grid.ofRows
private theorem box17503_15_gram61_run8_eq : (box17503_15_gram61_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8)) = box17503_15_gram61_run8 := by decide +kernel

private def box17503_15_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram61_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a6))).map Grid.toRows)
private def box17503_15_gram61_run16 : Option (Grid 11) := box17503_15_gram61_run16Rows.map Grid.ofRows
private theorem box17503_15_gram61_run16_eq : (box17503_15_gram61_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a671a041403161a9a69797a6)) = box17503_15_gram61_run16 := by decide +kernel

private def box17503_15_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram61_run16.bind (run row17503Orientation.signs 3 0xa08550626052))).map Grid.toRows)
private def box17503_15_gram61_run24 : Option (Grid 11) := box17503_15_gram61_run24Rows.map Grid.ofRows
private theorem box17503_15_gram61_run24_eq : (box17503_15_gram61_run16.bind (run row17503Orientation.signs 3 0xa08550626052)) = box17503_15_gram61_run24 := by decide +kernel

private theorem box17503_15_gram61_run : box17503_15_gram59_right.bind (run row17503Orientation.signs 27 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8a697a984908497a184a190a140a1a081) = box17503_15_gram61_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8a697a984908497a184a190a140a1a081 box17503_15_gram61_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8 box17503_15_gram61_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa0855062605265a160a1a671a041403161a9a69797a6 box17503_15_gram61_run16_eq (box17503_15_gram61_run24_eq)))

def box17503_15_gram61 : Tree 11 := .close 27 0xa0855062605265a160a1a671a041403161a9a69797a691a4619497a14381a98064a951a850a8a697a984908497a184a190a140a1a081
private theorem box17503_15_gram61_checked : box17503_15_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram61_run (by decide +kernel)

def box17503_15_gram59 : Tree 11 := .split 10 0xa04140314381903191a4a984518384a1a0818031 1 10 (16915968338578) box17503_15_gram60 box17503_15_gram61
private theorem box17503_15_gram59_checked : box17503_15_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram59_run box17503_15_gram59_left_eq box17503_15_gram59_right_eq box17503_15_gram60_checked box17503_15_gram61_checked

def box17503_15_gram57 : Tree 11 := .split 3 0x53a8a3414381 1 8 (129488755795221) box17503_15_gram58 box17503_15_gram59
private theorem box17503_15_gram57_checked : box17503_15_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram57_run box17503_15_gram57_left_eq box17503_15_gram57_right_eq box17503_15_gram58_checked box17503_15_gram59_checked

private def box17503_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram56_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1a28582a1a28582a182a5a28582a1a285))).map Grid.toRows)
private def box17503_15_gram62_run0 : Option (Grid 11) := box17503_15_gram62_run0Rows.map Grid.ofRows
private theorem box17503_15_gram62_run0_eq : (box17503_15_gram56_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1a28582a1a28582a182a5a28582a1a285)) = box17503_15_gram62_run0 := by decide +kernel

private def box17503_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram62_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1))).map Grid.toRows)
private def box17503_15_gram62_run8 : Option (Grid 11) := box17503_15_gram62_run8Rows.map Grid.ofRows
private theorem box17503_15_gram62_run8_eq : (box17503_15_gram62_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1)) = box17503_15_gram62_run8 := by decide +kernel

private def box17503_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram62_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a1))).map Grid.toRows)
private def box17503_15_gram62_run16 : Option (Grid 11) := box17503_15_gram62_run16Rows.map Grid.ofRows
private theorem box17503_15_gram62_run16_eq : (box17503_15_gram62_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a1)) = box17503_15_gram62_run16 := by decide +kernel

private def box17503_15_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram62_run16.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a18231))).map Grid.toRows)
private def box17503_15_gram62_run24 : Option (Grid 11) := box17503_15_gram62_run24Rows.map Grid.ofRows
private theorem box17503_15_gram62_run24_eq : (box17503_15_gram62_run16.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a18231)) = box17503_15_gram62_run24 := by decide +kernel

private theorem box17503_15_gram62_run : box17503_15_gram56_right.bind (run row17503Orientation.signs 30 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1a28582a1a28582a182a5a28582a1a285) = box17503_15_gram62_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1a28582a1a28582a182a5a28582a1a285 box17503_15_gram62_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1 box17503_15_gram62_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a1 box17503_15_gram62_run16_eq (box17503_15_gram62_run24_eq)))

def box17503_15_gram62 : Tree 11 := .close 30 0x21a77296a28597a192a18231a9212130321021a99276a28591a282a172a12130321021a99276a28582a172a1a28582a1a28582a182a5a28582a1a285
private theorem box17503_15_gram62_checked : box17503_15_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram62_run (by decide +kernel)

def box17503_15_gram56 : Tree 11 := .split 3 0x97a1a98484a1 8 10 (-176538294099918) box17503_15_gram57 box17503_15_gram62
private theorem box17503_15_gram56_checked : box17503_15_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram56_run box17503_15_gram56_left_eq box17503_15_gram56_right_eq box17503_15_gram57_checked box17503_15_gram62_checked

private def box17503_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram55_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram63_run0 : Option (Grid 11) := box17503_15_gram63_run0Rows.map Grid.ofRows
private theorem box17503_15_gram63_run0_eq : (box17503_15_gram55_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram63_run0 := by decide +kernel

private theorem box17503_15_gram63_run : box17503_15_gram55_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram63_run0 :=
  box17503_15_gram63_run0_eq

private def box17503_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram63_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram63_left : Option (Grid 11) := box17503_15_gram63_leftRows.map Grid.ofRows
private theorem box17503_15_gram63_left_eq : splitChild? row17503Orientation.signs box17503_15_gram63_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram63_left := by decide +kernel

private def box17503_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram63_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram63_right : Option (Grid 11) := box17503_15_gram63_rightRows.map Grid.ofRows
private theorem box17503_15_gram63_right_eq : splitChild? row17503Orientation.signs box17503_15_gram63_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram63_right := by decide +kernel

private theorem box17503_15_gram64_run : box17503_15_gram63_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram63_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram63_left

private def box17503_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram63_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram64_left : Option (Grid 11) := box17503_15_gram64_leftRows.map Grid.ofRows
private theorem box17503_15_gram64_left_eq : splitChild? row17503Orientation.signs box17503_15_gram63_left 0 0 1 8 (129488755795221) false = box17503_15_gram64_left := by decide +kernel

private def box17503_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram63_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram64_right : Option (Grid 11) := box17503_15_gram64_rightRows.map Grid.ofRows
private theorem box17503_15_gram64_right_eq : splitChild? row17503Orientation.signs box17503_15_gram63_left 0 0 1 8 (129488755795221) true = box17503_15_gram64_right := by decide +kernel

private def box17503_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram64_left.bind (run row17503Orientation.signs 5 0x518353a8421040818031))).map Grid.toRows)
private def box17503_15_gram65_run0 : Option (Grid 11) := box17503_15_gram65_run0Rows.map Grid.ofRows
private theorem box17503_15_gram65_run0_eq : (box17503_15_gram64_left.bind (run row17503Orientation.signs 5 0x518353a8421040818031)) = box17503_15_gram65_run0 := by decide +kernel

private theorem box17503_15_gram65_run : box17503_15_gram64_left.bind (run row17503Orientation.signs 5 0x518353a8421040818031) = box17503_15_gram65_run0 :=
  box17503_15_gram65_run0_eq

private def box17503_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram65_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram65_left : Option (Grid 11) := box17503_15_gram65_leftRows.map Grid.ofRows
private theorem box17503_15_gram65_left_eq : splitChild? row17503Orientation.signs box17503_15_gram65_run0 0 0 1 10 (41473249224938) false = box17503_15_gram65_left := by decide +kernel

private def box17503_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram65_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram65_right : Option (Grid 11) := box17503_15_gram65_rightRows.map Grid.ofRows
private theorem box17503_15_gram65_right_eq : splitChild? row17503Orientation.signs box17503_15_gram65_run0 0 0 1 10 (41473249224938) true = box17503_15_gram65_right := by decide +kernel

private def box17503_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram65_left.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a285619497a14081824064a9a984918484a142a1))).map Grid.toRows)
private def box17503_15_gram66_run0 : Option (Grid 11) := box17503_15_gram66_run0Rows.map Grid.ofRows
private theorem box17503_15_gram66_run0_eq : (box17503_15_gram65_left.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a285619497a14081824064a9a984918484a142a1)) = box17503_15_gram66_run0 := by decide +kernel

private def box17503_15_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram66_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a2856194))).map Grid.toRows)
private def box17503_15_gram66_run8 : Option (Grid 11) := box17503_15_gram66_run8Rows.map Grid.ofRows
private theorem box17503_15_gram66_run8_eq : (box17503_15_gram66_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a2856194)) = box17503_15_gram66_run8 := by decide +kernel

private def box17503_15_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram66_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5))).map Grid.toRows)
private def box17503_15_gram66_run16 : Option (Grid 11) := box17503_15_gram66_run16Rows.map Grid.ofRows
private theorem box17503_15_gram66_run16_eq : (box17503_15_gram66_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a992a6927682a5)) = box17503_15_gram66_run16 := by decide +kernel

private theorem box17503_15_gram66_run : box17503_15_gram65_left.bind (run row17503Orientation.signs 24 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a285619497a14081824064a9a984918484a142a1) = box17503_15_gram66_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a285619497a14081824064a9a984918484a142a1 box17503_15_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a2856194 box17503_15_gram66_run8_eq (box17503_15_gram66_run16_eq))

def box17503_15_gram66 : Tree 11 := .close 24 0x218021308210321021a992a6927682a5a28572a1a671824061a9a697a285619497a14081824064a9a984918484a142a1
private theorem box17503_15_gram66_checked : box17503_15_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram66_run (by decide +kernel)

private def box17503_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram65_right.bind (run row17503Orientation.signs 7 0x619464a975a8a984918487a184a1))).map Grid.toRows)
private def box17503_15_gram67_run0 : Option (Grid 11) := box17503_15_gram67_run0Rows.map Grid.ofRows
private theorem box17503_15_gram67_run0_eq : (box17503_15_gram65_right.bind (run row17503Orientation.signs 7 0x619464a975a8a984918487a184a1)) = box17503_15_gram67_run0 := by decide +kernel

private theorem box17503_15_gram67_run : box17503_15_gram65_right.bind (run row17503Orientation.signs 7 0x619464a975a8a984918487a184a1) = box17503_15_gram67_run0 :=
  box17503_15_gram67_run0_eq

private def box17503_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram67_run0 0 0 8 10 (-188816934543098) false).map Grid.toRows)
private def box17503_15_gram67_left : Option (Grid 11) := box17503_15_gram67_leftRows.map Grid.ofRows
private theorem box17503_15_gram67_left_eq : splitChild? row17503Orientation.signs box17503_15_gram67_run0 0 0 8 10 (-188816934543098) false = box17503_15_gram67_left := by decide +kernel

private def box17503_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram67_run0 0 0 8 10 (-188816934543098) true).map Grid.toRows)
private def box17503_15_gram67_right : Option (Grid 11) := box17503_15_gram67_rightRows.map Grid.ofRows
private theorem box17503_15_gram67_right_eq : splitChild? row17503Orientation.signs box17503_15_gram67_run0 0 0 8 10 (-188816934543098) true = box17503_15_gram67_right := by decide +kernel

private def box17503_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram67_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a190a160a1a67161a951a850a8a697518791a4a98497a187a184a1a081))).map Grid.toRows)
private def box17503_15_gram68_run0 : Option (Grid 11) := box17503_15_gram68_run0Rows.map Grid.ofRows
private theorem box17503_15_gram68_run0_eq : (box17503_15_gram67_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a190a160a1a67161a951a850a8a697518791a4a98497a187a184a1a081)) = box17503_15_gram68_run0 := by decide +kernel

private def box17503_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram68_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a190a160a1a67161a951a850a8))).map Grid.toRows)
private def box17503_15_gram68_run8 : Option (Grid 11) := box17503_15_gram68_run8Rows.map Grid.ofRows
private theorem box17503_15_gram68_run8_eq : (box17503_15_gram68_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a190a160a1a67161a951a850a8)) = box17503_15_gram68_run8 := by decide +kernel

private def box17503_15_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram68_run8.bind (run row17503Orientation.signs 3 0xa096a0855062))).map Grid.toRows)
private def box17503_15_gram68_run16 : Option (Grid 11) := box17503_15_gram68_run16Rows.map Grid.ofRows
private theorem box17503_15_gram68_run16_eq : (box17503_15_gram68_run8.bind (run row17503Orientation.signs 3 0xa096a0855062)) = box17503_15_gram68_run16 := by decide +kernel

private theorem box17503_15_gram68_run : box17503_15_gram67_left.bind (run row17503Orientation.signs 19 0xa096a0855062605265a190a160a1a67161a951a850a8a697518791a4a98497a187a184a1a081) = box17503_15_gram68_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa096a0855062605265a190a160a1a67161a951a850a8a697518791a4a98497a187a184a1a081 box17503_15_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa096a0855062605265a190a160a1a67161a951a850a8 box17503_15_gram68_run8_eq (box17503_15_gram68_run16_eq))

def box17503_15_gram68 : Tree 11 := .close 19 0xa096a0855062605265a190a160a1a67161a951a850a8a697518791a4a98497a187a184a1a081
private theorem box17503_15_gram68_checked : box17503_15_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram68_run (by decide +kernel)

private def box17503_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram67_right.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a05275a1a25151a850a85187718387a1a081))).map Grid.toRows)
private def box17503_15_gram69_run0 : Option (Grid 11) := box17503_15_gram69_run0Rows.map Grid.ofRows
private theorem box17503_15_gram69_run0_eq : (box17503_15_gram67_right.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a05275a1a25151a850a85187718387a1a081)) = box17503_15_gram69_run0 := by decide +kernel

private def box17503_15_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram69_run0.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a052))).map Grid.toRows)
private def box17503_15_gram69_run8 : Option (Grid 11) := box17503_15_gram69_run8Rows.map Grid.ofRows
private theorem box17503_15_gram69_run8_eq : (box17503_15_gram69_run0.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a052)) = box17503_15_gram69_run8 := by decide +kernel

private def box17503_15_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram69_run8.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a1))).map Grid.toRows)
private def box17503_15_gram69_run16 : Option (Grid 11) := box17503_15_gram69_run16Rows.map Grid.ofRows
private theorem box17503_15_gram69_run16_eq : (box17503_15_gram69_run8.bind (run row17503Orientation.signs 8 0x9276728592a182a121802130321021a9927682a5a28597a1)) = box17503_15_gram69_run16 := by decide +kernel

private def box17503_15_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram69_run16.bind (run row17503Orientation.signs 4 0x9276728592a182a1))).map Grid.toRows)
private def box17503_15_gram69_run24 : Option (Grid 11) := box17503_15_gram69_run24Rows.map Grid.ofRows
private theorem box17503_15_gram69_run24_eq : (box17503_15_gram69_run16.bind (run row17503Orientation.signs 4 0x9276728592a182a1)) = box17503_15_gram69_run24 := by decide +kernel

private theorem box17503_15_gram69_run : box17503_15_gram67_right.bind (run row17503Orientation.signs 28 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a05275a1a25151a850a85187718387a1a081) = box17503_15_gram69_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a05275a1a25151a850a85187718387a1a081 box17503_15_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a052 box17503_15_gram69_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728592a182a121802130321021a9927682a5a28597a1 box17503_15_gram69_run16_eq (box17503_15_gram69_run24_eq)))

def box17503_15_gram69 : Tree 11 := .close 28 0x9276728592a182a121802130321021a9927682a5a28597a182a1a2517251215050a887a550a2a05275a1a25151a850a85187718387a1a081
private theorem box17503_15_gram69_checked : box17503_15_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram69_run (by decide +kernel)

def box17503_15_gram67 : Tree 11 := .split 7 0x619464a975a8a984918487a184a1 8 10 (-188816934543098) box17503_15_gram68 box17503_15_gram69
private theorem box17503_15_gram67_checked : box17503_15_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram67_run box17503_15_gram67_left_eq box17503_15_gram67_right_eq box17503_15_gram68_checked box17503_15_gram69_checked

def box17503_15_gram65 : Tree 11 := .split 5 0x518353a8421040818031 1 10 (41473249224938) box17503_15_gram66 box17503_15_gram67
private theorem box17503_15_gram65_checked : box17503_15_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram65_run box17503_15_gram65_left_eq box17503_15_gram65_right_eq box17503_15_gram66_checked box17503_15_gram67_checked

private def box17503_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram64_right.bind (run row17503Orientation.signs 8 0x64a9a980518390a1a98053a890a1a3414381a0419031a9809384918484a193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram70_run0 : Option (Grid 11) := box17503_15_gram70_run0Rows.map Grid.ofRows
private theorem box17503_15_gram70_run0_eq : (box17503_15_gram64_right.bind (run row17503Orientation.signs 8 0x64a9a980518390a1a98053a890a1a3414381a0419031a9809384918484a193814381a08140818031)) = box17503_15_gram70_run0 := by decide +kernel

private def box17503_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram70_run0.bind (run row17503Orientation.signs 8 0x64a9a980518390a1a98053a890a1a3414381a0419031a980))).map Grid.toRows)
private def box17503_15_gram70_run8 : Option (Grid 11) := box17503_15_gram70_run8Rows.map Grid.ofRows
private theorem box17503_15_gram70_run8_eq : (box17503_15_gram70_run0.bind (run row17503Orientation.signs 8 0x64a9a980518390a1a98053a890a1a3414381a0419031a980)) = box17503_15_gram70_run8 := by decide +kernel

private def box17503_15_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram70_run8.bind (run row17503Orientation.signs 4 0x64a9a980518390a1))).map Grid.toRows)
private def box17503_15_gram70_run16 : Option (Grid 11) := box17503_15_gram70_run16Rows.map Grid.ofRows
private theorem box17503_15_gram70_run16_eq : (box17503_15_gram70_run8.bind (run row17503Orientation.signs 4 0x64a9a980518390a1)) = box17503_15_gram70_run16 := by decide +kernel

private theorem box17503_15_gram70_run : box17503_15_gram64_right.bind (run row17503Orientation.signs 20 0x64a9a980518390a1a98053a890a1a3414381a0419031a9809384918484a193814381a08140818031) = box17503_15_gram70_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x64a9a980518390a1a98053a890a1a3414381a0419031a9809384918484a193814381a08140818031 box17503_15_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x64a9a980518390a1a98053a890a1a3414381a0419031a980 box17503_15_gram70_run8_eq (box17503_15_gram70_run16_eq))

private def box17503_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram70_run16 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram70_left : Option (Grid 11) := box17503_15_gram70_leftRows.map Grid.ofRows
private theorem box17503_15_gram70_left_eq : splitChild? row17503Orientation.signs box17503_15_gram70_run16 0 0 1 10 (41473249224938) false = box17503_15_gram70_left := by decide +kernel

private def box17503_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram70_run16 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram70_right : Option (Grid 11) := box17503_15_gram70_rightRows.map Grid.ofRows
private theorem box17503_15_gram70_right_eq : splitChild? row17503Orientation.signs box17503_15_gram70_run16 0 0 1 10 (41473249224938) true = box17503_15_gram70_right := by decide +kernel

private def box17503_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram70_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671a041403161a9a671a98061a950a8a69761949184908497a184a140a1a041))).map Grid.toRows)
private def box17503_15_gram71_run0 : Option (Grid 11) := box17503_15_gram71_run0Rows.map Grid.ofRows
private theorem box17503_15_gram71_run0_eq : (box17503_15_gram70_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671a041403161a9a671a98061a950a8a69761949184908497a184a140a1a041)) = box17503_15_gram71_run0 := by decide +kernel

private def box17503_15_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram71_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671a041403161a9a671a98061a950a8))).map Grid.toRows)
private def box17503_15_gram71_run8 : Option (Grid 11) := box17503_15_gram71_run8Rows.map Grid.ofRows
private theorem box17503_15_gram71_run8_eq : (box17503_15_gram71_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671a041403161a9a671a98061a950a8)) = box17503_15_gram71_run8 := by decide +kernel

private def box17503_15_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram71_run8.bind (run row17503Orientation.signs 3 0x605265a160a1))).map Grid.toRows)
private def box17503_15_gram71_run16 : Option (Grid 11) := box17503_15_gram71_run16Rows.map Grid.ofRows
private theorem box17503_15_gram71_run16_eq : (box17503_15_gram71_run8.bind (run row17503Orientation.signs 3 0x605265a160a1)) = box17503_15_gram71_run16 := by decide +kernel

private theorem box17503_15_gram71_run : box17503_15_gram70_left.bind (run row17503Orientation.signs 19 0x605265a160a1a671a041403161a9a671a98061a950a8a69761949184908497a184a140a1a041) = box17503_15_gram71_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x605265a160a1a671a041403161a9a671a98061a950a8a69761949184908497a184a140a1a041 box17503_15_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x605265a160a1a671a041403161a9a671a98061a950a8 box17503_15_gram71_run8_eq (box17503_15_gram71_run16_eq))

def box17503_15_gram71 : Tree 11 := .close 19 0x605265a160a1a671a041403161a9a671a98061a950a8a69761949184908497a184a140a1a041
private theorem box17503_15_gram71_checked : box17503_15_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram71_run (by decide +kernel)

private def box17503_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram70_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a950a8a671a041403161a9a69791a4619497a1a98090a1a081))).map Grid.toRows)
private def box17503_15_gram72_run0 : Option (Grid 11) := box17503_15_gram72_run0Rows.map Grid.ofRows
private theorem box17503_15_gram72_run0_eq : (box17503_15_gram70_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a950a8a671a041403161a9a69791a4619497a1a98090a1a081)) = box17503_15_gram72_run0 := by decide +kernel

private def box17503_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram72_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a950a8a671a0414031))).map Grid.toRows)
private def box17503_15_gram72_run8 : Option (Grid 11) := box17503_15_gram72_run8Rows.map Grid.ofRows
private theorem box17503_15_gram72_run8_eq : (box17503_15_gram72_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a950a8a671a0414031)) = box17503_15_gram72_run8 := by decide +kernel

private def box17503_15_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram72_run8.bind (run row17503Orientation.signs 2 0xa0855062))).map Grid.toRows)
private def box17503_15_gram72_run16 : Option (Grid 11) := box17503_15_gram72_run16Rows.map Grid.ofRows
private theorem box17503_15_gram72_run16_eq : (box17503_15_gram72_run8.bind (run row17503Orientation.signs 2 0xa0855062)) = box17503_15_gram72_run16 := by decide +kernel

private theorem box17503_15_gram72_run : box17503_15_gram70_right.bind (run row17503Orientation.signs 18 0xa085506265a160a1a67161a950a8a671a041403161a9a69791a4619497a1a98090a1a081) = box17503_15_gram72_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa085506265a160a1a67161a950a8a671a041403161a9a69791a4619497a1a98090a1a081 box17503_15_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa085506265a160a1a67161a950a8a671a0414031 box17503_15_gram72_run8_eq (box17503_15_gram72_run16_eq))

def box17503_15_gram72 : Tree 11 := .close 18 0xa085506265a160a1a67161a950a8a671a041403161a9a69791a4619497a1a98090a1a081
private theorem box17503_15_gram72_checked : box17503_15_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram72_run (by decide +kernel)

def box17503_15_gram70 : Tree 11 := .split 20 0x64a9a980518390a1a98053a890a1a3414381a0419031a9809384918484a193814381a08140818031 1 10 (41473249224938) box17503_15_gram71 box17503_15_gram72
private theorem box17503_15_gram70_checked : box17503_15_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram70_run box17503_15_gram70_left_eq box17503_15_gram70_right_eq box17503_15_gram71_checked box17503_15_gram72_checked

def box17503_15_gram64 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram65 box17503_15_gram70
private theorem box17503_15_gram64_checked : box17503_15_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram64_run box17503_15_gram64_left_eq box17503_15_gram64_right_eq box17503_15_gram65_checked box17503_15_gram70_checked

private def box17503_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram63_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_15_gram73_run0 : Option (Grid 11) := box17503_15_gram73_run0Rows.map Grid.ofRows
private theorem box17503_15_gram73_run0_eq : (box17503_15_gram63_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_15_gram73_run0 := by decide +kernel

private theorem box17503_15_gram73_run : box17503_15_gram63_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_15_gram73_run0 :=
  box17503_15_gram73_run0_eq

private def box17503_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram73_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram73_left : Option (Grid 11) := box17503_15_gram73_leftRows.map Grid.ofRows
private theorem box17503_15_gram73_left_eq : splitChild? row17503Orientation.signs box17503_15_gram73_run0 0 0 1 8 (129488755795221) false = box17503_15_gram73_left := by decide +kernel

private def box17503_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram73_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram73_right : Option (Grid 11) := box17503_15_gram73_rightRows.map Grid.ofRows
private theorem box17503_15_gram73_right_eq : splitChild? row17503Orientation.signs box17503_15_gram73_run0 0 0 1 8 (129488755795221) true = box17503_15_gram73_right := by decide +kernel

private def box17503_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram73_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a3879184908471835183708387a184a1a081408187318031))).map Grid.toRows)
private def box17503_15_gram74_run0 : Option (Grid 11) := box17503_15_gram74_run0Rows.map Grid.ofRows
private theorem box17503_15_gram74_run0_eq : (box17503_15_gram73_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a3879184908471835183708387a184a1a081408187318031)) = box17503_15_gram74_run0 := by decide +kernel

private def box17503_15_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram74_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a387918490847183))).map Grid.toRows)
private def box17503_15_gram74_run8 : Option (Grid 11) := box17503_15_gram74_run8Rows.map Grid.ofRows
private theorem box17503_15_gram74_run8_eq : (box17503_15_gram74_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a387918490847183)) = box17503_15_gram74_run8 := by decide +kernel

private def box17503_15_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram74_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187))).map Grid.toRows)
private def box17503_15_gram74_run16 : Option (Grid 11) := box17503_15_gram74_run16Rows.map Grid.ofRows
private theorem box17503_15_gram74_run16_eq : (box17503_15_gram74_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187)) = box17503_15_gram74_run16 := by decide +kernel

private def box17503_15_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram74_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a980))).map Grid.toRows)
private def box17503_15_gram74_run24 : Option (Grid 11) := box17503_15_gram74_run24Rows.map Grid.ofRows
private theorem box17503_15_gram74_run24_eq : (box17503_15_gram74_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a285728597a175a182a0a980)) = box17503_15_gram74_run24 := by decide +kernel

private def box17503_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram74_run24.bind (run row17503Orientation.signs 6 0x8021218021308210321021a9))).map Grid.toRows)
private def box17503_15_gram74_run32 : Option (Grid 11) := box17503_15_gram74_run32Rows.map Grid.ofRows
private theorem box17503_15_gram74_run32_eq : (box17503_15_gram74_run24.bind (run row17503Orientation.signs 6 0x8021218021308210321021a9)) = box17503_15_gram74_run32 := by decide +kernel

private theorem box17503_15_gram74_run : box17503_15_gram73_left.bind (run row17503Orientation.signs 38 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a3879184908471835183708387a184a1a081408187318031) = box17503_15_gram74_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a3879184908471835183708387a184a1a081408187318031 box17503_15_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a387918490847183 box17503_15_gram74_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187 box17503_15_gram74_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8021218021308210321021a9927682a5a285728597a175a182a0a980 box17503_15_gram74_run24_eq (box17503_15_gram74_run32_eq))))

def box17503_15_gram74 : Tree 11 := .close 38 0x8021218021308210321021a9927682a5a285728597a175a182a0a9805187a285a07375a182a1a371a2515187a3819041873175a8a3879184908471835183708387a184a1a081408187318031
private theorem box17503_15_gram74_checked : box17503_15_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram74_run (by decide +kernel)

private def box17503_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram73_right.bind (run row17503Orientation.signs 8 0x518353a890839381a310918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram75_run0 : Option (Grid 11) := box17503_15_gram75_run0Rows.map Grid.ofRows
private theorem box17503_15_gram75_run0_eq : (box17503_15_gram73_right.bind (run row17503Orientation.signs 8 0x518353a890839381a310918484a1a0818031)) = box17503_15_gram75_run0 := by decide +kernel

private def box17503_15_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram75_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_15_gram75_run8 : Option (Grid 11) := box17503_15_gram75_run8Rows.map Grid.ofRows
private theorem box17503_15_gram75_run8_eq : (box17503_15_gram75_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_15_gram75_run8 := by decide +kernel

private theorem box17503_15_gram75_run : box17503_15_gram73_right.bind (run row17503Orientation.signs 9 0x518353a890839381a310918484a1a0818031) = box17503_15_gram75_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x518353a890839381a310918484a1a0818031 box17503_15_gram75_run0_eq (box17503_15_gram75_run8_eq)

private def box17503_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram75_run8 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram75_left : Option (Grid 11) := box17503_15_gram75_leftRows.map Grid.ofRows
private theorem box17503_15_gram75_left_eq : splitChild? row17503Orientation.signs box17503_15_gram75_run8 0 0 1 10 (41473249224938) false = box17503_15_gram75_left := by decide +kernel

private def box17503_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram75_run8 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram75_right : Option (Grid 11) := box17503_15_gram75_rightRows.map Grid.ofRows
private theorem box17503_15_gram75_right_eq : splitChild? row17503Orientation.signs box17503_15_gram75_run8 0 0 1 10 (41473249224938) true = box17503_15_gram75_right := by decide +kernel

private def box17503_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram75_left.bind (run row17503Orientation.signs 8 0xa251518775a1518787a1908487a375a184a1a381))).map Grid.toRows)
private def box17503_15_gram76_run0 : Option (Grid 11) := box17503_15_gram76_run0Rows.map Grid.ofRows
private theorem box17503_15_gram76_run0_eq : (box17503_15_gram75_left.bind (run row17503Orientation.signs 8 0xa251518775a1518787a1908487a375a184a1a381)) = box17503_15_gram76_run0 := by decide +kernel

private def box17503_15_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram76_run0.bind (run row17503Orientation.signs 2 0xa2515187))).map Grid.toRows)
private def box17503_15_gram76_run8 : Option (Grid 11) := box17503_15_gram76_run8Rows.map Grid.ofRows
private theorem box17503_15_gram76_run8_eq : (box17503_15_gram76_run0.bind (run row17503Orientation.signs 2 0xa2515187)) = box17503_15_gram76_run8 := by decide +kernel

private theorem box17503_15_gram76_run : box17503_15_gram75_left.bind (run row17503Orientation.signs 10 0xa251518775a1518787a1908487a375a184a1a381) = box17503_15_gram76_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa251518775a1518787a1908487a375a184a1a381 box17503_15_gram76_run0_eq (box17503_15_gram76_run8_eq)

private def box17503_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram76_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram76_left : Option (Grid 11) := box17503_15_gram76_leftRows.map Grid.ofRows
private theorem box17503_15_gram76_left_eq : splitChild? row17503Orientation.signs box17503_15_gram76_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram76_left := by decide +kernel

private def box17503_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram76_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram76_right : Option (Grid 11) := box17503_15_gram76_rightRows.map Grid.ofRows
private theorem box17503_15_gram76_right_eq : splitChild? row17503Orientation.signs box17503_15_gram76_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram76_right := by decide +kernel

private def box17503_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram76_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a582a59184908484a190a140a1a081a980))).map Grid.toRows)
private def box17503_15_gram77_run0 : Option (Grid 11) := box17503_15_gram77_run0Rows.map Grid.ofRows
private theorem box17503_15_gram77_run0_eq : (box17503_15_gram76_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a582a59184908484a190a140a1a081a980)) = box17503_15_gram77_run0 := by decide +kernel

private def box17503_15_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram77_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a5))).map Grid.toRows)
private def box17503_15_gram77_run8 : Option (Grid 11) := box17503_15_gram77_run8Rows.map Grid.ofRows
private theorem box17503_15_gram77_run8_eq : (box17503_15_gram77_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a5)) = box17503_15_gram77_run8 := by decide +kernel

private def box17503_15_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram77_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a1))).map Grid.toRows)
private def box17503_15_gram77_run16 : Option (Grid 11) := box17503_15_gram77_run16Rows.map Grid.ofRows
private theorem box17503_15_gram77_run16_eq : (box17503_15_gram77_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a1)) = box17503_15_gram77_run16 := by decide +kernel

private def box17503_15_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram77_run16.bind (run row17503Orientation.signs 1 0x2180))).map Grid.toRows)
private def box17503_15_gram77_run24 : Option (Grid 11) := box17503_15_gram77_run24Rows.map Grid.ofRows
private theorem box17503_15_gram77_run24_eq : (box17503_15_gram77_run16.bind (run row17503Orientation.signs 1 0x2180)) = box17503_15_gram77_run24 := by decide +kernel

private theorem box17503_15_gram77_run : box17503_15_gram76_left.bind (run row17503Orientation.signs 25 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a582a59184908484a190a140a1a081a980) = box17503_15_gram77_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a582a59184908484a190a140a1a081a980 box17503_15_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a5 box17503_15_gram77_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x218021308210321021a9927682a5a28597a1 box17503_15_gram77_run16_eq (box17503_15_gram77_run24_eq)))

def box17503_15_gram77 : Tree 11 := .close 25 0x218021308210321021a9927682a5a28597a182a172a1a25121a0a98051a8518787a582a59184908484a190a140a1a081a980
private theorem box17503_15_gram77_checked : box17503_15_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram77_run (by decide +kernel)

private def box17503_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram76_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980a28582a1a081))).map Grid.toRows)
private def box17503_15_gram78_run0 : Option (Grid 11) := box17503_15_gram78_run0Rows.map Grid.ofRows
private theorem box17503_15_gram78_run0_eq : (box17503_15_gram76_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980a28582a1a081)) = box17503_15_gram78_run0 := by decide +kernel

private def box17503_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram78_run0.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5))).map Grid.toRows)
private def box17503_15_gram78_run8 : Option (Grid 11) := box17503_15_gram78_run8Rows.map Grid.ofRows
private theorem box17503_15_gram78_run8_eq : (box17503_15_gram78_run0.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5)) = box17503_15_gram78_run8 := by decide +kernel

private theorem box17503_15_gram78_run : box17503_15_gram76_right.bind (run row17503Orientation.signs 14 0x312021a932a8927682a572a5a28597a175a182a0a980a28582a1a081) = box17503_15_gram78_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a572a5a28597a175a182a0a980a28582a1a081 box17503_15_gram78_run0_eq (box17503_15_gram78_run8_eq)

def box17503_15_gram78 : Tree 11 := .close 14 0x312021a932a8927682a572a5a28597a175a182a0a980a28582a1a081
private theorem box17503_15_gram78_checked : box17503_15_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram78_run (by decide +kernel)

def box17503_15_gram76 : Tree 11 := .split 10 0xa251518775a1518787a1908487a375a184a1a381 8 10 (-164259653656738) box17503_15_gram77 box17503_15_gram78
private theorem box17503_15_gram76_checked : box17503_15_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram76_run box17503_15_gram76_left_eq box17503_15_gram76_right_eq box17503_15_gram77_checked box17503_15_gram78_checked

private def box17503_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram75_right.bind (run row17503Orientation.signs 5 0xa9809184908484a1a081))).map Grid.toRows)
private def box17503_15_gram79_run0 : Option (Grid 11) := box17503_15_gram79_run0Rows.map Grid.ofRows
private theorem box17503_15_gram79_run0_eq : (box17503_15_gram75_right.bind (run row17503Orientation.signs 5 0xa9809184908484a1a081)) = box17503_15_gram79_run0 := by decide +kernel

private theorem box17503_15_gram79_run : box17503_15_gram75_right.bind (run row17503Orientation.signs 5 0xa9809184908484a1a081) = box17503_15_gram79_run0 :=
  box17503_15_gram79_run0_eq

private def box17503_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram79_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram79_left : Option (Grid 11) := box17503_15_gram79_leftRows.map Grid.ofRows
private theorem box17503_15_gram79_left_eq : splitChild? row17503Orientation.signs box17503_15_gram79_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram79_left := by decide +kernel

private def box17503_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram79_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram79_right : Option (Grid 11) := box17503_15_gram79_rightRows.map Grid.ofRows
private theorem box17503_15_gram79_right_eq : splitChild? row17503Orientation.signs box17503_15_gram79_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram79_right := by decide +kernel

private def box17503_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram79_left.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251a98095a851a850a8918497a184a1a081))).map Grid.toRows)
private def box17503_15_gram80_run0 : Option (Grid 11) := box17503_15_gram80_run0Rows.map Grid.ofRows
private theorem box17503_15_gram80_run0_eq : (box17503_15_gram79_left.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251a98095a851a850a8918497a184a1a081)) = box17503_15_gram80_run0 := by decide +kernel

private def box17503_15_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram80_run0.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251))).map Grid.toRows)
private def box17503_15_gram80_run8 : Option (Grid 11) := box17503_15_gram80_run8Rows.map Grid.ofRows
private theorem box17503_15_gram80_run8_eq : (box17503_15_gram80_run0.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251)) = box17503_15_gram80_run8 := by decide +kernel

private def box17503_15_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram80_run8.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a1))).map Grid.toRows)
private def box17503_15_gram80_run16 : Option (Grid 11) := box17503_15_gram80_run16Rows.map Grid.ofRows
private theorem box17503_15_gram80_run16_eq : (box17503_15_gram80_run8.bind (run row17503Orientation.signs 8 0x92a1a251a9802180823021305120321021a9927682a5905297a192a1)) = box17503_15_gram80_run16 := by decide +kernel

private def box17503_15_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram80_run16.bind (run row17503Orientation.signs 6 0x92a1a251a980218082302130))).map Grid.toRows)
private def box17503_15_gram80_run24 : Option (Grid 11) := box17503_15_gram80_run24Rows.map Grid.ofRows
private theorem box17503_15_gram80_run24_eq : (box17503_15_gram80_run16.bind (run row17503Orientation.signs 6 0x92a1a251a980218082302130)) = box17503_15_gram80_run24 := by decide +kernel

private theorem box17503_15_gram80_run : box17503_15_gram79_left.bind (run row17503Orientation.signs 30 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251a98095a851a850a8918497a184a1a081) = box17503_15_gram80_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251a98095a851a850a8918497a184a1a081 box17503_15_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251 box17503_15_gram80_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x92a1a251a9802180823021305120321021a9927682a5905297a192a1 box17503_15_gram80_run16_eq (box17503_15_gram80_run24_eq)))

def box17503_15_gram80 : Tree 11 := .close 30 0x92a1a251a9802180823021305120321021a9927682a5905297a192a172a1a25121a0a980927672a190a1a251a98095a851a850a8918497a184a1a081
private theorem box17503_15_gram80_checked : box17503_15_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram80_run (by decide +kernel)

private def box17503_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram79_right.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a932a8927682a572a5a28597a182a021a0a98075a1a25151a890a1a381a081))).map Grid.toRows)
private def box17503_15_gram81_run0 : Option (Grid 11) := box17503_15_gram81_run0Rows.map Grid.ofRows
private theorem box17503_15_gram81_run0_eq : (box17503_15_gram79_right.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a932a8927682a572a5a28597a182a021a0a98075a1a25151a890a1a381a081)) = box17503_15_gram81_run0 := by decide +kernel

private def box17503_15_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram81_run0.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a932a8927682a572a5a28597a182a0))).map Grid.toRows)
private def box17503_15_gram81_run8 : Option (Grid 11) := box17503_15_gram81_run8Rows.map Grid.ofRows
private theorem box17503_15_gram81_run8_eq : (box17503_15_gram81_run0.bind (run row17503Orientation.signs 8 0x81323281218021308210321021a932a8927682a572a5a28597a182a0)) = box17503_15_gram81_run8 := by decide +kernel

private def box17503_15_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram81_run8.bind (run row17503Orientation.signs 6 0x813232812180213082103210))).map Grid.toRows)
private def box17503_15_gram81_run16 : Option (Grid 11) := box17503_15_gram81_run16Rows.map Grid.ofRows
private theorem box17503_15_gram81_run16_eq : (box17503_15_gram81_run8.bind (run row17503Orientation.signs 6 0x813232812180213082103210)) = box17503_15_gram81_run16 := by decide +kernel

private theorem box17503_15_gram81_run : box17503_15_gram79_right.bind (run row17503Orientation.signs 22 0x81323281218021308210321021a932a8927682a572a5a28597a182a021a0a98075a1a25151a890a1a381a081) = box17503_15_gram81_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x81323281218021308210321021a932a8927682a572a5a28597a182a021a0a98075a1a25151a890a1a381a081 box17503_15_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x81323281218021308210321021a932a8927682a572a5a28597a182a0 box17503_15_gram81_run8_eq (box17503_15_gram81_run16_eq))

def box17503_15_gram81 : Tree 11 := .close 22 0x81323281218021308210321021a932a8927682a572a5a28597a182a021a0a98075a1a25151a890a1a381a081
private theorem box17503_15_gram81_checked : box17503_15_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram81_run (by decide +kernel)

def box17503_15_gram79 : Tree 11 := .split 5 0xa9809184908484a1a081 8 10 (-164259653656738) box17503_15_gram80 box17503_15_gram81
private theorem box17503_15_gram79_checked : box17503_15_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram79_run box17503_15_gram79_left_eq box17503_15_gram79_right_eq box17503_15_gram80_checked box17503_15_gram81_checked

def box17503_15_gram75 : Tree 11 := .split 9 0x518353a890839381a310918484a1a0818031 1 10 (41473249224938) box17503_15_gram76 box17503_15_gram79
private theorem box17503_15_gram75_checked : box17503_15_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram75_run box17503_15_gram75_left_eq box17503_15_gram75_right_eq box17503_15_gram76_checked box17503_15_gram79_checked

def box17503_15_gram73 : Tree 11 := .split 1 0x75a8 1 8 (129488755795221) box17503_15_gram74 box17503_15_gram75
private theorem box17503_15_gram73_checked : box17503_15_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram73_run box17503_15_gram73_left_eq box17503_15_gram73_right_eq box17503_15_gram74_checked box17503_15_gram75_checked

def box17503_15_gram63 : Tree 11 := .split 1 0xa041 8 10 (-176538294099918) box17503_15_gram64 box17503_15_gram73
private theorem box17503_15_gram63_checked : box17503_15_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram63_run box17503_15_gram63_left_eq box17503_15_gram63_right_eq box17503_15_gram64_checked box17503_15_gram73_checked

def box17503_15_gram55 : Tree 11 := .split 1 0x4081 1 10 (29194608781758) box17503_15_gram56 box17503_15_gram63
theorem box17503_15_gram55_checked : box17503_15_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram55_run box17503_15_gram55_left_eq box17503_15_gram55_right_eq box17503_15_gram56_checked box17503_15_gram63_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
