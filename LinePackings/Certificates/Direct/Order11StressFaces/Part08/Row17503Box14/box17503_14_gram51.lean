module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram50_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_14_gram51_run0 : Option (Grid 11) := box17503_14_gram51_run0Rows.map Grid.ofRows
private theorem box17503_14_gram51_run0_eq : (box17503_14_gram50_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_14_gram51_run0 := by decide +kernel

private theorem box17503_14_gram51_run : box17503_14_gram50_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_14_gram51_run0 :=
  box17503_14_gram51_run0_eq

private def box17503_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram51_run0 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram51_left : Option (Grid 11) := box17503_14_gram51_leftRows.map Grid.ofRows
private theorem box17503_14_gram51_left_eq : splitChild? row17503Orientation.signs box17503_14_gram51_run0 0 0 1 10 (28069434922940) false = box17503_14_gram51_left := by decide +kernel

private def box17503_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram51_run0 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram51_right : Option (Grid 11) := box17503_14_gram51_rightRows.map Grid.ofRows
private theorem box17503_14_gram51_right_eq : splitChild? row17503Orientation.signs box17503_14_gram51_run0 0 0 1 10 (28069434922940) true = box17503_14_gram51_right := by decide +kernel

private def box17503_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram51_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1))).map Grid.toRows)
private def box17503_14_gram52_run0 : Option (Grid 11) := box17503_14_gram52_run0Rows.map Grid.ofRows
private theorem box17503_14_gram52_run0_eq : (box17503_14_gram51_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1)) = box17503_14_gram52_run0 := by decide +kernel

private theorem box17503_14_gram52_run : box17503_14_gram51_left.bind (run row17503Orientation.signs 3 0x97a1a98484a1) = box17503_14_gram52_run0 :=
  box17503_14_gram52_run0_eq

private def box17503_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram52_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram52_left : Option (Grid 11) := box17503_14_gram52_leftRows.map Grid.ofRows
private theorem box17503_14_gram52_left_eq : splitChild? row17503Orientation.signs box17503_14_gram52_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram52_left := by decide +kernel

private def box17503_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram52_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram52_right : Option (Grid 11) := box17503_14_gram52_rightRows.map Grid.ofRows
private theorem box17503_14_gram52_right_eq : splitChild? row17503Orientation.signs box17503_14_gram52_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram52_right := by decide +kernel

private def box17503_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram52_left.bind (run row17503Orientation.signs 3 0x53a8a3414381))).map Grid.toRows)
private def box17503_14_gram53_run0 : Option (Grid 11) := box17503_14_gram53_run0Rows.map Grid.ofRows
private theorem box17503_14_gram53_run0_eq : (box17503_14_gram52_left.bind (run row17503Orientation.signs 3 0x53a8a3414381)) = box17503_14_gram53_run0 := by decide +kernel

private theorem box17503_14_gram53_run : box17503_14_gram52_left.bind (run row17503Orientation.signs 3 0x53a8a3414381) = box17503_14_gram53_run0 :=
  box17503_14_gram53_run0_eq

private def box17503_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram53_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram53_left : Option (Grid 11) := box17503_14_gram53_leftRows.map Grid.ofRows
private theorem box17503_14_gram53_left_eq : splitChild? row17503Orientation.signs box17503_14_gram53_run0 0 0 1 8 (128795131357800) false = box17503_14_gram53_left := by decide +kernel

private def box17503_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram53_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram53_right : Option (Grid 11) := box17503_14_gram53_rightRows.map Grid.ofRows
private theorem box17503_14_gram53_right_eq : splitChild? row17503Orientation.signs box17503_14_gram53_run0 0 0 1 8 (128795131357800) true = box17503_14_gram53_right := by decide +kernel

private def box17503_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram53_left.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a98471835183708387a184a1a38140818031))).map Grid.toRows)
private def box17503_14_gram54_run0 : Option (Grid 11) := box17503_14_gram54_run0Rows.map Grid.ofRows
private theorem box17503_14_gram54_run0_eq : (box17503_14_gram53_left.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a98471835183708387a184a1a38140818031)) = box17503_14_gram54_run0 := by decide +kernel

private def box17503_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram54_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a984))).map Grid.toRows)
private def box17503_14_gram54_run8 : Option (Grid 11) := box17503_14_gram54_run8Rows.map Grid.ofRows
private theorem box17503_14_gram54_run8_eq : (box17503_14_gram54_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a984)) = box17503_14_gram54_run8 := by decide +kernel

private def box17503_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram54_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a1))).map Grid.toRows)
private def box17503_14_gram54_run16 : Option (Grid 11) := box17503_14_gram54_run16Rows.map Grid.ofRows
private theorem box17503_14_gram54_run16_eq : (box17503_14_gram54_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a1)) = box17503_14_gram54_run16 := by decide +kernel

private def box17503_14_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram54_run16.bind (run row17503Orientation.signs 6 0xa0855062605265a160a1a671))).map Grid.toRows)
private def box17503_14_gram54_run24 : Option (Grid 11) := box17503_14_gram54_run24Rows.map Grid.ofRows
private theorem box17503_14_gram54_run24_eq : (box17503_14_gram54_run16.bind (run row17503Orientation.signs 6 0xa0855062605265a160a1a671)) = box17503_14_gram54_run24 := by decide +kernel

private theorem box17503_14_gram54_run : box17503_14_gram53_left.bind (run row17503Orientation.signs 30 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a98471835183708387a184a1a38140818031) = box17503_14_gram54_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a98471835183708387a184a1a38140818031 box17503_14_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a984 box17503_14_gram54_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a1 box17503_14_gram54_run16_eq (box17503_14_gram54_run24_eq)))

def box17503_14_gram54 : Tree 11 := .close 30 0xa0855062605265a160a1a67161a950a8a697518787a56194a07397a175a1a04164a975a851a887a591a4a98471835183708387a184a1a38140818031
private theorem box17503_14_gram54_checked : box17503_14_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram54_run (by decide +kernel)

private def box17503_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram53_right.bind (run row17503Orientation.signs 8 0xa0419031403191a4a984518384a14381a0818031))).map Grid.toRows)
private def box17503_14_gram55_run0 : Option (Grid 11) := box17503_14_gram55_run0Rows.map Grid.ofRows
private theorem box17503_14_gram55_run0_eq : (box17503_14_gram53_right.bind (run row17503Orientation.signs 8 0xa0419031403191a4a984518384a14381a0818031)) = box17503_14_gram55_run0 := by decide +kernel

private def box17503_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram55_run0.bind (run row17503Orientation.signs 2 0xa0419031))).map Grid.toRows)
private def box17503_14_gram55_run8 : Option (Grid 11) := box17503_14_gram55_run8Rows.map Grid.ofRows
private theorem box17503_14_gram55_run8_eq : (box17503_14_gram55_run0.bind (run row17503Orientation.signs 2 0xa0419031)) = box17503_14_gram55_run8 := by decide +kernel

private theorem box17503_14_gram55_run : box17503_14_gram53_right.bind (run row17503Orientation.signs 10 0xa0419031403191a4a984518384a14381a0818031) = box17503_14_gram55_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0419031403191a4a984518384a14381a0818031 box17503_14_gram55_run0_eq (box17503_14_gram55_run8_eq)

private def box17503_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram55_run8 0 0 1 10 (15741129565987) false).map Grid.toRows)
private def box17503_14_gram55_left : Option (Grid 11) := box17503_14_gram55_leftRows.map Grid.ofRows
private theorem box17503_14_gram55_left_eq : splitChild? row17503Orientation.signs box17503_14_gram55_run8 0 0 1 10 (15741129565987) false = box17503_14_gram55_left := by decide +kernel

private def box17503_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram55_run8 0 0 1 10 (15741129565987) true).map Grid.toRows)
private def box17503_14_gram55_right : Option (Grid 11) := box17503_14_gram55_rightRows.map Grid.ofRows
private theorem box17503_14_gram55_right_eq : splitChild? row17503Orientation.signs box17503_14_gram55_run8 0 0 1 10 (15741129565987) true = box17503_14_gram55_right := by decide +kernel

private def box17503_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram55_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a69791a4a98497a184a1))).map Grid.toRows)
private def box17503_14_gram56_run0 : Option (Grid 11) := box17503_14_gram56_run0Rows.map Grid.ofRows
private theorem box17503_14_gram56_run0_eq : (box17503_14_gram55_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a69791a4a98497a184a1)) = box17503_14_gram56_run0 := by decide +kernel

private def box17503_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram56_run0.bind (run row17503Orientation.signs 3 0x605265a160a1))).map Grid.toRows)
private def box17503_14_gram56_run8 : Option (Grid 11) := box17503_14_gram56_run8Rows.map Grid.ofRows
private theorem box17503_14_gram56_run8_eq : (box17503_14_gram56_run0.bind (run row17503Orientation.signs 3 0x605265a160a1)) = box17503_14_gram56_run8 := by decide +kernel

private theorem box17503_14_gram56_run : box17503_14_gram55_left.bind (run row17503Orientation.signs 11 0x605265a160a1a67161a950a8a69791a4a98497a184a1) = box17503_14_gram56_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x605265a160a1a67161a950a8a69791a4a98497a184a1 box17503_14_gram56_run0_eq (box17503_14_gram56_run8_eq)

def box17503_14_gram56 : Tree 11 := .close 11 0x605265a160a1a67161a950a8a69791a4a98497a184a1
private theorem box17503_14_gram56_checked : box17503_14_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram56_run (by decide +kernel)

private def box17503_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram55_right.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a951a850a8a984908484a190a140a1a081))).map Grid.toRows)
private def box17503_14_gram57_run0 : Option (Grid 11) := box17503_14_gram57_run0Rows.map Grid.ofRows
private theorem box17503_14_gram57_run0_eq : (box17503_14_gram55_right.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a951a850a8a984908484a190a140a1a081)) = box17503_14_gram57_run0 := by decide +kernel

private def box17503_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram57_run0.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a9))).map Grid.toRows)
private def box17503_14_gram57_run8 : Option (Grid 11) := box17503_14_gram57_run8Rows.map Grid.ofRows
private theorem box17503_14_gram57_run8_eq : (box17503_14_gram57_run0.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a9)) = box17503_14_gram57_run8 := by decide +kernel

private def box17503_14_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram57_run8.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a0414031))).map Grid.toRows)
private def box17503_14_gram57_run16 : Option (Grid 11) := box17503_14_gram57_run16Rows.map Grid.ofRows
private theorem box17503_14_gram57_run16_eq : (box17503_14_gram57_run8.bind (run row17503Orientation.signs 8 0x80a5a0855062605265a160a1a671a0414031)) = box17503_14_gram57_run16 := by decide +kernel

private def box17503_14_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram57_run16.bind (run row17503Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box17503_14_gram57_run24 : Option (Grid 11) := box17503_14_gram57_run24Rows.map Grid.ofRows
private theorem box17503_14_gram57_run24_eq : (box17503_14_gram57_run16.bind (run row17503Orientation.signs 1 0x80a5)) = box17503_14_gram57_run24 := by decide +kernel

private theorem box17503_14_gram57_run : box17503_14_gram55_right.bind (run row17503Orientation.signs 25 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a951a850a8a984908484a190a140a1a081) = box17503_14_gram57_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a951a850a8a984908484a190a140a1a081 box17503_14_gram57_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a9 box17503_14_gram57_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80a5a0855062605265a160a1a671a0414031 box17503_14_gram57_run16_eq (box17503_14_gram57_run24_eq)))

def box17503_14_gram57 : Tree 11 := .close 25 0x80a5a0855062605265a160a1a671a041403161a9a69791a4619497a14381a98064a951a850a8a984908484a190a140a1a081
private theorem box17503_14_gram57_checked : box17503_14_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram57_run (by decide +kernel)

def box17503_14_gram55 : Tree 11 := .split 10 0xa0419031403191a4a984518384a14381a0818031 1 10 (15741129565987) box17503_14_gram56 box17503_14_gram57
private theorem box17503_14_gram55_checked : box17503_14_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram55_run box17503_14_gram55_left_eq box17503_14_gram55_right_eq box17503_14_gram56_checked box17503_14_gram57_checked

def box17503_14_gram53 : Tree 11 := .split 3 0x53a8a3414381 1 8 (128795131357800) box17503_14_gram54 box17503_14_gram55
private theorem box17503_14_gram53_checked : box17503_14_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram53_run box17503_14_gram53_left_eq box17503_14_gram53_right_eq box17503_14_gram54_checked box17503_14_gram55_checked

private def box17503_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram52_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a28582a172a182a5a28582a182a5a28582a1))).map Grid.toRows)
private def box17503_14_gram58_run0 : Option (Grid 11) := box17503_14_gram58_run0Rows.map Grid.ofRows
private theorem box17503_14_gram58_run0_eq : (box17503_14_gram52_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a28582a172a182a5a28582a182a5a28582a1)) = box17503_14_gram58_run0 := by decide +kernel

private def box17503_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram58_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a285))).map Grid.toRows)
private def box17503_14_gram58_run8 : Option (Grid 11) := box17503_14_gram58_run8Rows.map Grid.ofRows
private theorem box17503_14_gram58_run8_eq : (box17503_14_gram58_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a285)) = box17503_14_gram58_run8 := by decide +kernel

private def box17503_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram58_run8.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a1))).map Grid.toRows)
private def box17503_14_gram58_run16 : Option (Grid 11) := box17503_14_gram58_run16Rows.map Grid.ofRows
private theorem box17503_14_gram58_run16_eq : (box17503_14_gram58_run8.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976297a192a1)) = box17503_14_gram58_run16 := by decide +kernel

private def box17503_14_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram58_run16.bind (run row17503Orientation.signs 4 0xa921218021308210))).map Grid.toRows)
private def box17503_14_gram58_run24 : Option (Grid 11) := box17503_14_gram58_run24Rows.map Grid.ofRows
private theorem box17503_14_gram58_run24_eq : (box17503_14_gram58_run16.bind (run row17503Orientation.signs 4 0xa921218021308210)) = box17503_14_gram58_run24 := by decide +kernel

private theorem box17503_14_gram58_run : box17503_14_gram52_right.bind (run row17503Orientation.signs 28 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a28582a172a182a5a28582a182a5a28582a1) = box17503_14_gram58_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a28582a172a182a5a28582a182a5a28582a1 box17503_14_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a285 box17503_14_gram58_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa921218021308210321021a9927682a5a285976297a192a1 box17503_14_gram58_run16_eq (box17503_14_gram58_run24_eq)))

def box17503_14_gram58 : Tree 11 := .close 28 0xa921218021308210321021a9927682a5a285976297a192a182a172a1a9212130321021a99276a28582a172a182a5a28582a182a5a28582a1
private theorem box17503_14_gram58_checked : box17503_14_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram58_run (by decide +kernel)

def box17503_14_gram52 : Tree 11 := .split 3 0x97a1a98484a1 8 10 (-176009099206376) box17503_14_gram53 box17503_14_gram58
private theorem box17503_14_gram52_checked : box17503_14_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram52_run box17503_14_gram52_left_eq box17503_14_gram52_right_eq box17503_14_gram53_checked box17503_14_gram58_checked

private def box17503_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram51_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_14_gram59_run0 : Option (Grid 11) := box17503_14_gram59_run0Rows.map Grid.ofRows
private theorem box17503_14_gram59_run0_eq : (box17503_14_gram51_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_14_gram59_run0 := by decide +kernel

private theorem box17503_14_gram59_run : box17503_14_gram51_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_14_gram59_run0 :=
  box17503_14_gram59_run0_eq

private def box17503_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram59_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram59_left : Option (Grid 11) := box17503_14_gram59_leftRows.map Grid.ofRows
private theorem box17503_14_gram59_left_eq : splitChild? row17503Orientation.signs box17503_14_gram59_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram59_left := by decide +kernel

private def box17503_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram59_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram59_right : Option (Grid 11) := box17503_14_gram59_rightRows.map Grid.ofRows
private theorem box17503_14_gram59_right_eq : splitChild? row17503Orientation.signs box17503_14_gram59_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram59_right := by decide +kernel

private theorem box17503_14_gram60_run : box17503_14_gram59_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram59_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram59_left

private def box17503_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram59_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram60_left : Option (Grid 11) := box17503_14_gram60_leftRows.map Grid.ofRows
private theorem box17503_14_gram60_left_eq : splitChild? row17503Orientation.signs box17503_14_gram59_left 0 0 1 8 (128795131357800) false = box17503_14_gram60_left := by decide +kernel

private def box17503_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram59_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram60_right : Option (Grid 11) := box17503_14_gram60_rightRows.map Grid.ofRows
private theorem box17503_14_gram60_right_eq : splitChild? row17503Orientation.signs box17503_14_gram59_left 0 0 1 8 (128795131357800) true = box17503_14_gram60_right := by decide +kernel

private def box17503_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram60_left.bind (run row17503Orientation.signs 6 0x421051839083408187318031))).map Grid.toRows)
private def box17503_14_gram61_run0 : Option (Grid 11) := box17503_14_gram61_run0Rows.map Grid.ofRows
private theorem box17503_14_gram61_run0_eq : (box17503_14_gram60_left.bind (run row17503Orientation.signs 6 0x421051839083408187318031)) = box17503_14_gram61_run0 := by decide +kernel

private theorem box17503_14_gram61_run : box17503_14_gram60_left.bind (run row17503Orientation.signs 6 0x421051839083408187318031) = box17503_14_gram61_run0 :=
  box17503_14_gram61_run0_eq

private def box17503_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram61_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram61_left : Option (Grid 11) := box17503_14_gram61_leftRows.map Grid.ofRows
private theorem box17503_14_gram61_left_eq : splitChild? row17503Orientation.signs box17503_14_gram61_run0 0 0 1 10 (40397740279893) false = box17503_14_gram61_left := by decide +kernel

private def box17503_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram61_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram61_right : Option (Grid 11) := box17503_14_gram61_rightRows.map Grid.ofRows
private theorem box17503_14_gram61_right_eq : splitChild? row17503Orientation.signs box17503_14_gram61_run0 0 0 1 10 (40397740279893) true = box17503_14_gram61_right := by decide +kernel

private def box17503_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram61_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28572a1824082a5a28597a140818240a98484a142a1))).map Grid.toRows)
private def box17503_14_gram62_run0 : Option (Grid 11) := box17503_14_gram62_run0Rows.map Grid.ofRows
private theorem box17503_14_gram62_run0_eq : (box17503_14_gram61_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28572a1824082a5a28597a140818240a98484a142a1)) = box17503_14_gram62_run0 := by decide +kernel

private def box17503_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram62_run0.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28572a18240))).map Grid.toRows)
private def box17503_14_gram62_run8 : Option (Grid 11) := box17503_14_gram62_run8Rows.map Grid.ofRows
private theorem box17503_14_gram62_run8_eq : (box17503_14_gram62_run0.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28572a18240)) = box17503_14_gram62_run8 := by decide +kernel

private theorem box17503_14_gram62_run : box17503_14_gram61_left.bind (run row17503Orientation.signs 16 0x2180821021a9927682a5a28572a1824082a5a28597a140818240a98484a142a1) = box17503_14_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x2180821021a9927682a5a28572a1824082a5a28597a140818240a98484a142a1 box17503_14_gram62_run0_eq (box17503_14_gram62_run8_eq)

def box17503_14_gram62 : Tree 11 := .close 16 0x2180821021a9927682a5a28572a1824082a5a28597a140818240a98484a142a1
private theorem box17503_14_gram62_checked : box17503_14_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram62_run (by decide +kernel)

private def box17503_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram61_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a175a8a984918487a184a1a081))).map Grid.toRows)
private def box17503_14_gram63_run0 : Option (Grid 11) := box17503_14_gram63_run0Rows.map Grid.ofRows
private theorem box17503_14_gram63_run0_eq : (box17503_14_gram61_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a175a8a984918487a184a1a081)) = box17503_14_gram63_run0 := by decide +kernel

private def box17503_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram63_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_14_gram63_run8 : Option (Grid 11) := box17503_14_gram63_run8Rows.map Grid.ofRows
private theorem box17503_14_gram63_run8_eq : (box17503_14_gram63_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_14_gram63_run8 := by decide +kernel

private theorem box17503_14_gram63_run : box17503_14_gram61_right.bind (run row17503Orientation.signs 10 0x619464a9a98090a175a8a984918487a184a1a081) = box17503_14_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a9a98090a175a8a984918487a184a1a081 box17503_14_gram63_run0_eq (box17503_14_gram63_run8_eq)

private def box17503_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram63_run8 0 0 8 10 (-188337404563329) false).map Grid.toRows)
private def box17503_14_gram63_left : Option (Grid 11) := box17503_14_gram63_leftRows.map Grid.ofRows
private theorem box17503_14_gram63_left_eq : splitChild? row17503Orientation.signs box17503_14_gram63_run8 0 0 8 10 (-188337404563329) false = box17503_14_gram63_left := by decide +kernel

private def box17503_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram63_run8 0 0 8 10 (-188337404563329) true).map Grid.toRows)
private def box17503_14_gram63_right : Option (Grid 11) := box17503_14_gram63_rightRows.map Grid.ofRows
private theorem box17503_14_gram63_right_eq : splitChild? row17503Orientation.signs box17503_14_gram63_run8 0 0 8 10 (-188337404563329) true = box17503_14_gram63_right := by decide +kernel

private def box17503_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram63_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a850a8a697518791a4a98497a187a184a1))).map Grid.toRows)
private def box17503_14_gram64_run0 : Option (Grid 11) := box17503_14_gram64_run0Rows.map Grid.ofRows
private theorem box17503_14_gram64_run0_eq : (box17503_14_gram63_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a850a8a697518791a4a98497a187a184a1)) = box17503_14_gram64_run0 := by decide +kernel

private def box17503_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram64_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a8))).map Grid.toRows)
private def box17503_14_gram64_run8 : Option (Grid 11) := box17503_14_gram64_run8Rows.map Grid.ofRows
private theorem box17503_14_gram64_run8_eq : (box17503_14_gram64_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a8)) = box17503_14_gram64_run8 := by decide +kernel

private def box17503_14_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram64_run8.bind (run row17503Orientation.signs 1 0xa096))).map Grid.toRows)
private def box17503_14_gram64_run16 : Option (Grid 11) := box17503_14_gram64_run16Rows.map Grid.ofRows
private theorem box17503_14_gram64_run16_eq : (box17503_14_gram64_run8.bind (run row17503Orientation.signs 1 0xa096)) = box17503_14_gram64_run16 := by decide +kernel

private theorem box17503_14_gram64_run : box17503_14_gram63_left.bind (run row17503Orientation.signs 17 0xa096a0855062605265a160a1a67161a951a850a8a697518791a4a98497a187a184a1) = box17503_14_gram64_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa096a0855062605265a160a1a67161a951a850a8a697518791a4a98497a187a184a1 box17503_14_gram64_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa096a0855062605265a160a1a67161a951a8 box17503_14_gram64_run8_eq (box17503_14_gram64_run16_eq))

def box17503_14_gram64 : Tree 11 := .close 17 0xa096a0855062605265a160a1a67161a951a850a8a697518791a4a98497a187a184a1
private theorem box17503_14_gram64_checked : box17503_14_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram64_run (by decide +kernel)

private def box17503_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram63_right.bind (run row17503Orientation.signs 8 0x9276728597a192a182a12180215050a887a582a550a2a05275a1a25151a850a8518787a1a081))).map Grid.toRows)
private def box17503_14_gram65_run0 : Option (Grid 11) := box17503_14_gram65_run0Rows.map Grid.ofRows
private theorem box17503_14_gram65_run0_eq : (box17503_14_gram63_right.bind (run row17503Orientation.signs 8 0x9276728597a192a182a12180215050a887a582a550a2a05275a1a25151a850a8518787a1a081)) = box17503_14_gram65_run0 := by decide +kernel

private def box17503_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram65_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a12180215050a887a582a550a2))).map Grid.toRows)
private def box17503_14_gram65_run8 : Option (Grid 11) := box17503_14_gram65_run8Rows.map Grid.ofRows
private theorem box17503_14_gram65_run8_eq : (box17503_14_gram65_run0.bind (run row17503Orientation.signs 8 0x9276728597a192a182a12180215050a887a582a550a2)) = box17503_14_gram65_run8 := by decide +kernel

private def box17503_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram65_run8.bind (run row17503Orientation.signs 3 0x9276728597a1))).map Grid.toRows)
private def box17503_14_gram65_run16 : Option (Grid 11) := box17503_14_gram65_run16Rows.map Grid.ofRows
private theorem box17503_14_gram65_run16_eq : (box17503_14_gram65_run8.bind (run row17503Orientation.signs 3 0x9276728597a1)) = box17503_14_gram65_run16 := by decide +kernel

private theorem box17503_14_gram65_run : box17503_14_gram63_right.bind (run row17503Orientation.signs 19 0x9276728597a192a182a12180215050a887a582a550a2a05275a1a25151a850a8518787a1a081) = box17503_14_gram65_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276728597a192a182a12180215050a887a582a550a2a05275a1a25151a850a8518787a1a081 box17503_14_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728597a192a182a12180215050a887a582a550a2 box17503_14_gram65_run8_eq (box17503_14_gram65_run16_eq))

def box17503_14_gram65 : Tree 11 := .close 19 0x9276728597a192a182a12180215050a887a582a550a2a05275a1a25151a850a8518787a1a081
private theorem box17503_14_gram65_checked : box17503_14_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram65_run (by decide +kernel)

def box17503_14_gram63 : Tree 11 := .split 10 0x619464a9a98090a175a8a984918487a184a1a081 8 10 (-188337404563329) box17503_14_gram64 box17503_14_gram65
private theorem box17503_14_gram63_checked : box17503_14_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram63_run box17503_14_gram63_left_eq box17503_14_gram63_right_eq box17503_14_gram64_checked box17503_14_gram65_checked

def box17503_14_gram61 : Tree 11 := .split 6 0x421051839083408187318031 1 10 (40397740279893) box17503_14_gram62 box17503_14_gram63
private theorem box17503_14_gram61_checked : box17503_14_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram61_run box17503_14_gram61_left_eq box17503_14_gram61_right_eq box17503_14_gram62_checked box17503_14_gram63_checked

private def box17503_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram60_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a98090a19031a9849384918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram66_run0 : Option (Grid 11) := box17503_14_gram66_run0Rows.map Grid.ofRows
private theorem box17503_14_gram66_run0_eq : (box17503_14_gram60_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a98090a19031a9849384918484a1a0818031)) = box17503_14_gram66_run0 := by decide +kernel

private def box17503_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram66_run0.bind (run row17503Orientation.signs 5 0x619464a9a98090a1a980))).map Grid.toRows)
private def box17503_14_gram66_run8 : Option (Grid 11) := box17503_14_gram66_run8Rows.map Grid.ofRows
private theorem box17503_14_gram66_run8_eq : (box17503_14_gram66_run0.bind (run row17503Orientation.signs 5 0x619464a9a98090a1a980)) = box17503_14_gram66_run8 := by decide +kernel

private theorem box17503_14_gram66_run : box17503_14_gram60_right.bind (run row17503Orientation.signs 13 0x619464a9a98090a1a98090a19031a9849384918484a1a0818031) = box17503_14_gram66_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619464a9a98090a1a98090a19031a9849384918484a1a0818031 box17503_14_gram66_run0_eq (box17503_14_gram66_run8_eq)

private def box17503_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram66_run8 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram66_left : Option (Grid 11) := box17503_14_gram66_leftRows.map Grid.ofRows
private theorem box17503_14_gram66_left_eq : splitChild? row17503Orientation.signs box17503_14_gram66_run8 0 0 1 10 (40397740279893) false = box17503_14_gram66_left := by decide +kernel

private def box17503_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram66_run8 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram66_right : Option (Grid 11) := box17503_14_gram66_rightRows.map Grid.ofRows
private theorem box17503_14_gram66_right_eq : splitChild? row17503Orientation.signs box17503_14_gram66_run8 0 0 1 10 (40397740279893) true = box17503_14_gram66_right := by decide +kernel

private def box17503_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram66_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a98053a89184908484a190a140a1a341a041))).map Grid.toRows)
private def box17503_14_gram67_run0 : Option (Grid 11) := box17503_14_gram67_run0Rows.map Grid.ofRows
private theorem box17503_14_gram67_run0_eq : (box17503_14_gram66_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a98053a89184908484a190a140a1a341a041)) = box17503_14_gram67_run0 := by decide +kernel

private def box17503_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram67_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a980))).map Grid.toRows)
private def box17503_14_gram67_run8 : Option (Grid 11) := box17503_14_gram67_run8Rows.map Grid.ofRows
private theorem box17503_14_gram67_run8_eq : (box17503_14_gram67_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a980)) = box17503_14_gram67_run8 := by decide +kernel

private def box17503_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram67_run8.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031))).map Grid.toRows)
private def box17503_14_gram67_run16 : Option (Grid 11) := box17503_14_gram67_run16Rows.map Grid.ofRows
private theorem box17503_14_gram67_run16_eq : (box17503_14_gram67_run8.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a950a8a671a0414031)) = box17503_14_gram67_run16 := by decide +kernel

private def box17503_14_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram67_run16.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_14_gram67_run24 : Option (Grid 11) := box17503_14_gram67_run24Rows.map Grid.ofRows
private theorem box17503_14_gram67_run24_eq : (box17503_14_gram67_run16.bind (run row17503Orientation.signs 1 0x6052)) = box17503_14_gram67_run24 := by decide +kernel

private theorem box17503_14_gram67_run : box17503_14_gram66_left.bind (run row17503Orientation.signs 25 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a98053a89184908484a190a140a1a341a041) = box17503_14_gram67_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a98053a89184908484a190a140a1a341a041 box17503_14_gram67_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a980 box17503_14_gram67_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x605265a160a1a67161a950a8a671a0414031 box17503_14_gram67_run16_eq (box17503_14_gram67_run24_eq)))

def box17503_14_gram67 : Tree 11 := .close 25 0x605265a160a1a67161a950a8a671a0414031a98061a9a697518397a190a14381a98053a89184908484a190a140a1a341a041
private theorem box17503_14_gram67_checked : box17503_14_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram67_run (by decide +kernel)

private def box17503_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram66_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1a341a98064a990a14381a98097a1a081))).map Grid.toRows)
private def box17503_14_gram68_run0 : Option (Grid 11) := box17503_14_gram68_run0Rows.map Grid.ofRows
private theorem box17503_14_gram68_run0_eq : (box17503_14_gram66_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1a341a98064a990a14381a98097a1a081)) = box17503_14_gram68_run0 := by decide +kernel

private def box17503_14_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram68_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1))).map Grid.toRows)
private def box17503_14_gram68_run8 : Option (Grid 11) := box17503_14_gram68_run8Rows.map Grid.ofRows
private theorem box17503_14_gram68_run8_eq : (box17503_14_gram68_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1)) = box17503_14_gram68_run8 := by decide +kernel

private def box17503_14_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram68_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183))).map Grid.toRows)
private def box17503_14_gram68_run16 : Option (Grid 11) := box17503_14_gram68_run16Rows.map Grid.ofRows
private theorem box17503_14_gram68_run16_eq : (box17503_14_gram68_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a991a45183)) = box17503_14_gram68_run16 := by decide +kernel

private def box17503_14_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram68_run16.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_14_gram68_run24 : Option (Grid 11) := box17503_14_gram68_run24Rows.map Grid.ofRows
private theorem box17503_14_gram68_run24_eq : (box17503_14_gram68_run16.bind (run row17503Orientation.signs 1 0xa085)) = box17503_14_gram68_run24 := by decide +kernel

private theorem box17503_14_gram68_run : box17503_14_gram66_right.bind (run row17503Orientation.signs 25 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1a341a98064a990a14381a98097a1a081) = box17503_14_gram68_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1a341a98064a990a14381a98097a1a081 box17503_14_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1 box17503_14_gram68_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa0855062605265a160a1a67161a991a45183 box17503_14_gram68_run16_eq (box17503_14_gram68_run24_eq)))

def box17503_14_gram68 : Tree 11 := .close 25 0xa0855062605265a160a1a67161a991a45183a671a98061a953a850a8a697619490a1a341a98064a990a14381a98097a1a081
private theorem box17503_14_gram68_checked : box17503_14_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram68_run (by decide +kernel)

def box17503_14_gram66 : Tree 11 := .split 13 0x619464a9a98090a1a98090a19031a9849384918484a1a0818031 1 10 (40397740279893) box17503_14_gram67 box17503_14_gram68
private theorem box17503_14_gram66_checked : box17503_14_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram66_run box17503_14_gram66_left_eq box17503_14_gram66_right_eq box17503_14_gram67_checked box17503_14_gram68_checked

def box17503_14_gram60 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram61 box17503_14_gram66
private theorem box17503_14_gram60_checked : box17503_14_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram60_run box17503_14_gram60_left_eq box17503_14_gram60_right_eq box17503_14_gram61_checked box17503_14_gram66_checked

private def box17503_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram59_right.bind (run row17503Orientation.signs 2 0x75a853a8))).map Grid.toRows)
private def box17503_14_gram69_run0 : Option (Grid 11) := box17503_14_gram69_run0Rows.map Grid.ofRows
private theorem box17503_14_gram69_run0_eq : (box17503_14_gram59_right.bind (run row17503Orientation.signs 2 0x75a853a8)) = box17503_14_gram69_run0 := by decide +kernel

private theorem box17503_14_gram69_run : box17503_14_gram59_right.bind (run row17503Orientation.signs 2 0x75a853a8) = box17503_14_gram69_run0 :=
  box17503_14_gram69_run0_eq

private def box17503_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram69_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram69_left : Option (Grid 11) := box17503_14_gram69_leftRows.map Grid.ofRows
private theorem box17503_14_gram69_left_eq : splitChild? row17503Orientation.signs box17503_14_gram69_run0 0 0 1 8 (128795131357800) false = box17503_14_gram69_left := by decide +kernel

private def box17503_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram69_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram69_right : Option (Grid 11) := box17503_14_gram69_rightRows.map Grid.ofRows
private theorem box17503_14_gram69_right_eq : splitChild? row17503Orientation.signs box17503_14_gram69_run0 0 0 1 8 (128795131357800) true = box17503_14_gram69_right := by decide +kernel

private def box17503_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram69_left.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a851879184908471835183708387a184a1a38140818031))).map Grid.toRows)
private def box17503_14_gram70_run0 : Option (Grid 11) := box17503_14_gram70_run0Rows.map Grid.ofRows
private theorem box17503_14_gram70_run0_eq : (box17503_14_gram69_left.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a851879184908471835183708387a184a1a38140818031)) = box17503_14_gram70_run0 := by decide +kernel

private def box17503_14_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram70_run0.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a8518791849084))).map Grid.toRows)
private def box17503_14_gram70_run8 : Option (Grid 11) := box17503_14_gram70_run8Rows.map Grid.ofRows
private theorem box17503_14_gram70_run8_eq : (box17503_14_gram70_run0.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a8518791849084)) = box17503_14_gram70_run8 := by decide +kernel

private def box17503_14_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram70_run8.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187))).map Grid.toRows)
private def box17503_14_gram70_run16 : Option (Grid 11) := box17503_14_gram70_run16Rows.map Grid.ofRows
private theorem box17503_14_gram70_run16_eq : (box17503_14_gram70_run8.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187)) = box17503_14_gram70_run16 := by decide +kernel

private def box17503_14_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram70_run16.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a5))).map Grid.toRows)
private def box17503_14_gram70_run24 : Option (Grid 11) := box17503_14_gram70_run24Rows.map Grid.ofRows
private theorem box17503_14_gram70_run24_eq : (box17503_14_gram70_run16.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172a1a281218021303210518782a5)) = box17503_14_gram70_run24 := by decide +kernel

private def box17503_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram70_run24.bind (run row17503Orientation.signs 5 0x92767285976275a192a1))).map Grid.toRows)
private def box17503_14_gram70_run32 : Option (Grid 11) := box17503_14_gram70_run32Rows.map Grid.ofRows
private theorem box17503_14_gram70_run32_eq : (box17503_14_gram70_run24.bind (run row17503Orientation.signs 5 0x92767285976275a192a1)) = box17503_14_gram70_run32 := by decide +kernel

private theorem box17503_14_gram70_run : box17503_14_gram69_left.bind (run row17503Orientation.signs 37 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a851879184908471835183708387a184a1a38140818031) = box17503_14_gram70_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a851879184908471835183708387a184a1a38140818031 box17503_14_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a8518791849084 box17503_14_gram70_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187 box17503_14_gram70_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92767285976275a192a182a172a1a281218021303210518782a5 box17503_14_gram70_run24_eq (box17503_14_gram70_run32_eq))))

def box17503_14_gram70 : Tree 11 := .close 37 0x92767285976275a192a182a172a1a281218021303210518782a521a5a28597a175a182a1a251a9805187a07375a19041873151a851879184908471835183708387a184a1a38140818031
private theorem box17503_14_gram70_checked : box17503_14_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram70_run (by decide +kernel)

private def box17503_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram69_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_14_gram71_run0 : Option (Grid 11) := box17503_14_gram71_run0Rows.map Grid.ofRows
private theorem box17503_14_gram71_run0_eq : (box17503_14_gram69_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_14_gram71_run0 := by decide +kernel

private theorem box17503_14_gram71_run : box17503_14_gram69_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_14_gram71_run0 :=
  box17503_14_gram71_run0_eq

private def box17503_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram71_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram71_left : Option (Grid 11) := box17503_14_gram71_leftRows.map Grid.ofRows
private theorem box17503_14_gram71_left_eq : splitChild? row17503Orientation.signs box17503_14_gram71_run0 0 0 1 10 (40397740279893) false = box17503_14_gram71_left := by decide +kernel

private def box17503_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram71_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram71_right : Option (Grid 11) := box17503_14_gram71_rightRows.map Grid.ofRows
private theorem box17503_14_gram71_right_eq : splitChild? row17503Orientation.signs box17503_14_gram71_run0 0 0 1 10 (40397740279893) true = box17503_14_gram71_right := by decide +kernel

private def box17503_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram71_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1938151a8918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram72_run0 : Option (Grid 11) := box17503_14_gram72_run0Rows.map Grid.ofRows
private theorem box17503_14_gram72_run0_eq : (box17503_14_gram71_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1938151a8918487a384a1a981a381a081)) = box17503_14_gram72_run0 := by decide +kernel

private def box17503_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1))).map Grid.toRows)
private def box17503_14_gram72_run8 : Option (Grid 11) := box17503_14_gram72_run8Rows.map Grid.ofRows
private theorem box17503_14_gram72_run8_eq : (box17503_14_gram72_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1)) = box17503_14_gram72_run8 := by decide +kernel

private def box17503_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a1))).map Grid.toRows)
private def box17503_14_gram72_run16 : Option (Grid 11) := box17503_14_gram72_run16Rows.map Grid.ofRows
private theorem box17503_14_gram72_run16_eq : (box17503_14_gram72_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a1)) = box17503_14_gram72_run16 := by decide +kernel

private def box17503_14_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a980))).map Grid.toRows)
private def box17503_14_gram72_run24 : Option (Grid 11) := box17503_14_gram72_run24Rows.map Grid.ofRows
private theorem box17503_14_gram72_run24_eq : (box17503_14_gram72_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a980)) = box17503_14_gram72_run24 := by decide +kernel

private def box17503_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run24.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a98051879276))).map Grid.toRows)
private def box17503_14_gram72_run32 : Option (Grid 11) := box17503_14_gram72_run32Rows.map Grid.ofRows
private theorem box17503_14_gram72_run32_eq : (box17503_14_gram72_run24.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a98051879276)) = box17503_14_gram72_run32 := by decide +kernel

private def box17503_14_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run32.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5))).map Grid.toRows)
private def box17503_14_gram72_run40 : Option (Grid 11) := box17503_14_gram72_run40Rows.map Grid.ofRows
private theorem box17503_14_gram72_run40_eq : (box17503_14_gram72_run32.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5)) = box17503_14_gram72_run40 := by decide +kernel

private def box17503_14_gram72_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run40.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a1))).map Grid.toRows)
private def box17503_14_gram72_run48 : Option (Grid 11) := box17503_14_gram72_run48Rows.map Grid.ofRows
private theorem box17503_14_gram72_run48_eq : (box17503_14_gram72_run40.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a1)) = box17503_14_gram72_run48 := by decide +kernel

private def box17503_14_gram72_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram72_run48.bind (run row17503Orientation.signs 3 0x802121802130))).map Grid.toRows)
private def box17503_14_gram72_run56 : Option (Grid 11) := box17503_14_gram72_run56Rows.map Grid.ofRows
private theorem box17503_14_gram72_run56_eq : (box17503_14_gram72_run48.bind (run row17503Orientation.signs 3 0x802121802130)) = box17503_14_gram72_run56 := by decide +kernel

private theorem box17503_14_gram72_run : box17503_14_gram71_left.bind (run row17503Orientation.signs 59 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1938151a8918487a384a1a981a381a081) = box17503_14_gram72_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1938151a8918487a384a1a981a381a081 box17503_14_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1 box17503_14_gram72_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a1 box17503_14_gram72_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a980 box17503_14_gram72_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a98051879276 box17503_14_gram72_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5 box17503_14_gram72_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x8021218021308210321021a9927682a5a28597a182a1 box17503_14_gram72_run48_eq (box17503_14_gram72_run56_eq)))))))

def box17503_14_gram72 : Tree 11 := .close 59 0x8021218021308210321021a9927682a5a28597a182a172a1a251a9802130321021a9927682a5905297a172a1a25121a0a9805187927687a5905297a175a172a19081a251a98050a8518792769084a07350a275a172a190a1a25151879083708397a187a175a1938151a8918487a384a1a981a381a081
private theorem box17503_14_gram72_checked : box17503_14_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram72_run (by decide +kernel)

private def box17503_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram71_right.bind (run row17503Orientation.signs 3 0x908393819184))).map Grid.toRows)
private def box17503_14_gram73_run0 : Option (Grid 11) := box17503_14_gram73_run0Rows.map Grid.ofRows
private theorem box17503_14_gram73_run0_eq : (box17503_14_gram71_right.bind (run row17503Orientation.signs 3 0x908393819184)) = box17503_14_gram73_run0 := by decide +kernel

private theorem box17503_14_gram73_run : box17503_14_gram71_right.bind (run row17503Orientation.signs 3 0x908393819184) = box17503_14_gram73_run0 :=
  box17503_14_gram73_run0_eq

private def box17503_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram73_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram73_left : Option (Grid 11) := box17503_14_gram73_leftRows.map Grid.ofRows
private theorem box17503_14_gram73_left_eq : splitChild? row17503Orientation.signs box17503_14_gram73_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram73_left := by decide +kernel

private def box17503_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram73_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram73_right : Option (Grid 11) := box17503_14_gram73_rightRows.map Grid.ofRows
private theorem box17503_14_gram73_right_eq : splitChild? row17503Orientation.signs box17503_14_gram73_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram73_right := by decide +kernel

private def box17503_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram73_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25121a0a98090a1a251a98051a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram74_run0 : Option (Grid 11) := box17503_14_gram74_run0Rows.map Grid.ofRows
private theorem box17503_14_gram74_run0_eq : (box17503_14_gram73_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25121a0a98090a1a251a98051a8918484a1a081)) = box17503_14_gram74_run0 := by decide +kernel

private def box17503_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram74_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_14_gram74_run8 : Option (Grid 11) := box17503_14_gram74_run8Rows.map Grid.ofRows
private theorem box17503_14_gram74_run8_eq : (box17503_14_gram74_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25121a0)) = box17503_14_gram74_run8 := by decide +kernel

private def box17503_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram74_run8.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_14_gram74_run16 : Option (Grid 11) := box17503_14_gram74_run16Rows.map Grid.ofRows
private theorem box17503_14_gram74_run16_eq : (box17503_14_gram74_run8.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_14_gram74_run16 := by decide +kernel

private theorem box17503_14_gram74_run : box17503_14_gram73_left.bind (run row17503Orientation.signs 18 0x218021308210321021a9927697a172a1a25121a0a98090a1a251a98051a8918484a1a081) = box17503_14_gram74_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x218021308210321021a9927697a172a1a25121a0a98090a1a251a98051a8918484a1a081 box17503_14_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a9927697a172a1a25121a0 box17503_14_gram74_run8_eq (box17503_14_gram74_run16_eq))

def box17503_14_gram74 : Tree 11 := .close 18 0x218021308210321021a9927697a172a1a25121a0a98090a1a251a98051a8918484a1a081
private theorem box17503_14_gram74_checked : box17503_14_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram74_run (by decide +kernel)

private def box17503_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram73_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1a25151a89184908487a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram75_run0 : Option (Grid 11) := box17503_14_gram75_run0Rows.map Grid.ofRows
private theorem box17503_14_gram75_run0_eq : (box17503_14_gram73_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1a25151a89184908487a184a1a381a081)) = box17503_14_gram75_run0 := by decide +kernel

private def box17503_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram75_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1))).map Grid.toRows)
private def box17503_14_gram75_run8 : Option (Grid 11) := box17503_14_gram75_run8Rows.map Grid.ofRows
private theorem box17503_14_gram75_run8_eq : (box17503_14_gram75_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1)) = box17503_14_gram75_run8 := by decide +kernel

private def box17503_14_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram75_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5))).map Grid.toRows)
private def box17503_14_gram75_run16 : Option (Grid 11) := box17503_14_gram75_run16Rows.map Grid.ofRows
private theorem box17503_14_gram75_run16_eq : (box17503_14_gram75_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a572a5)) = box17503_14_gram75_run16 := by decide +kernel

private theorem box17503_14_gram75_run : box17503_14_gram73_right.bind (run row17503Orientation.signs 22 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1a25151a89184908487a184a1a381a081) = box17503_14_gram75_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1a25151a89184908487a184a1a381a081 box17503_14_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1 box17503_14_gram75_run8_eq (box17503_14_gram75_run16_eq))

def box17503_14_gram75 : Tree 11 := .close 22 0x312021a932a8927682a572a5a28597a175a182a0a980518782a575a1a25151a89184908487a184a1a381a081
private theorem box17503_14_gram75_checked : box17503_14_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram75_run (by decide +kernel)

def box17503_14_gram73 : Tree 11 := .split 3 0x908393819184 8 10 (-163680793849423) box17503_14_gram74 box17503_14_gram75
private theorem box17503_14_gram73_checked : box17503_14_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram73_run box17503_14_gram73_left_eq box17503_14_gram73_right_eq box17503_14_gram74_checked box17503_14_gram75_checked

def box17503_14_gram71 : Tree 11 := .split 2 0x51838031 1 10 (40397740279893) box17503_14_gram72 box17503_14_gram73
private theorem box17503_14_gram71_checked : box17503_14_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram71_run box17503_14_gram71_left_eq box17503_14_gram71_right_eq box17503_14_gram72_checked box17503_14_gram73_checked

def box17503_14_gram69 : Tree 11 := .split 2 0x75a853a8 1 8 (128795131357800) box17503_14_gram70 box17503_14_gram71
private theorem box17503_14_gram69_checked : box17503_14_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram69_run box17503_14_gram69_left_eq box17503_14_gram69_right_eq box17503_14_gram70_checked box17503_14_gram71_checked

def box17503_14_gram59 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-176009099206376) box17503_14_gram60 box17503_14_gram69
private theorem box17503_14_gram59_checked : box17503_14_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram59_run box17503_14_gram59_left_eq box17503_14_gram59_right_eq box17503_14_gram60_checked box17503_14_gram69_checked

def box17503_14_gram51 : Tree 11 := .split 2 0x40818031 1 10 (28069434922940) box17503_14_gram52 box17503_14_gram59
theorem box17503_14_gram51_checked : box17503_14_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram51_run box17503_14_gram51_left_eq box17503_14_gram51_right_eq box17503_14_gram52_checked box17503_14_gram59_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
