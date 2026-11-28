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
private theorem box17503_11_gram1110_run : box17503_11_gram1109_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1109_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1109_left

private def box17503_11_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1109_left 0 0 8 10 (-49660330265027) false).map Grid.toRows)
private def box17503_11_gram1110_left : Option (Grid 11) := box17503_11_gram1110_leftRows.map Grid.ofRows
private theorem box17503_11_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1109_left 0 0 8 10 (-49660330265027) false = box17503_11_gram1110_left := by decide +kernel

private def box17503_11_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1109_left 0 0 8 10 (-49660330265027) true).map Grid.toRows)
private def box17503_11_gram1110_right : Option (Grid 11) := box17503_11_gram1110_rightRows.map Grid.ofRows
private theorem box17503_11_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1109_left 0 0 8 10 (-49660330265027) true = box17503_11_gram1110_right := by decide +kernel

private theorem box17503_11_gram1111_run : box17503_11_gram1110_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1110_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1110_left

private def box17503_11_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1110_left 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram1111_left : Option (Grid 11) := box17503_11_gram1111_leftRows.map Grid.ofRows
private theorem box17503_11_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1110_left 0 0 1 8 (54068895662763) false = box17503_11_gram1111_left := by decide +kernel

private def box17503_11_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1110_left 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram1111_right : Option (Grid 11) := box17503_11_gram1111_rightRows.map Grid.ofRows
private theorem box17503_11_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1110_left 0 0 1 8 (54068895662763) true = box17503_11_gram1111_right := by decide +kernel

private def box17503_11_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1111_left.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_11_gram1112_run0 : Option (Grid 11) := box17503_11_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1112_run0_eq : (box17503_11_gram1111_left.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a041403184a0a18043104381a081a071403184a143817081)) = box17503_11_gram1112_run0 := by decide +kernel

private def box17503_11_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1112_run0.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a041403184a0a180))).map Grid.toRows)
private def box17503_11_gram1112_run8 : Option (Grid 11) := box17503_11_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1112_run8_eq : (box17503_11_gram1112_run0.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a041403184a0a180)) = box17503_11_gram1112_run8 := by decide +kernel

private def box17503_11_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1112_run8.bind (run row17503Orientation.signs 2 0x10838041))).map Grid.toRows)
private def box17503_11_gram1112_run16 : Option (Grid 11) := box17503_11_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1112_run16_eq : (box17503_11_gram1112_run8.bind (run row17503Orientation.signs 2 0x10838041)) = box17503_11_gram1112_run16 := by decide +kernel

private theorem box17503_11_gram1112_run : box17503_11_gram1111_left.bind (run row17503Orientation.signs 18 0x10838041403184a043104381a041403184a0a18043104381a081a071403184a143817081) = box17503_11_gram1112_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x10838041403184a043104381a041403184a0a18043104381a081a071403184a143817081 box17503_11_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x10838041403184a043104381a041403184a0a180 box17503_11_gram1112_run8_eq (box17503_11_gram1112_run16_eq))

def box17503_11_gram1112 : Tree 11 := .close 18 0x10838041403184a043104381a041403184a0a18043104381a081a071403184a143817081
private theorem box17503_11_gram1112_checked : box17503_11_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1111_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1112_run (by decide +kernel)

private def box17503_11_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1111_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1113_run0 : Option (Grid 11) := box17503_11_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1113_run0_eq : (box17503_11_gram1111_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1113_run0 := by decide +kernel

private theorem box17503_11_gram1113_run : box17503_11_gram1111_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1113_run0 :=
  box17503_11_gram1113_run0_eq

private def box17503_11_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1113_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram1113_left : Option (Grid 11) := box17503_11_gram1113_leftRows.map Grid.ofRows
private theorem box17503_11_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1113_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1113_left := by decide +kernel

private def box17503_11_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1113_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram1113_right : Option (Grid 11) := box17503_11_gram1113_rightRows.map Grid.ofRows
private theorem box17503_11_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1113_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1113_right := by decide +kernel

private def box17503_11_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1113_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_11_gram1114_run0 : Option (Grid 11) := box17503_11_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1114_run0_eq : (box17503_11_gram1113_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a040a1a081a04140814031438184a1)) = box17503_11_gram1114_run0 := by decide +kernel

private def box17503_11_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1114_run0.bind (run row17503Orientation.signs 4 0x82a1a21021303210))).map Grid.toRows)
private def box17503_11_gram1114_run8 : Option (Grid 11) := box17503_11_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1114_run8_eq : (box17503_11_gram1114_run0.bind (run row17503Orientation.signs 4 0x82a1a21021303210)) = box17503_11_gram1114_run8 := by decide +kernel

private theorem box17503_11_gram1114_run : box17503_11_gram1113_left.bind (run row17503Orientation.signs 12 0x82a1a2102130321021a040a1a081a04140814031438184a1) = box17503_11_gram1114_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a1a2102130321021a040a1a081a04140814031438184a1 box17503_11_gram1114_run0_eq (box17503_11_gram1114_run8_eq)

private def box17503_11_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1114_run8 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1114_left : Option (Grid 11) := box17503_11_gram1114_leftRows.map Grid.ofRows
private theorem box17503_11_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1114_run8 0 0 8 10 (-74612961007905) false = box17503_11_gram1114_left := by decide +kernel

private def box17503_11_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1114_run8 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1114_right : Option (Grid 11) := box17503_11_gram1114_rightRows.map Grid.ofRows
private theorem box17503_11_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1114_run8 0 0 8 10 (-74612961007905) true = box17503_11_gram1114_right := by decide +kernel

private def box17503_11_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1114_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a285918484a0))).map Grid.toRows)
private def box17503_11_gram1115_run0 : Option (Grid 11) := box17503_11_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1115_run0_eq : (box17503_11_gram1114_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a285918484a0)) = box17503_11_gram1115_run0 := by decide +kernel

private theorem box17503_11_gram1115_run : box17503_11_gram1114_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a285918484a0) = box17503_11_gram1115_run0 :=
  box17503_11_gram1115_run0_eq

private def box17503_11_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1115_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1115_left : Option (Grid 11) := box17503_11_gram1115_leftRows.map Grid.ofRows
private theorem box17503_11_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1115_run0 0 0 1 8 (78286765506018) false = box17503_11_gram1115_left := by decide +kernel

private def box17503_11_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1115_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1115_right : Option (Grid 11) := box17503_11_gram1115_rightRows.map Grid.ofRows
private theorem box17503_11_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1115_run0 0 0 1 8 (78286765506018) true = box17503_11_gram1115_right := by decide +kernel

private def box17503_11_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1115_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram1116_run0 : Option (Grid 11) := box17503_11_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1116_run0_eq : (box17503_11_gram1115_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram1116_run0 := by decide +kernel

private theorem box17503_11_gram1116_run : box17503_11_gram1115_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram1116_run0 :=
  box17503_11_gram1116_run0_eq

def box17503_11_gram1116 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram1116_checked : box17503_11_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1115_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1116_run (by decide +kernel)

private def box17503_11_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1115_right.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a032a0958050a8a381a081908140818031))).map Grid.toRows)
private def box17503_11_gram1117_run0 : Option (Grid 11) := box17503_11_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run0_eq : (box17503_11_gram1115_right.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a032a0958050a8a381a081908140818031)) = box17503_11_gram1117_run0 := by decide +kernel

private def box17503_11_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1117_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a0))).map Grid.toRows)
private def box17503_11_gram1117_run8 : Option (Grid 11) := box17503_11_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run8_eq : (box17503_11_gram1117_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a0)) = box17503_11_gram1117_run8 := by decide +kernel

private def box17503_11_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1117_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298))).map Grid.toRows)
private def box17503_11_gram1117_run16 : Option (Grid 11) := box17503_11_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run16_eq : (box17503_11_gram1117_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298)) = box17503_11_gram1117_run16 := by decide +kernel

private def box17503_11_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1117_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a9819381))).map Grid.toRows)
private def box17503_11_gram1117_run24 : Option (Grid 11) := box17503_11_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run24_eq : (box17503_11_gram1117_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a9819381)) = box17503_11_gram1117_run24 := by decide +kernel

private def box17503_11_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1117_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184))).map Grid.toRows)
private def box17503_11_gram1117_run32 : Option (Grid 11) := box17503_11_gram1117_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run32_eq : (box17503_11_gram1117_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a19180a9402130a920729621a49184)) = box17503_11_gram1117_run32 := by decide +kernel

private def box17503_11_gram1117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1117_run32.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_11_gram1117_run40 : Option (Grid 11) := box17503_11_gram1117_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1117_run40_eq : (box17503_11_gram1117_run32.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_11_gram1117_run40 := by decide +kernel

private theorem box17503_11_gram1117_run : box17503_11_gram1115_right.bind (run row17503Orientation.signs 43 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a032a0958050a8a381a081908140818031) = box17503_11_gram1117_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a032a0958050a8a381a081908140818031 box17503_11_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a0 box17503_11_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298 box17503_11_gram1117_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a9819381 box17503_11_gram1117_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a172a19180a9402130a920729621a49184 box17503_11_gram1117_run32_eq (box17503_11_gram1117_run40_eq)))))

def box17503_11_gram1117 : Tree 11 := .close 43 0x976297a192a172a19180a9402130a920729621a49184924397629062603292a172a1a98193819081408184a042a03240213043104298a285928591844381408184a082a042a032a0958050a8a381a081908140818031
private theorem box17503_11_gram1117_checked : box17503_11_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1115_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1117_run (by decide +kernel)

def box17503_11_gram1115 : Tree 11 := .split 8 0xa28582a0a285904182a0a285918484a0 1 8 (78286765506018) box17503_11_gram1116 box17503_11_gram1117
private theorem box17503_11_gram1115_checked : box17503_11_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1115_run box17503_11_gram1115_left_eq box17503_11_gram1115_right_eq box17503_11_gram1116_checked box17503_11_gram1117_checked

private def box17503_11_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1114_right.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_11_gram1118_run0 : Option (Grid 11) := box17503_11_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1118_run0_eq : (box17503_11_gram1114_right.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_11_gram1118_run0 := by decide +kernel

private theorem box17503_11_gram1118_run : box17503_11_gram1114_right.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_11_gram1118_run0 :=
  box17503_11_gram1118_run0_eq

def box17503_11_gram1118 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_11_gram1118_checked : box17503_11_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1114_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1118_run (by decide +kernel)

def box17503_11_gram1114 : Tree 11 := .split 12 0x82a1a2102130321021a040a1a081a04140814031438184a1 8 10 (-74612961007905) box17503_11_gram1115 box17503_11_gram1118
private theorem box17503_11_gram1114_checked : box17503_11_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1114_run box17503_11_gram1114_left_eq box17503_11_gram1114_right_eq box17503_11_gram1115_checked box17503_11_gram1118_checked

private def box17503_11_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1113_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram1119_run0 : Option (Grid 11) := box17503_11_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1119_run0_eq : (box17503_11_gram1113_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1119_run0 := by decide +kernel

private theorem box17503_11_gram1119_run : box17503_11_gram1113_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1119_run0 :=
  box17503_11_gram1119_run0_eq

private def box17503_11_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1119_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1119_left : Option (Grid 11) := box17503_11_gram1119_leftRows.map Grid.ofRows
private theorem box17503_11_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1119_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram1119_left := by decide +kernel

private def box17503_11_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1119_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1119_right : Option (Grid 11) := box17503_11_gram1119_rightRows.map Grid.ofRows
private theorem box17503_11_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1119_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram1119_right := by decide +kernel

private theorem box17503_11_gram1120_run : box17503_11_gram1119_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1119_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1119_left

private def box17503_11_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1119_left 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1120_left : Option (Grid 11) := box17503_11_gram1120_leftRows.map Grid.ofRows
private theorem box17503_11_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1119_left 0 0 1 8 (78286765506018) false = box17503_11_gram1120_left := by decide +kernel

private def box17503_11_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1119_left 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1120_right : Option (Grid 11) := box17503_11_gram1120_rightRows.map Grid.ofRows
private theorem box17503_11_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1119_left 0 0 1 8 (78286765506018) true = box17503_11_gram1120_right := by decide +kernel

private def box17503_11_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1120_left.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031))).map Grid.toRows)
private def box17503_11_gram1121_run0 : Option (Grid 11) := box17503_11_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1121_run0_eq : (box17503_11_gram1120_left.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031)) = box17503_11_gram1121_run0 := by decide +kernel

private def box17503_11_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1121_run0.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a3404310a285938491849084438140819041))).map Grid.toRows)
private def box17503_11_gram1121_run8 : Option (Grid 11) := box17503_11_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1121_run8_eq : (box17503_11_gram1121_run0.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a3404310a285938491849084438140819041)) = box17503_11_gram1121_run8 := by decide +kernel

private def box17503_11_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1121_run8.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a340))).map Grid.toRows)
private def box17503_11_gram1121_run16 : Option (Grid 11) := box17503_11_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1121_run16_eq : (box17503_11_gram1121_run8.bind (run row17503Orientation.signs 8 0x90849052928180419231403184a082a032a021a09580a340)) = box17503_11_gram1121_run16 := by decide +kernel

private def box17503_11_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1121_run16.bind (run row17503Orientation.signs 4 0x9084905292818041))).map Grid.toRows)
private def box17503_11_gram1121_run24 : Option (Grid 11) := box17503_11_gram1121_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1121_run24_eq : (box17503_11_gram1121_run16.bind (run row17503Orientation.signs 4 0x9084905292818041)) = box17503_11_gram1121_run24 := by decide +kernel

private theorem box17503_11_gram1121_run : box17503_11_gram1120_left.bind (run row17503Orientation.signs 28 0x90849052928180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031) = box17503_11_gram1121_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90849052928180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031 box17503_11_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90849052928180419231403184a082a032a021a09580a3404310a285938491849084438140819041 box17503_11_gram1121_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90849052928180419231403184a082a032a021a09580a340 box17503_11_gram1121_run16_eq (box17503_11_gram1121_run24_eq)))

def box17503_11_gram1121 : Tree 11 := .close 28 0x90849052928180419231403184a082a032a021a09580a3404310a28593849184908443814081904184a082a0a25050a850a240a1a0818031
private theorem box17503_11_gram1121_checked : box17503_11_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1120_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1121_run (by decide +kernel)

private def box17503_11_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1120_right.bind (run row17503Orientation.signs 8 0x51989184938184a051a891844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_11_gram1122_run0 : Option (Grid 11) := box17503_11_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1122_run0_eq : (box17503_11_gram1120_right.bind (run row17503Orientation.signs 8 0x51989184938184a051a891844081904184a051a050a840a1a0818031)) = box17503_11_gram1122_run0 := by decide +kernel

private def box17503_11_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1122_run0.bind (run row17503Orientation.signs 6 0x51989184938184a051a89184))).map Grid.toRows)
private def box17503_11_gram1122_run8 : Option (Grid 11) := box17503_11_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1122_run8_eq : (box17503_11_gram1122_run0.bind (run row17503Orientation.signs 6 0x51989184938184a051a89184)) = box17503_11_gram1122_run8 := by decide +kernel

private theorem box17503_11_gram1122_run : box17503_11_gram1120_right.bind (run row17503Orientation.signs 14 0x51989184938184a051a891844081904184a051a050a840a1a0818031) = box17503_11_gram1122_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51989184938184a051a891844081904184a051a050a840a1a0818031 box17503_11_gram1122_run0_eq (box17503_11_gram1122_run8_eq)

private def box17503_11_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1122_run8 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1122_left : Option (Grid 11) := box17503_11_gram1122_leftRows.map Grid.ofRows
private theorem box17503_11_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1122_run8 0 0 1 10 (136994537865100) false = box17503_11_gram1122_left := by decide +kernel

private def box17503_11_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1122_run8 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1122_right : Option (Grid 11) := box17503_11_gram1122_rightRows.map Grid.ofRows
private theorem box17503_11_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1122_run8 0 0 1 10 (136994537865100) true = box17503_11_gram1122_right := by decide +kernel

private def box17503_11_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1122_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859184908484a082a0a250a31050a850a2a081a251))).map Grid.toRows)
private def box17503_11_gram1123_run0 : Option (Grid 11) := box17503_11_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1123_run0_eq : (box17503_11_gram1122_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859184908484a082a0a250a31050a850a2a081a251)) = box17503_11_gram1123_run0 := by decide +kernel

private def box17503_11_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1123_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a28591849084))).map Grid.toRows)
private def box17503_11_gram1123_run8 : Option (Grid 11) := box17503_11_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1123_run8_eq : (box17503_11_gram1123_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a28591849084)) = box17503_11_gram1123_run8 := by decide +kernel

private def box17503_11_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1123_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram1123_run16 : Option (Grid 11) := box17503_11_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1123_run16_eq : (box17503_11_gram1123_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram1123_run16 := by decide +kernel

private theorem box17503_11_gram1123_run : box17503_11_gram1122_left.bind (run row17503Orientation.signs 17 0x80949052923132a021a09580a2859184908484a082a0a250a31050a850a2a081a251) = box17503_11_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80949052923132a021a09580a2859184908484a082a0a250a31050a850a2a081a251 box17503_11_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80949052923132a021a09580a28591849084 box17503_11_gram1123_run8_eq (box17503_11_gram1123_run16_eq))

def box17503_11_gram1123 : Tree 11 := .close 17 0x80949052923132a021a09580a2859184908484a082a0a250a31050a850a2a081a251
private theorem box17503_11_gram1123_checked : box17503_11_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1122_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1123_run (by decide +kernel)

private def box17503_11_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1122_right.bind (run row17503Orientation.signs 3 0xa25151a8a041))).map Grid.toRows)
private def box17503_11_gram1124_run0 : Option (Grid 11) := box17503_11_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1124_run0_eq : (box17503_11_gram1122_right.bind (run row17503Orientation.signs 3 0xa25151a8a041)) = box17503_11_gram1124_run0 := by decide +kernel

private theorem box17503_11_gram1124_run : box17503_11_gram1122_right.bind (run row17503Orientation.signs 3 0xa25151a8a041) = box17503_11_gram1124_run0 :=
  box17503_11_gram1124_run0_eq

private def box17503_11_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1124_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1124_left : Option (Grid 11) := box17503_11_gram1124_leftRows.map Grid.ofRows
private theorem box17503_11_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1124_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1124_left := by decide +kernel

private def box17503_11_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1124_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1124_right : Option (Grid 11) := box17503_11_gram1124_rightRows.map Grid.ofRows
private theorem box17503_11_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1124_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1124_right := by decide +kernel

private def box17503_11_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1124_left.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a25050a882a5a981408184a0))).map Grid.toRows)
private def box17503_11_gram1125_run0 : Option (Grid 11) := box17503_11_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1125_run0_eq : (box17503_11_gram1124_left.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a25050a882a5a981408184a0)) = box17503_11_gram1125_run0 := by decide +kernel

private def box17503_11_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1125_run0.bind (run row17503Orientation.signs 6 0xa291a98121a021a9a2859184))).map Grid.toRows)
private def box17503_11_gram1125_run8 : Option (Grid 11) := box17503_11_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1125_run8_eq : (box17503_11_gram1125_run0.bind (run row17503Orientation.signs 6 0xa291a98121a021a9a2859184)) = box17503_11_gram1125_run8 := by decide +kernel

private theorem box17503_11_gram1125_run : box17503_11_gram1124_left.bind (run row17503Orientation.signs 14 0xa291a98121a021a9a285918484a082a0a25050a882a5a981408184a0) = box17503_11_gram1125_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa291a98121a021a9a285918484a082a0a25050a882a5a981408184a0 box17503_11_gram1125_run0_eq (box17503_11_gram1125_run8_eq)

def box17503_11_gram1125 : Tree 11 := .close 14 0xa291a98121a021a9a285918484a082a0a25050a882a5a981408184a0
private theorem box17503_11_gram1125_checked : box17503_11_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1124_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1125_run (by decide +kernel)

private def box17503_11_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1124_right.bind (run row17503Orientation.signs 8 0x9052923132a021a0958050a8a285938491849084a3814381a08184a082a0))).map Grid.toRows)
private def box17503_11_gram1126_run0 : Option (Grid 11) := box17503_11_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1126_run0_eq : (box17503_11_gram1124_right.bind (run row17503Orientation.signs 8 0x9052923132a021a0958050a8a285938491849084a3814381a08184a082a0)) = box17503_11_gram1126_run0 := by decide +kernel

private def box17503_11_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1126_run0.bind (run row17503Orientation.signs 7 0x9052923132a021a0958050a8a285))).map Grid.toRows)
private def box17503_11_gram1126_run8 : Option (Grid 11) := box17503_11_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1126_run8_eq : (box17503_11_gram1126_run0.bind (run row17503Orientation.signs 7 0x9052923132a021a0958050a8a285)) = box17503_11_gram1126_run8 := by decide +kernel

private theorem box17503_11_gram1126_run : box17503_11_gram1124_right.bind (run row17503Orientation.signs 15 0x9052923132a021a0958050a8a285938491849084a3814381a08184a082a0) = box17503_11_gram1126_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9052923132a021a0958050a8a285938491849084a3814381a08184a082a0 box17503_11_gram1126_run0_eq (box17503_11_gram1126_run8_eq)

def box17503_11_gram1126 : Tree 11 := .close 15 0x9052923132a021a0958050a8a285938491849084a3814381a08184a082a0
private theorem box17503_11_gram1126_checked : box17503_11_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1124_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1126_run (by decide +kernel)

def box17503_11_gram1124 : Tree 11 := .split 3 0xa25151a8a041 8 10 (-87089276379344) box17503_11_gram1125 box17503_11_gram1126
private theorem box17503_11_gram1124_checked : box17503_11_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1124_run box17503_11_gram1124_left_eq box17503_11_gram1124_right_eq box17503_11_gram1125_checked box17503_11_gram1126_checked

def box17503_11_gram1122 : Tree 11 := .split 14 0x51989184938184a051a891844081904184a051a050a840a1a0818031 1 10 (136994537865100) box17503_11_gram1123 box17503_11_gram1124
private theorem box17503_11_gram1122_checked : box17503_11_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1120_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1122_run box17503_11_gram1122_left_eq box17503_11_gram1122_right_eq box17503_11_gram1123_checked box17503_11_gram1124_checked

def box17503_11_gram1120 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram1121 box17503_11_gram1122
private theorem box17503_11_gram1120_checked : box17503_11_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1119_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1120_run box17503_11_gram1120_left_eq box17503_11_gram1120_right_eq box17503_11_gram1121_checked box17503_11_gram1122_checked

private def box17503_11_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1119_right.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081))).map Grid.toRows)
private def box17503_11_gram1127_run0 : Option (Grid 11) := box17503_11_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run0_eq : (box17503_11_gram1119_right.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081)) = box17503_11_gram1127_run0 := by decide +kernel

private def box17503_11_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a210321040312130))).map Grid.toRows)
private def box17503_11_gram1127_run8 : Option (Grid 11) := box17503_11_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run8_eq : (box17503_11_gram1127_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a210321040312130)) = box17503_11_gram1127_run8 := by decide +kernel

private def box17503_11_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041))).map Grid.toRows)
private def box17503_11_gram1127_run16 : Option (Grid 11) := box17503_11_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run16_eq : (box17503_11_gram1127_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041)) = box17503_11_gram1127_run16 := by decide +kernel

private def box17503_11_gram1127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041))).map Grid.toRows)
private def box17503_11_gram1127_run24 : Option (Grid 11) := box17503_11_gram1127_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run24_eq : (box17503_11_gram1127_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041)) = box17503_11_gram1127_run24 := by decide +kernel

private def box17503_11_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a09580213043103210))).map Grid.toRows)
private def box17503_11_gram1127_run32 : Option (Grid 11) := box17503_11_gram1127_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run32_eq : (box17503_11_gram1127_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a09580213043103210)) = box17503_11_gram1127_run32 := by decide +kernel

private def box17503_11_gram1127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a9814381804192314031))).map Grid.toRows)
private def box17503_11_gram1127_run40 : Option (Grid 11) := box17503_11_gram1127_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run40_eq : (box17503_11_gram1127_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a2a94032404298a28593849052a9814381804192314031)) = box17503_11_gram1127_run40 := by decide +kernel

private def box17503_11_gram1127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1127_run40.bind (run row17503Orientation.signs 7 0x9084409393a290a2a94032404298))).map Grid.toRows)
private def box17503_11_gram1127_run48 : Option (Grid 11) := box17503_11_gram1127_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1127_run48_eq : (box17503_11_gram1127_run40.bind (run row17503Orientation.signs 7 0x9084409393a290a2a94032404298)) = box17503_11_gram1127_run48 := by decide +kernel

private theorem box17503_11_gram1127_run : box17503_11_gram1119_right.bind (run row17503Orientation.signs 55 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081) = box17503_11_gram1127_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081 box17503_11_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a210321040312130 box17503_11_gram1127_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041 box17503_11_gram1127_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041 box17503_11_gram1127_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a09580213043103210 box17503_11_gram1127_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x9084409393a290a2a94032404298a28593849052a9814381804192314031 box17503_11_gram1127_run40_eq (box17503_11_gram1127_run48_eq))))))

def box17503_11_gram1127 : Tree 11 := .close 55 0x9084409393a290a2a94032404298a28593849052a981438180419231403184a082a042a032a0958021304310321050a8a2859384918490844381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081
private theorem box17503_11_gram1127_checked : box17503_11_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1119_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1127_run (by decide +kernel)

def box17503_11_gram1119 : Tree 11 := .split 1 0xa041 8 10 (-74612961007905) box17503_11_gram1120 box17503_11_gram1127
private theorem box17503_11_gram1119_checked : box17503_11_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1119_run box17503_11_gram1119_left_eq box17503_11_gram1119_right_eq box17503_11_gram1120_checked box17503_11_gram1127_checked

def box17503_11_gram1113 : Tree 11 := .split 1 0x8031 1 10 (124518222493661) box17503_11_gram1114 box17503_11_gram1119
private theorem box17503_11_gram1113_checked : box17503_11_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1113_run box17503_11_gram1113_left_eq box17503_11_gram1113_right_eq box17503_11_gram1114_checked box17503_11_gram1119_checked

def box17503_11_gram1111 : Tree 11 := .split 0 0x0 1 8 (54068895662763) box17503_11_gram1112 box17503_11_gram1113
private theorem box17503_11_gram1111_checked : box17503_11_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1110_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1111_run box17503_11_gram1111_left_eq box17503_11_gram1111_right_eq box17503_11_gram1112_checked box17503_11_gram1113_checked

private def box17503_11_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1110_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram1128_run0 : Option (Grid 11) := box17503_11_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1128_run0_eq : (box17503_11_gram1110_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram1128_run0 := by decide +kernel

private theorem box17503_11_gram1128_run : box17503_11_gram1110_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram1128_run0 :=
  box17503_11_gram1128_run0_eq

private def box17503_11_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1128_run0 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram1128_left : Option (Grid 11) := box17503_11_gram1128_leftRows.map Grid.ofRows
private theorem box17503_11_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1128_run0 0 0 1 8 (54068895662763) false = box17503_11_gram1128_left := by decide +kernel

private def box17503_11_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1128_run0 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram1128_right : Option (Grid 11) := box17503_11_gram1128_rightRows.map Grid.ofRows
private theorem box17503_11_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1128_run0 0 0 1 8 (54068895662763) true = box17503_11_gram1128_right := by decide +kernel

private def box17503_11_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1128_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_11_gram1129_run0 : Option (Grid 11) := box17503_11_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1129_run0_eq : (box17503_11_gram1128_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_11_gram1129_run0 := by decide +kernel

private theorem box17503_11_gram1129_run : box17503_11_gram1128_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_11_gram1129_run0 :=
  box17503_11_gram1129_run0_eq

def box17503_11_gram1129 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_11_gram1129_checked : box17503_11_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1128_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1129_run (by decide +kernel)

private def box17503_11_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1128_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a043104381408184a021a040a1a081a0838031))).map Grid.toRows)
private def box17503_11_gram1130_run0 : Option (Grid 11) := box17503_11_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run0_eq : (box17503_11_gram1128_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a043104381408184a021a040a1a081a0838031)) = box17503_11_gram1130_run0 := by decide +kernel

private def box17503_11_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a04310))).map Grid.toRows)
private def box17503_11_gram1130_run8 : Option (Grid 11) := box17503_11_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run8_eq : (box17503_11_gram1130_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a04310)) = box17503_11_gram1130_run8 := by decide +kernel

private def box17503_11_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run8.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a04310))).map Grid.toRows)
private def box17503_11_gram1130_run16 : Option (Grid 11) := box17503_11_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run16_eq : (box17503_11_gram1130_run8.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a04310)) = box17503_11_gram1130_run16 := by decide +kernel

private def box17503_11_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run16.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041))).map Grid.toRows)
private def box17503_11_gram1130_run24 : Option (Grid 11) := box17503_11_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run24_eq : (box17503_11_gram1130_run16.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041)) = box17503_11_gram1130_run24 := by decide +kernel

private def box17503_11_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run24.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381))).map Grid.toRows)
private def box17503_11_gram1130_run32 : Option (Grid 11) := box17503_11_gram1130_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run32_eq : (box17503_11_gram1130_run24.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381)) = box17503_11_gram1130_run32 := by decide +kernel

private def box17503_11_gram1130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run32.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a041))).map Grid.toRows)
private def box17503_11_gram1130_run40 : Option (Grid 11) := box17503_11_gram1130_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run40_eq : (box17503_11_gram1130_run32.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a041)) = box17503_11_gram1130_run40 := by decide +kernel

private def box17503_11_gram1130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run40.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a041804184314031))).map Grid.toRows)
private def box17503_11_gram1130_run48 : Option (Grid 11) := box17503_11_gram1130_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run48_eq : (box17503_11_gram1130_run40.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a041804184314031)) = box17503_11_gram1130_run48 := by decide +kernel

private def box17503_11_gram1130_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run48.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a2103210))).map Grid.toRows)
private def box17503_11_gram1130_run56 : Option (Grid 11) := box17503_11_gram1130_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run56_eq : (box17503_11_gram1130_run48.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431923184a021a0a18021304310a2103210)) = box17503_11_gram1130_run56 := by decide +kernel

private def box17503_11_gram1130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1130_run56.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431))).map Grid.toRows)
private def box17503_11_gram1130_run64 : Option (Grid 11) := box17503_11_gram1130_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1130_run64_eq : (box17503_11_gram1130_run56.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a18431)) = box17503_11_gram1130_run64 := by decide +kernel

private theorem box17503_11_gram1130_run : box17503_11_gram1128_right.bind (run row17503Orientation.signs 72 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a043104381408184a021a040a1a081a0838031) = box17503_11_gram1130_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a043104381408184a021a040a1a081a0838031 box17503_11_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a04310 box17503_11_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a04310 box17503_11_gram1130_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041 box17503_11_gram1130_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381 box17503_11_gram1130_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a041 box17503_11_gram1130_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a041804184314031 box17503_11_gram1130_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x93212130321021989184814382a18431923184a021a0a18021304310a2103210 box17503_11_gram1130_run56_eq (box17503_11_gram1130_run64_eq))))))))

def box17503_11_gram1130 : Tree 11 := .close 72 0x93212130321021989184814382a18431923184a021a0a18021304310a21032109384918481434381a04180418431403184a021a0a1802130431032104381a0418041403184a021a0a180213043104381a0418041403184a0a180431043818041403184a0431032104381403184a043104381403184a043104381403184a043104381408184a021a040a1a081a0838031
private theorem box17503_11_gram1130_checked : box17503_11_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1128_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1130_run (by decide +kernel)

def box17503_11_gram1128 : Tree 11 := .split 1 0x84a1 1 8 (54068895662763) box17503_11_gram1129 box17503_11_gram1130
private theorem box17503_11_gram1128_checked : box17503_11_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1110_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1128_run box17503_11_gram1128_left_eq box17503_11_gram1128_right_eq box17503_11_gram1129_checked box17503_11_gram1130_checked

def box17503_11_gram1110 : Tree 11 := .split 0 0x0 8 10 (-49660330265027) box17503_11_gram1111 box17503_11_gram1128
theorem box17503_11_gram1110_checked : box17503_11_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1109_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1110_run box17503_11_gram1110_left_eq box17503_11_gram1110_right_eq box17503_11_gram1111_checked box17503_11_gram1128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
